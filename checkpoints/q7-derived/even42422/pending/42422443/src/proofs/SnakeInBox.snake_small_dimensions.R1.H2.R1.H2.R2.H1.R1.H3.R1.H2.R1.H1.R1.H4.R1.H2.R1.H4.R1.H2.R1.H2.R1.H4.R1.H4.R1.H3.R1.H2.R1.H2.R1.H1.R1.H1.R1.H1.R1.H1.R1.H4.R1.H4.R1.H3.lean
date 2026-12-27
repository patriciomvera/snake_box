import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s20527 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878297595318222876) (lf 90119) (lf 90119)) (node (lf 1342130966160039946) (lf 1008919574282502222) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 64327403610181) (lf 747672308155727880) (lf 64327403610181) (lf 64327403610181)) (lf 66527500640313)) (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 100617327796375) (lf 891789698409218060) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 7969939277134040809492) (lf 67626206978123) (lf 67626206978123)) (lf 8658067569)) (node (node (lf 46731190542357) (lf 1008901980485435416) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472861) (lf 105015708942384) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 8707836081472738623544) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 778267) (lf 131953610063926) (lf 778267) (lf 778267)) (node (lf 1663173) (lf 1004421477313478724) (lf 1663173) (lf 1663173)) (lf 16175194343) (lf 3482023))) (node (node (node (lf 1597587) (lf 89620667629596) (lf 1597587) (lf 1597587)) (node (lf 26941189349415) (lf 9298167937122211463254) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 9002812823478508863496) (lf 134704470204565) (lf 134704470204565)) (lf 16846119099)) (node (node (lf 1155205) (lf 981902379597906006) (lf 1155205) (lf 1155205)) (node (lf 4362543129) (lf 122605479002132) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 1044926379995136038) (lf 68725987057749) (lf 68725987057749)) (lf 3187075)) (node (node (lf 14429642899) (lf 16107044888) (lf 14429642899) (lf 14429642899)) (node (lf 106115557171361) (lf 134155384815664) (lf 106115557171361) (lf 106115557171361)) (node (lf 16577781959) (lf 1044953867785830488) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 1564815) (lf 131954281152576) (lf 1564815) (lf 1564815)) (node (lf 16040714443) (lf 1062958370959122502) (lf 16040714443) (lf 16040714443)) (lf 13577380161132188991536) (lf 3441021))) (node (node (node (lf 9597689991) (lf 1008913531129298998) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 105012487651336) (lf 7583834161) (lf 7583834161)) (node (lf 119311441748167) (lf 8560036924712169029644) (lf 119311441748167) (lf 119311441748167)) (lf 141304224653501)) (node (node (lf 13892706439) (lf 1135039060579942512) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 81370236551188) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 972880879511109680) (lf 1827035) (lf 1827035)) (lf 3522833)) (node (node (lf 3959644171) (lf 1135030259721961496) (lf 3959644171) (lf 3959644171)) (node (lf 178126521409602) (lf 1099000916571226162) (lf 178126521409602) (lf 178126521409602)) (lf 7449960491) (lf 3490127)) (node (node (lf 12953329809) (lf 138552290541646) (lf 12953329809) (lf 12953329809)) (node (lf 50033618214931) (lf 1044950569250971730) (lf 50033618214931) (lf 50033618214931)) (lf 16443662547) (lf 878304191582781456))) (node (node (node (lf 9664798854) (lf 13087801408) (lf 9664798854) (lf 9664798854)) (node (lf 499769) (lf 1044940126038065160) (lf 499769) (lf 499769)) (node (lf 66526963769429) (lf 8560090972305744085012) (lf 66526963769429) (lf 66526963769429)) (lf 115457138689183988937637950)) (node (node (lf 1812111379) (lf 117657408552976) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311931) (lf 91265841201190) (lf 68723839311931) (lf 68723839311931)) (node (lf 1594336947366314050) (lf 9002893911361545863218) (lf 1594336947366314050) (lf 1594336947366314050)) (lf 3408159)) (node (node (lf 85837127663781805736280076) (lf 9298113862040845713436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1035945575865442498) (lf 891816086688284732) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104396091627) (lf 3473761)) (node (node (lf 319497) (lf 131956428636256) (lf 319497) (lf 319497)) (node (lf 8929206032956583854226) (lf 134155384815708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1135041812513980628) (lf 107214597963800)))) (node (node (node (node (lf 1106053) (lf 878304192388087836) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 8265123246295321624660) (lf 15772016811) (lf 15772016811)) (node (lf 51132995510293) (lf 9002758780282980319240) (lf 51132995510293) (lf 51132995510293)) (lf 113643749955258445145505848)) (node (node (lf 147336437276682) (lf 954876383787122766) (lf 147336437276682) (lf 147336437276682)) (node (lf 9076653869361651925142) (lf 1004418175020449804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407790235) (lf 8707836061681529323540) (lf 138003407790235) (lf 138003407790235)) (lf 8658034785)) (node (node (lf 117108525670547) (lf 12482723864) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 108858027065392) (lf 516155) (lf 516155)) (node (lf 1099008067021611204) (lf 7969903270327254335548) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3440955)) (node (node (lf 1319067) (lf 1008906380142968886) (lf 1319067) (lf 1319067)) (node (lf 13624713357) (lf 1044957722250641476) (lf 13624713357) (lf 13624713357)) (lf 16040911055) (lf 3277173))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 1080987063925211232) (lf 131403384971431) (lf 131403384971431)) (node (lf 9002984002601856041108) (lf 7969822176946659196936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329366109)) (node (node (lf 3154255887) (lf 1135024764781297750) (lf 3154255887) (lf 3154255887)) (node (lf 8120639513) (lf 1004406080929234964) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 9002983978956046925866) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3285391)) (node (node (lf 48929945346069) (lf 1008919572671741976) (lf 48929945346069) (lf 48929945346069)) (node (lf 9445602264933595545760) (lf 1004410480989077554) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1908841) (lf 3162439)) (node (node (lf 2214830097) (lf 8855392024062220468288) (lf 2214830097) (lf 2214830097)) (node (lf 1843407) (lf 972888576562495562) (lf 1843407) (lf 1843407)) (lf 16175177961) (lf 3383707))) (node (node (node (lf 11208351879) (lf 13087752250) (lf 11208351879) (lf 11208351879)) (node (lf 3959840787) (lf 1004403881100640264) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571270) (lf 6567806583544469602324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609606910140)) (node (node (lf 26939175854093) (lf 9663873040) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393267) (lf 1062930883168428052) (lf 138001394393267) (lf 138001394393267)) (node (lf 70925010313305) (lf 1044943972181000240) (lf 70925010313305) (lf 70925010313305)) (lf 3375385)) (node (node (lf 10537361547) (lf 8265006121918684200988) (lf 10537361547) (lf 10537361547)) (node (lf 14295801989) (lf 1004411580903374904) (lf 14295801989) (lf 14295801989)) (lf 16846266603) (lf 3342675)) (node (node (lf 1400995) (lf 131955623329876) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 118753631895640) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846315731) (lf 927831143100301328))) (node (node (node (lf 2885787659) (lf 1008911876090257472) (lf 2885787659) (lf 2885787659)) (node (lf 499733) (lf 1098953083654496264) (lf 499733) (lf 499733)) (node (lf 12691900407449987498068) (lf 7969822183543728963604) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2105567)) (node (node (lf 5570453523) (lf 9664659472) (lf 5570453523) (lf 5570453523)) (node (lf 4362575901) (lf 1004400584847409194) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 8560262125584258891826) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 103914654638229) (lf 8265123215508996046876) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489704943750) (lf 103360469106748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980517101) (lf 3162467)) (node (node (lf 466993) (lf 138554572243056) (lf 466993) (lf 466993)) (node (lf 48933972369477) (lf 1099005867393450088) (lf 48933972369477) (lf 48933972369477)) (lf 1135041812513980628) (lf 1597464)))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1597573) (lf 1597573)) (node (lf 15906201741) (lf 1008922872817385556) (lf 15906201741) (lf 15906201741)) (node (lf 134704738771155) (lf 882780298319101960) (lf 134704738771155) (lf 134704738771155)) (lf 8389615675)) (node (node (lf 10537246859) (lf 1080977173353726030) (lf 10537246859) (lf 10537246859)) (node (lf 4362543159) (lf 122604942491660) (lf 4362543159) (lf 4362543159)) (node (lf 1126021967331803290) (lf 9003074038853966594068) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 8657838145)) (node (node (lf 116558702747794) (lf 1008911876090232856) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564859) (lf 122609640030256) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1044938474623041596) (lf 7047274535) (lf 7047274535)) (lf 3375425)) (node (node (lf 1826977) (lf 131953878499386) (lf 1826977) (lf 1826977)) (node (lf 1941645) (lf 1004413780866187334) (lf 1941645) (lf 1941645)) (lf 1974385) (lf 3449251))) (node (node (node (lf 882786900221427845) (lf 1008913530592428078) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1071961176664260750) (lf 122606687084582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 9002839845076273135624) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672658419772)) (node (node (lf 5301985295) (lf 1135026963804553306) (lf 5301985295) (lf 5301985295)) (node (lf 12886417590) (lf 1004411578487455764) (lf 12886417590) (lf 12886417590)) (node (lf 12839492372788973043740) (lf 1044932977064558640) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3178765)) (node (node (lf 84628054252200188107210772) (lf 1008922871206674456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 581699) (lf 1004418177570586674) (lf 581699) (lf 581699)) (lf 131957033582820) (lf 3293511)) (node (node (lf 4362346521) (lf 1008911877701107776) (lf 4362346521) (lf 4362346521)) (node (lf 15101190289) (lf 1044946171204460618) (lf 15101190289) (lf 15101190289)) (lf 7852679251) (lf 89620667195420))) (node (node (node (lf 13356032135) (lf 981886984287633466) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376418857106) (lf 1004411577682149384) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 846758097833033748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1056879)) (node (node (lf 10035244966473436872712) (lf 85771570872336) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 138001260109979) (lf 860288695038050342) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 1062968266563715120) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490073)) (node (node (lf 14698111115) (lf 119857237147676) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 972882535221231672) (lf 47834057990151) (lf 47834057990151)) (lf 16846250187) (lf 3178845)) (node (node (lf 127005875364007) (lf 123159664394326) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211795902611) (lf 1062968266563772504) (lf 118211795902611) (lf 118211795902611)) (lf 68727597867123) (lf 981874338628845584))) (node (node (node (lf 5033517067) (lf 14227767363) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 1004393985764278284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687700) (lf 9002839851673342902292) (lf 123159866687700) (lf 123159866687700)) (lf 2023663)) (node (node (lf 14161191059) (lf 8265105194513416765456) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 1004413778987139114) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 9003056040948131495986) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 846764701413228684) (lf 105564793733166) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12175256455500754599946) (lf 1099000917242314812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16980484325) (lf 3178861)) (node (node (lf 860217) (lf 8265096221399022469198) (lf 860217) (lf 860217)) (node (lf 64327672045651) (lf 6124985639985762959368) (lf 64327672045651) (lf 64327672045651)) (lf 8121147447) (lf 117660831105048)))) (node (node (node (node (lf 1597575) (lf 981891931620196380) (lf 1597575) (lf 1597575)) (node (lf 15839084684) (lf 8265123247394833252438) (lf 15839084684) (lf 15839084684)) (node (lf 134704470319253) (lf 1044909887320358920) (lf 134704470319253) (lf 134704470319253)) (lf 16980599003)) (node (node (lf 10537279629) (lf 963886881576763476) (lf 10537279629) (lf 10537279629)) (node (lf 35737953558553) (lf 1099000914021089292) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 8560118003799113007142) (lf 53332555816989) (lf 53332555816989)) (lf 17248952513)) (node (node (lf 1237015) (lf 14227767320) (lf 1237015) (lf 1237015)) (node (lf 96716463925156082222497824) (lf 127556167467056) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15638257863) (lf 1098987168514932806) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 1826971) (lf 113262583201856) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 108858027245638) (lf 43435743043599) (lf 43435743043599)) (lf 13577380161132323242088) (lf 3187075))) (node (node (node (lf 2617434119) (lf 13087719478) (lf 2617434119) (lf 2617434119)) (node (lf 3288719377) (lf 127558314950719) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 9002956938666584981512) (lf 47834326425623) (lf 47834326425623)) (lf 139105067245757)) (node (node (lf 13892722831) (lf 123158389522528) (lf 13892722831) (lf 13892722831)) (node (lf 1573049) (lf 1004418175557320724) (lf 1573049) (lf 1573049)) (node (lf 778331) (lf 891813885987192880) (lf 778331) (lf 778331)) (lf 3408145)) (node (node (lf 1269787) (lf 1008926169741606936) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 122607492628530) (lf 1630403) (lf 1630403)) (lf 16108036324) (lf 3260747)) (node (node (lf 6510092321) (lf 119860592590926) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 1099000918181838922) (lf 1974417) (lf 1974417)) (lf 7718199347) (lf 107212047581200))) (node (node (node (lf 79174032212100) (lf 107214866939962) (lf 79174032212100) (lf 79174032212100)) (node (lf 499763) (lf 972852292678778888) (lf 499763) (lf 499763)) (node (lf 48934106603545) (lf 6789203541226405904404) (lf 48934106603545) (lf 48934106603545)) (lf 974959)) (node (node (lf 10805715085) (lf 7822284257551779889168) (lf 10805715085) (lf 10805715085)) (node (lf 9224227823600260169882) (lf 1004411579695415334) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 8560118010396182773810) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440925)) (node (node (lf 51129237020685) (lf 138548935098396) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504384708614) (lf 1044957721445335096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1941613) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 123159932829786) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361344659) (lf 127550328922204) (lf 133605361344659) (lf 133605361344659)) (lf 8389566549) (lf 1134996725959720976))) (node (node (node (lf 13624254603) (lf 14631329882) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957911) (lf 828739303625916428) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163414) (lf 7969876226739257507860) (lf 15034163414) (lf 15034163414)) (lf 1827007)) (node (node (lf 14161436819) (lf 981870486713761816) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 1044957720505810986) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 882806688208945208) (lf 1990851) (lf 1990851)) (lf 3359031)) (node (node (lf 270359) (lf 102266795671606) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 1004413780731969604) (lf 14698537163) (lf 14698537163)) (lf 7584211023) (lf 3342701)) (node (node (lf 7046832137) (lf 963883578008715342) (lf 7046832137) (lf 7046832137)) (node (lf 64327135158293) (lf 7748299118475156291592) (lf 64327135158293) (lf 64327135158293)) (lf 16577781943) (lf 131954482479128))))) (node (node (node (node (node (lf 155655) (lf 819744752848519196) (lf 155655) (lf 155655)) (node (lf 1342130966965346314) (lf 8043744303011894837332) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 48933972254741) (lf 6789149491433807593480) (lf 48933972254741) (lf 48933972254741)) (lf 113643749955258445950943288)) (node (node (lf 1155085) (lf 983107) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 909804096918732812) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 945837291782946836) (lf 51133398212635) (lf 51133398212635)) (lf 8658067553)) (node (node (lf 5704458261) (lf 864791188308672536) (lf 5704458261) (lf 5704458261)) (node (lf 16980091037) (lf 101161445556272) (lf 16980091037) (lf 16980091037)) (node (lf 16443613413) (lf 9002983986652628320312) (lf 16443613413) (lf 16443613413)) (lf 3522871)) (node (node (lf 188431) (lf 138550679928886) (lf 188431) (lf 188431)) (node (lf 1941707) (lf 107758515617860) (lf 1941707) (lf 1941707)) (lf 16175194287) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 107212853674012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 1135024762164019286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109380) (lf 6936804508817045258248) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9298289549712696230074)) (node (node (lf 1286285) (lf 1008923975214694486) (lf 1286285) (lf 1286285)) (node (lf 8120705081) (lf 801722103908155412) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 972870983906361386) (lf 53332555767837) (lf 53332555767837)) (lf 3219847)) (node (node (lf 12282159239) (lf 983064) (lf 12282159239) (lf 12282159239)) (node (lf 141300197728441) (lf 1004403883919212594) (lf 141300197728441) (lf 141300197728441)) (lf 16577781927) (lf 3260741)) (node (node (lf 1826959) (lf 12885884992) (lf 1826959) (lf 1826959)) (node (lf 16040714439) (lf 1099000917913403462) (lf 16040714439) (lf 16040714439)) (lf 132507192107241) (lf 3506557))) (node (node (node (lf 10134560903) (lf 107214598504502) (lf 10134560903) (lf 10134560903)) (node (lf 7583703057) (lf 74773166424072) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415315) (lf 828739301008605196) (lf 135804250415315) (lf 135804250415315)) (lf 139104664527037)) (node (node (lf 13892968591) (lf 138549404860536) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 122605479362580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 103360267518000) (lf 1827031) (lf 1827031)) (lf 3227925)) (node (node (lf 6107389979) (lf 131949449314328) (lf 6107389979) (lf 6107389979)) (node (lf 21743837250) (lf 1004406083345154104) (lf 21743837250) (lf 21743837250)) (lf 8255266891) (lf 3162451)) (node (node (lf 15101075617) (lf 117661971955796) (lf 15101075617) (lf 15101075617)) (node (lf 102158438020456222141603906) (lf 1044957723190165586) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16443662515) (lf 864780748316999696))) (node (node (node (lf 9664798852) (lf 927847087293972544) (lf 9664798852) (lf 9664798852)) (node (lf 466965) (lf 1044909887320743944) (lf 466965) (lf 466965)) (node (lf 53332287332377) (lf 8707664924895688933396) (lf 53332287332377) (lf 53332287332377)) (lf 2105595)) (node (node (lf 5570207763) (lf 119856431841296) (lf 5570207763) (lf 5570207763)) (node (lf 4094124061) (lf 122606687322150) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 7969903264829696196658) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 86322065875085) (lf 8043744272225569259548) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 1004413780195098684) (lf 963883583311200390) (lf 963883583311200390)) (lf 16980484331) (lf 3490145)) (node (node (lf 860199) (lf 15033368672) (lf 860199) (lf 860199)) (node (lf 8929206034056095482002) (lf 1062977062656868447) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 138554908754148) (lf 102265520603160)))) (node (node (node (node (lf 1138821) (lf 864780749122306076) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 981901275053113428) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 6789167505832317108232) (lf 64327672045589) (lf 64327672045589)) (lf 113643749955257345633878072)) (node (node (lf 147336437301261) (lf 981897981551394894) (lf 147336437301261) (lf 147336437301261)) (node (lf 9076653869361651826838) (lf 972854491702034444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 9002983966861419020308) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8658034753)) (node (node (lf 117108525670533) (lf 981886979388424216) (lf 117108525670533) (lf 117108525670533)) (node (lf 516151) (lf 122608834625584) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 8560262131081817030716) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 1319063) (lf 116560715481146) (lf 1319063) (lf 1319063)) (node (lf 15906463885) (lf 1062957271447494724) (lf 15906463885) (lf 15906463885)) (lf 16040911023) (lf 3252619))) (node (node (node (lf 10000375941) (lf 13087653934) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 9298240000213807661152) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098995421161226388) (lf 828737104401334280) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 68727329235005)) (node (node (lf 5301739535) (lf 1008926174237950042) (lf 5301739535) (lf 5301739535)) (node (lf 4362543129) (lf 882786897200971796) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 1098971775352143914) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3318163)) (node (node (lf 48929945329673) (lf 113257751363608) (lf 48929945329673) (lf 48929945329673)) (node (lf 1153027620231151776) (lf 891810589130145842) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8121032807) (lf 3211591)) (node (node (lf 4362346525) (lf 9298113881832055013440) (lf 4362346525) (lf 4362346525)) (node (lf 1974479) (lf 1004421477716131914) (lf 1974479) (lf 1974479)) (lf 17248952553) (lf 3441023))) (node (node (node (lf 13355835527) (lf 927843788759089210) (lf 13355835527) (lf 13355835527)) (node (lf 837769598262853778) (lf 882780300131205128) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8191327264458147414166) (lf 9002776801278559600660) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054703804)) (node (node (lf 26939175854089) (lf 1008885487810838544) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001394393259) (lf 1062972117538930708) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800609) (lf 1044950569250865200) (lf 53332555800609) (lf 53332555800609)) (lf 3408153)) (node (node (lf 12550643867) (lf 113260167282716) (lf 12550643867) (lf 12550643867)) (node (lf 15369543813) (lf 909828286174543928) (lf 15369543813) (lf 15369543813)) (lf 15906726091) (lf 3359063)) (node (node (lf 1466531) (lf 14228062292) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 122610042765400) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846315699) (lf 954852740864573456))) (node (node (node (lf 5033271307) (lf 107215269593152) (lf 5033271307) (lf 5033271307)) (node (lf 958525) (lf 1099000913752653832) (lf 958525) (lf 958525)) (node (lf 12691792317210438565912) (lf 828743701471100948) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2056439)) (node (node (lf 10134659219) (lf 138548129792016) (lf 10134659219) (lf 10134659219)) (node (lf 8389140541) (lf 882798991828877354) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 8707836078174203740210) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 103914386137229) (lf 981870488727535644) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 122608163717180) (lf 1663051) (lf 1663051)) (lf 16980517101) (lf 3195235)) (node (node (lf 401417) (lf 16912449656) (lf 401417) (lf 401417)) (node (lf 64327403610195) (lf 6567671468958578475016) (lf 64327403610195) (lf 64327403610195)) (lf 138554908639444) (lf 113262784528408)))) (node (node (node (node (lf 1138823) (lf 963859940924637212) (lf 1138823) (lf 1138823)) (node (lf 15906349197) (lf 9298167936022699835476) (lf 15906349197) (lf 15906349197)) (node (lf 119311307530389) (lf 891787497708060680) (lf 119311307530389) (lf 119311307530389)) (lf 8255135803)) (node (node (lf 10537246859) (lf 113262784872526) (lf 10537246859) (lf 10537246859)) (node (lf 466999) (lf 1044912086343999500) (lf 466999) (lf 466999)) (node (lf 9224371956382669815962) (lf 828753594659766310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 116558232961156) (lf 1080969471201902616) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564855) (lf 122610042732592) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 7969939303522319876164) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 1269911) (lf 12483231802) (lf 1269911) (lf 1269911)) (node (lf 15906414733) (lf 945864779774967878) (lf 15906414733) (lf 15906414733)) (lf 62129856946281) (lf 3473785))) (node (node (node (lf 1105927) (lf 1080971124630487086) (lf 1105927) (lf 1105927)) (node (lf 1071961176664227982) (lf 122607492390962) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 7969840191345168711688) (lf 65426915254343) (lf 65426915254343)) (lf 114852675792889672658288700)) (node (node (lf 9731956875) (lf 1135026965952036954) (lf 9731956875) (lf 9731956875)) (node (lf 12886417590) (lf 909808494965243924) (lf 12886417590) (lf 12886417590)) (node (lf 12839492374438441811996) (lf 1098976173398310960) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3244301)) (node (node (lf 84628054252196339615170568) (lf 1080980466318344216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 614467) (lf 972882534818578482) (lf 614467) (lf 614467)) (lf 131957033582820) (lf 3162443)) (node (node (lf 6509830169) (lf 1080969471739166784) (lf 6509830169) (lf 6509830169)) (node (lf 16174932113) (lf 1044957722653294666) (lf 16174932113) (lf 16174932113)) (lf 7852679219) (lf 105564055560256))) (node (node (node (lf 1122313) (lf 1008913531397734458) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 909801897895477256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 972858889278455828) (lf 1777753) (lf 1777753)) (lf 1056863)) (node (node (lf 9731956877) (lf 95667175669776) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150620029098) (lf 1004403883113906214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450662432) (lf 1098997064119550000) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3244315)) (node (node (lf 14698373275) (lf 123155772080156) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504854511682) (lf 1004421476508172344) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16846250155) (lf 3244381)) (node (node (lf 819750800901554310) (lf 131955757547606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133605361361107) (lf 1062972122102333528) (lf 133605361361107) (lf 133605361361107)) (lf 68727597867093) (lf 1008895936393117712))) (node (node (node (lf 9597722763) (lf 14228676692) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 122604942131212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687700) (lf 7969840197942238478356) (lf 123159866687700) (lf 123159866687700)) (lf 2023647)) (node (node (lf 12013723795) (lf 1080943083460100112) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187741) (lf 1004418177033715754) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892515) (lf 9003074055346641010738) (lf 1892515) (lf 1892515)) (lf 3375413)) (node (node (lf 846763051944411276) (lf 123156980039726) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12175328513094792527882) (lf 891820484734795844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1941733) (lf 3244397)) (node (node (lf 860169) (lf 9298113889528636407886) (lf 860169) (lf 860169)) (node (lf 51132995624981) (lf 666607514862911496) (lf 51132995624981) (lf 51132995624981)) (lf 16577880279) (lf 119859854393368)))) (node (node (node (node (lf 1204363) (lf 1008895937198424092) (lf 1204363) (lf 1204363)) (node (lf 129754989936780) (lf 981902374564741206) (lf 129754989936780) (lf 129754989936780)) (node (lf 134704738771141) (lf 1098953083654111240) (lf 134704738771141) (lf 134704738771141)) (lf 16980598971)) (node (node (lf 10537279629) (lf 1008922877850550356) (lf 10537279629) (lf 10537279629)) (node (lf 66524816023607) (lf 747678908379611156) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 8560172046994641551398) (lf 68725718605909) (lf 68725718605909)) (lf 17248821441)) (node (node (lf 3691192343) (lf 14362001432) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 127558314950704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 9002983996548232970314) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 1237135) (lf 116561118134336) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339945998) (lf 122608834805830) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 13577312605488510992432) (lf 3375485))) (node (node (node (lf 4764917767) (lf 954870335600754742) (lf 4764917767) (lf 4764917767)) (node (lf 7583703087) (lf 630578720997998600) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 972852292477452296) (lf 65426780905495) (lf 65426780905495)) (lf 139105067180221)) (node (node (lf 11745222795) (lf 1135030262339436640) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 972882532805312532) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 972878680487821360) (lf 778327) (lf 778327)) (lf 3440913)) (node (node (lf 3959660571) (lf 119854821228568) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 1044932977064927282) (lf 1663171) (lf 1663171)) (lf 1925227) (lf 3293515)) (node (node (lf 10805813393) (lf 123159127523406) (lf 10805813393) (lf 10805813393)) (node (lf 131956429406352) (lf 1004421478253002834) (lf 131956429406352) (lf 131956429406352)) (lf 111830139851395719213236274) (lf 734172510832263184))) (node (node (node (lf 79174032212100) (lf 1135009371618508858) (lf 79174032212100) (lf 79174032212100)) (node (lf 417813) (lf 1004421473286946824) (lf 417813) (lf 417813)) (node (lf 66526963769431) (lf 6936777493816350752788) (lf 66526963769431) (lf 66526963769431)) (lf 974943)) (node (node (lf 10805715081) (lf 8265006115321614434320) (lf 10805715081) (lf 10805715081)) (node (lf 1548349) (lf 1004413778718703654) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 8707691962986127622194) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 51131384569869) (lf 8043735265026314502172) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 1099000916973879352) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1639378441600868458) (lf 3375457)) (node (node (lf 8486322024707295297670) (lf 131956025983066) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056162730178) (lf 127558314950748) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 13724936103172250681428) (lf 89620666875928))) (node (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669491) (lf 1004403881369075724) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034163412) (lf 882786896999645204) (lf 15034163412) (lf 15034163412)) (lf 9445859000902036996286)) (node (node (lf 1220629) (lf 1008892084880637976) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 1062942977796333610) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 9002893914660080746552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408183)) (node (node (lf 778273) (lf 105565330604086) (lf 778273) (lf 778273)) (node (lf 15772278987) (lf 945863680263340100) (lf 15772278987) (lf 15772278987)) (lf 7584210991) (lf 3285391)) (node (node (lf 1400875) (lf 9298122896727891165262) (lf 1400875) (lf 1400875)) (node (lf 51133264076869) (lf 666607517815701512) (lf 51133264076869) (lf 51133264076869)) (lf 16577650871) (lf 13087211544))))) (node (node (node (node (node (lf 155659) (lf 878301993364799516) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 963886876543598676) (lf 12550791339) (lf 12550791339)) (node (lf 64327403610133) (lf 7969741112153366380552) (lf 64327403610133) (lf 64327403610133)) (lf 113643749955258445950812216)) (node (node (lf 1206980094371930122) (lf 1597560) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 7010591510958326464662) (lf 1004413776973873164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855819) (lf 972858889547218964) (lf 138003407855819) (lf 138003407855819)) (lf 8658067521)) (node (node (lf 5704491029) (lf 100063611633688) (lf 5704491029) (lf 5704491029)) (node (lf 1135012671898730652) (lf 122608163455024) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676933) (lf 1098979471933538360) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 778255) (lf 8043708257722201391158) (lf 778255) (lf 778255)) (node (lf 1663117) (lf 122608700588100) (lf 1663117) (lf 1663117)) (lf 16040943823) (lf 3539313))) (node (node (node (lf 9463472261) (lf 1134996726765027356) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 1008926171352268890) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 972894631594852500) (lf 7231952413996934955016) (lf 972894631594852500) (lf 972894631594852500)) (lf 2072701)) (node (node (lf 1171471) (lf 1008923977362178134) (lf 1171471) (lf 1171471)) (node (lf 466969) (lf 1004400583371014164) (lf 466969) (lf 466969)) (node (lf 68725987057693) (lf 9002812842170206535722) (lf 68725987057693) (lf 68725987057693)) (lf 3227907)) (node (node (lf 14429642887) (lf 16912449560) (lf 14429642887) (lf 14429642887)) (node (lf 869299194305118368) (lf 1004406082942500914) (lf 869299194305118368) (lf 869299194305118368)) (lf 15503777959) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 138551351017536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165199) (lf 945866978798223434) (lf 13893165199) (lf 13893165199)) (lf 16175194345) (lf 3539325))) (node (node (node (lf 11208302727) (lf 1135007172595253302) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 801715506838388744) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311441748119) (lf 972854491231944716) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606975724)) (node (node (lf 7600842263877932630150) (lf 702640708586242064) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399648939) (lf 1044916484390510612) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1098981670956531760) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 85232590957988797898440714) (lf 100066027552796) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 178126521409602) (lf 882806688410271800) (lf 178126521409602) (lf 178126521409602)) (lf 7181262891) (lf 3227987)) (node (node (lf 1008911880453062800) (lf 119860995244116) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 102157552558725185994768402) (lf 1062964968028889170) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577880275) (lf 10939924496))) (node (node (node (lf 1138699) (lf 981890282822516800) (lf 1138699) (lf 1138699)) (node (lf 958521) (lf 1044957718224109576) (lf 958521) (lf 958521)) (node (lf 66526426865689) (lf 9002812830075578630164) (lf 66526426865689) (lf 66526426865689)) (lf 2105591)) (node (node (lf 5570224147) (lf 123154966773776) (lf 5570224147) (lf 5570224147)) (node (lf 8389107771) (lf 1044957720237375526) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 7969939293626715226162) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 103914386186389) (lf 8265105201110486532124) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035941177349128326) (lf 1004418178241675324) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1941739) (lf 3514795)) (node (node (lf 3825524745) (lf 138553498501216) (lf 3825524745) (lf 3825524745)) (node (lf 1744981) (lf 1062977070374420584) (lf 1744981) (lf 1744981)) (lf 138554908754132) (lf 107214866432024)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (node (lf 12684976269) (lf 9298140914424935563348) (lf 12684976269) (lf 12684976269)) (node (lf 64327135043605) (lf 801715503818473480) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 86321394720907) (lf 1008919577168183374) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653868811560468630) (lf 1004421473555382284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 1098959680724238356) (lf 999919527894007962) (lf 999919527894007962)) (lf 8657969249)) (node (node (lf 85771907383428) (lf 12885426200) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 111057050353712) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 8707836083671761879100) (lf 7449944167) (lf 7449944167)) (lf 3522875)) (node (node (lf 1319055) (lf 119859250413626) (lf 1319055) (lf 1319055)) (node (lf 1941701) (lf 1099000917779185732) (lf 1941701) (lf 1941701)) (lf 16040714415) (lf 3375481))) (node (node (node (lf 13221601413) (lf 927848737299611694) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 1135030259722158176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098997070629994644) (lf 8560117987306438590472) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 68726792364093)) (node (node (lf 5301723147) (lf 1008926176385433690) (lf 5301723147) (lf 5301723147)) (node (lf 66524816023577) (lf 1004410478975811604) (lf 66524816023577) (lf 66524816023577)) (node (lf 105181121531399715726983196) (lf 828760191729549360) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3326211)) (node (node (lf 48932092846089) (lf 1135020364117164056) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231119008) (lf 1004411580500721714) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 8121098345) (lf 3227975)) (node (node (lf 6509830173) (lf 8265105220901695832128) (lf 6509830173) (lf 6509830173)) (node (lf 1695889) (lf 111057050501194) (lf 1695889) (lf 1695889)) (lf 1153054011731837160) (lf 3506559))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376620322978) (lf 1004410478170505224) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571222) (lf 801722100888240148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609204256956)) (node (node (lf 26939175837705) (lf 1080943082922508304) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816351084699) (lf 1099000914557960212) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695256) (lf 118753430536240) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3424537)) (node (node (lf 14698127515) (lf 116558702215196) (lf 14698127515) (lf 14698127515)) (node (lf 1026937276495052932) (lf 1004413779926663224) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943819) (lf 3539287)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 1044953867785855064) (lf 120410953392339) (lf 120410953392339)) (lf 16309182643) (lf 954870333050617872))) (node (node (node (lf 2885804043) (lf 1135012670153392192) (lf 2885804043) (lf 2885804043)) (node (lf 958485) (lf 666609717040283660) (lf 958485) (lf 958485)) (node (lf 12691900403601495457816) (lf 8560117993903508357140) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2056431)) (node (node (lf 10403094675) (lf 8043708236831480463376) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 1004410480452206634) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 9002983983354093436978) (lf 1925351) (lf 1925351)) (lf 3309867)) (node (node (lf 720662262378037388) (lf 9298140883638609985564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 1044957721713770556) (lf 58829979639883) (lf 58829979639883)) (lf 1974509) (lf 3309923)) (node (node (lf 860209) (lf 7896161339924160348238) (lf 860209) (lf 860209)) (node (lf 48933972369429) (lf 6789032397843495747592) (lf 48933972369429) (lf 48933972369429)) (lf 2023543) (lf 116561319460888)))) (node (node (node (node (lf 1204359) (lf 963877533110681628) (lf 1204359) (lf 1204359)) (node (lf 12617859212) (lf 1080980466855444564) (lf 12617859212) (lf 12617859212)) (node (lf 134704470319301) (lf 945830694041813000) (lf 134704470319301) (lf 134704470319301)) (lf 16980599027)) (node (node (lf 86321394720901) (lf 1135020366734786638) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825655833) (lf 1044957718492545036) (lf 3825655833) (lf 3825655833)) (node (lf 53332555817045) (lf 972868784883105830) (lf 53332555817045) (lf 53332555817045)) (lf 17249050849)) (node (node (lf 954848892909928580) (lf 105561169854488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564847) (lf 6376095792) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 9002983993249698086980) (lf 16040927463) (lf 16040927463)) (lf 3440961)) (node (node (lf 1269903) (lf 138550948364346) (lf 1269903) (lf 1269903)) (node (lf 129755929673868) (lf 972886377539240006) (lf 129755929673868) (lf 129755929673868)) (lf 62129856913457) (lf 3506553))) (node (node (node (lf 4764803079) (lf 107214061633582) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 122608163479612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 846751502910849032) (lf 48934106488855) (lf 48934106488855)) (lf 114852675792889672121417788)) (node (node (lf 9731956871) (lf 1080987068958376032) (lf 9731956871) (lf 9731956871)) (node (lf 12886417590) (lf 1004413777510744084) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 846777889042399280) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 84628054252200188107210760) (lf 1135023662652096536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 680003) (lf 1004421476105519154) (lf 680003) (lf 680003)) (lf 15638249700) (lf 3195211)) (node (node (lf 4362346513) (lf 116562057658446) (lf 4362346513) (lf 4362346513)) (node (lf 1974497) (lf 1062960569982378058) (lf 1974497) (lf 1974497)) (lf 7986896979) (lf 123156241842243))) (node (node (node (lf 13745036271623) (lf 1080971125435793466) (lf 13745036271623) (lf 13745036271623)) (node (lf 466995) (lf 945830694914506760) (lf 466995) (lf 466995)) (node (lf 53332287348821) (lf 1044916484390125588) (lf 53332287348821) (lf 53332287348821)) (lf 1007735)) (node (node (lf 9731956873) (lf 102264245534736) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150620029082) (lf 882796792805621798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821465) (lf 1099005860212703280) (lf 17248821465) (lf 17248821465)) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 131951865233436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027664488512300269574) (lf 122607895281720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15772246187) (lf 3277149)) (node (node (lf 1035927981531652258) (lf 14362280022) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410819158163) (lf 1098997069152944216) (lf 120410819158163) (lf 120410819158163)) (lf 8389599349) (lf 1008913528579162128))) (node (node (node (lf 10403029131) (lf 14362632278) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407757334) (lf 801717705861644300) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866687700) (lf 9002857866071852417044) (lf 123159866687700) (lf 123159866687700)) (lf 2023615)) (node (node (lf 12013756563) (lf 864776894657298456) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 93464864456746) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 7969840217733447778360) (lf 1990891) (lf 1990891)) (lf 3391797)) (node (node (lf 846764701413179532) (lf 131953073193006) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12175328519691862294538) (lf 1004411581708681284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2072813) (lf 3260781)) (node (node (lf 3825606665) (lf 8043744299713359953998) (lf 3825606665) (lf 3825606665)) (node (lf 64327135158341) (lf 6567707497755597504520) (lf 64327135158341) (lf 64327135158341)) (lf 16577880247) (lf 123156241842200)))) (node (node (node (node (lf 1597579) (lf 1008892084880957468) (lf 1597579) (lf 1597579)) (node (lf 15839232140) (lf 9298140915524447191126) (lf 15839232140) (lf 15839232140)) (node (lf 119311307415701) (lf 6789203534629336137736) (lf 119311307415701) (lf 119311307415701)) (lf 16846315739)) (node (node (lf 1187981) (lf 116561319755860) (lf 1187981) (lf 1187981)) (node (lf 66524279136281) (lf 1004396185324437524) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 8560199068592405823526) (lf 51133398294557) (lf 51133398294557)) (lf 1157563658807279808)) (node (node (lf 5838675991) (lf 14630469656) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288176160) (lf 129749620613168) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911047) (lf 9002984000946279481426) (lf 16040911047) (lf 16040911047)) (lf 3547567)) (node (node (lf 1564823) (lf 119859653066816) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339913230) (lf 1044943972181205062) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 13577380161132323242032) (lf 3391869))) (node (node (node (lf 4765048839) (lf 981891933365026870) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 666607518017028104) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215151126) (lf 8560262102494514708488) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719085)) (node (node (lf 13892706443) (lf 1135030264486920288) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 972858889748545556) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1044936275599491120) (lf 778319) (lf 778319)) (lf 3457297)) (node (node (lf 6107144219) (lf 1135026961187029016) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1044957721042681906) (lf 1728707) (lf 1728707)) (lf 7315742795) (lf 3342667)) (node (node (lf 12953329821) (lf 131955220676686) (lf 12953329821) (lf 12953329821)) (node (lf 1728595) (lf 115455097012306) (lf 1728595) (lf 1728595)) (lf 16577896691) (lf 878287698908119056))) (node (node (node (lf 79174032212100) (lf 12886237248) (lf 79174032212100) (lf 79174032212100)) (node (lf 958515) (lf 74773166784520) (lf 958515) (lf 958515)) (node (lf 53332287348761) (lf 7231925398996240449556) (lf 53332287348761) (lf 53332287348761)) (lf 909407)) (node (node (lf 720655664502898824) (lf 864770301345923088) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362575931) (lf 1004418176765280294) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 7969840214434912895026) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 85835946946058649289785356) (lf 8265096193911231774748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 882808887433527356) (lf 127008023109831) (lf 127008023109831)) (lf 200118633341034) (lf 3408225)) (node (node (lf 401447) (lf 14630715482) (lf 401447) (lf 401447)) (node (lf 8043744303020015894674) (lf 129749620613212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139104664576213) (lf 107212852920344))) (node (node (node (lf 11476885643) (lf 15033983072) (lf 11476885643) (lf 11476885643)) (node (lf 101717107859607) (lf 882782499154460684) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 9002893894868871446548) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 1946329107) (lf 1134992876326060056) (lf 1946329107) (lf 1946329107)) (node (lf 12953559197) (lf 1062972119015325738) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 7969903268128231079992) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 221207) (lf 864791192066850870) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 1004418178778546244) (lf 129207314800843) (lf 129207314800843)) (lf 7449731119) (lf 3375473)) (node (node (lf 32438747488267) (lf 8265123242996786741326) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672078421) (lf 8559955857719852957704) (lf 64327672078421) (lf 64327672078421)) (lf 66528306077785) (lf 138549404860440))))) (node (node (node (node (node (lf 1161964988953346054) (lf 837759151358033948) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 11745452171) (lf 9298122900026426048596) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045637) (lf 8560036922513145774088) (lf 64327672045637) (lf 64327672045637)) (lf 113643491687329514818043960)) (node (node (lf 147335631970314) (lf 16913031292) (lf 147335631970314) (lf 147335631970314)) (node (lf 9076653869361651925158) (lf 945832893937762316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 8560262109091584475156) (lf 120410684874907) (lf 120410684874907)) (lf 8658034801)) (node (node (lf 10182981046451145187346) (lf 864793387331960856) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 532543) (lf 107758515421232) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 7969876248729490063420) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 86441664369572614215221262) (lf 963870383869182006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 1044942872669577284) (lf 15906463941) (lf 15906463941)) (lf 16040943791) (lf 3539315))) (node (node (node (lf 10000343173) (lf 1135014318951071772) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 9298167939321234718810) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098997070630109332) (lf 7453313342881852227592) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 70926889492573)) (node (node (lf 1140973575) (lf 117660831383638) (lf 1140973575) (lf 1140973575)) (node (lf 991289) (lf 828743701672427540) (lf 991289) (lf 991289)) (node (lf 68725718556701) (lf 7969822195638356869162) (lf 68725718556701) (lf 68725718556701)) (lf 3252619)) (node (node (lf 14429905047) (lf 981897974504865816) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 882803389875388466) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9076870068535266164902) (lf 3342661)) (node (node (lf 2214830105) (lf 8043708263219759530048) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 1004418179181199434) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419347177) (lf 3359103))) (node (node (node (lf 13355786375) (lf 864793393975787578) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 1004400582565707784) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 7969822179145682452492) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609606975676)) (node (node (lf 1187857) (lf 864770297587499024) (lf 1187857) (lf 1187857)) (node (lf 103916399648923) (lf 1044957719029415956) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 1044942872669356080) (lf 1843297) (lf 1843297)) (lf 3326229)) (node (node (lf 10537361555) (lf 102265050841116) (lf 10537361555) (lf 10537361555)) (node (lf 15369674949) (lf 1004410481391730744) (lf 15369674949) (lf 15369674949)) (lf 16040960235) (lf 3277139)) (node (node (lf 1368227) (lf 123159530176596) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 1099000918718709842) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577880243) (lf 13087408144))) (node (node (node (lf 1006739467) (lf 1008911880586788928) (lf 1006739467) (lf 1006739467)) (node (lf 7852204053) (lf 1062924286098661384) (lf 7852204053) (lf 7852204053)) (node (lf 66526963769369) (lf 7231952420594004721684) (lf 66526963769369) (lf 66526963769369)) (lf 2105583)) (node (node (lf 5570256915) (lf 131951059927056) (lf 5570256915) (lf 5570256915)) (node (lf 68723570860061) (lf 1099000915765919782) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 972875382221635634) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 88521223348365) (lf 9298122869240100470812) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575395639430) (lf 1004421476776607804) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177957) (lf 3539297)) (node (node (lf 7046750217) (lf 16107110512) (lf 7046750217) (lf 7046750217)) (node (lf 51133264076883) (lf 1099005860212703327) (lf 51133264076883) (lf 51133264076883)) (lf 134706416615636) (lf 107215269134360)))) (node (node (node (node (lf 1335429) (lf 927831143905607708) (lf 1335429) (lf 1335429)) (node (lf 15906349227) (lf 8855446078252865290324) (lf 15906349227) (lf 15906349227)) (node (lf 119311307530437) (lf 828737101985349640) (lf 119311307530437) (lf 119311307530437)) (lf 8389615707)) (node (node (lf 9731940491) (lf 1008919579315667022) (lf 9731940491) (lf 9731940491)) (node (lf 1515577) (lf 76972190040076) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 9003056024455457079316) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 8657969217)) (node (node (lf 954848892909928580) (lf 981890277923356696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 115455096930352) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 9002983988851651575868) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 1564833) (lf 123157785346106) (lf 1564833) (lf 1564833)) (node (lf 1613965) (lf 909835982755938374) (lf 1613965) (lf 1613965)) (lf 8855513644349823500462) (lf 3424633))) (node (node (node (lf 13221666949) (lf 954870335063883822) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260774) (lf 1135039055815180400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 8707691939896383438856) (lf 1761367) (lf 1761367)) (lf 114852675792889672658419804)) (node (node (lf 5301723143) (lf 119859854639194) (lf 5301723143) (lf 5301723143)) (node (lf 8120639513) (lf 891794096455729172) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861148) (lf 972875381952888880) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3457287)) (node (node (lf 84626873552489231146975240) (lf 981901273039798296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 1004413779524010034) (lf 565315) (lf 565315)) (lf 131957033582820) (lf 3260743)) (node (node (lf 2214797329) (lf 9298140903429819285568) (lf 2214797329) (lf 2214797329)) (node (lf 16175079631) (lf 122609103241290) (lf 16175079631) (lf 16175079631)) (lf 1990771) (lf 3539327))) (node (node (node (lf 13355901063) (lf 954865386523361338) (lf 13355901063) (lf 13355901063)) (node (lf 1089971177395601554) (lf 891787499385962504) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061472918) (lf 828743699055116308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1056887)) (node (node (lf 10035244966473436872716) (lf 7084252365015470014480) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 138001260109995) (lf 1004400584578973734) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471084095537184) (lf 1044953867785797680) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3473689)) (node (node (lf 14698111123) (lf 117658213859356) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1004418177973239864) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 3277145)) (node (node (lf 100617059360903) (lf 119861129461846) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092925651) (lf 1044957723592818776) (lf 133605092925651) (lf 133605092925651)) (lf 2007157) (lf 963859940119330832))) (node (node (node (lf 5033385995) (lf 13826023502) (lf 5033385995) (lf 5033385995)) (node (lf 11363716799950966112276) (lf 747674510333100044) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709622509781) (lf 8707691946493453205524) (lf 123709622509781) (lf 123709622509781)) (lf 2056415)) (node (node (lf 12013707411) (lf 8855391997673941401616) (lf 12013707411) (lf 12013707411)) (node (lf 8389107741) (lf 891806191083634730) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1098976173398655026) (lf 1990887) (lf 1990887)) (lf 3326251)) (node (node (lf 846764701413228692) (lf 9298167905236374257692) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12175328519692063694914) (lf 1062952873400983612) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16980484325) (lf 3342691)) (node (node (lf 466953) (lf 8043735292514105196622) (lf 466953) (lf 466953)) (node (lf 51132995625029) (lf 9002641686692668473352) (lf 51132995625029) (lf 51132995625029)) (lf 8121147479) (lf 117658683621400)))) (node (node (node (node (lf 1335431) (lf 981874339434151964) (lf 1335431) (lf 1335431)) (node (lf 15839232170) (lf 1135023662652391508) (lf 15839232170) (lf 15839232170)) (node (lf 117112149942421) (lf 972852292208689160) (lf 117112149942421) (lf 117112149942421)) (lf 16980599019)) (node (node (lf 9731940485) (lf 1135020368882270286) (lf 9731940485) (lf 9731940485)) (node (lf 8120639543) (lf 1062926485121916940) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 1044926379994775590) (lf 68725987057755) (lf 68725987057755)) (lf 17249050817)) (node (node (lf 116558702747780) (lf 13825064984) (lf 116558702747780) (lf 116558702747780)) (node (lf 1581121) (lf 14966030384) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1098986069003305028) (lf 16577798375) (lf 16577798375)) (lf 3473729)) (node (node (lf 1564827) (lf 8265105217603160948794) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 1004421477447696454) (lf 61028197556295) (lf 61028197556295)) (lf 62129722695729) (lf 3539321))) (node (node (node (lf 4764852231) (lf 878307492667850806) (lf 4764852231) (lf 4764852231)) (node (lf 4362477615) (lf 122608700391487) (lf 4362477615) (lf 4362477615)) (node (lf 65426781003847) (lf 945830694713180168) (lf 65426781003847) (lf 65426781003847)) (lf 139105067245805)) (node (node (lf 11745239183) (lf 123156242038880) (lf 11745239183) (lf 11745239183)) (node (lf 1515702) (lf 945837291984273428) (lf 1515702) (lf 1515702)) (node (lf 794719) (lf 882806686598234160) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 1135024762163740696) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1614019) (lf 97862910967858) (lf 1614019) (lf 1614019)) (lf 16108036326) (lf 3244363)) (node (node (lf 6509830161) (lf 117661569302606) (lf 6509830161) (lf 6509830161)) (node (lf 1843345) (lf 1062972121162809418) (lf 1843345) (lf 1843345)) (lf 8255332435) (lf 138549404860483))) (node (node (node (lf 1677860873) (lf 102265521111098) (lf 1677860873) (lf 1677860873)) (node (lf 3825623061) (lf 1004418174752014344) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882133) (lf 1098959680723877908) (lf 66526426882133) (lf 66526426882133)) (lf 1007711)) (node (node (lf 9731940489) (lf 105562780467216) (lf 9731940489) (lf 9731940489)) (node (lf 9224227824150619963546) (lf 1004410480183771174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272225) (lf 7969822200036403380274) (lf 15101272225) (lf 15101272225)) (lf 3391773)) (node (node (lf 1286173) (lf 10469965852) (lf 1286173) (lf 1286173)) (node (lf 12027736546106338197510) (lf 1044936275599810616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9224444023324234301610) (lf 3293533)) (node (node (lf 1035923583015338118) (lf 138552827412566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133605092909203) (lf 1099000919121363032) (lf 133605092909203) (lf 133605092909203)) (lf 8121131093) (lf 107212048367632))) (node (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (node (lf 101717107957927) (lf 1004400582834143244) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564376788) (lf 7748515297854340235284) (lf 14564376788) (lf 14564376788)) (lf 1958111)) (node (node (lf 14161240211) (lf 10469212184) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 122606955757610) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 7969876246530466807864) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 270363) (lf 138550143057966) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 909834883244310596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1957999) (lf 3309933)) (node (node (lf 7046897713) (lf 8265105228598277226574) (lf 7046897713) (lf 7046897713)) (node (lf 46734814781461) (lf 6936642379230459625480) (lf 46734814781461) (lf 46734814781461)) (lf 16577781975) (lf 123158389325848)))) (node (node (node (node (lf 1335443) (lf 1008913529384468508) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8855446079352376918102) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 8560090965708674318344) (lf 134704738771093) (lf 134704738771093)) (lf 16846250203)) (node (node (lf 10537246853) (lf 1135023667417153620) (lf 10537246853) (lf 10537246853)) (node (lf 532537) (lf 81370236190740) (lf 532537) (lf 532537)) (node (lf 68725718605853) (lf 8560262118987189125158) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 12282159251) (lf 15033171992) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268019740704) (lf 134148203995184) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040911015) (lf 1098993765584699474) (lf 16040911015) (lf 16040911015)) (lf 3178821)) (node (node (lf 1826967) (lf 123158187999296) (lf 1826967) (lf 1826967)) (node (lf 13893198023) (lf 1044957722384859206) (lf 13893198023) (lf 13893198023)) (lf 13577380161132323209264) (lf 3416479))) (node (node (node (lf 79187223900077411688054791) (lf 1008906383028650038) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 4362477585) (lf 1004393985495842824) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215052822) (lf 1098953083654471688) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224719037)) (node (node (lf 11745222791) (lf 131954482544752) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665770) (lf 1004421474092253204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 1098979471933243440) (lf 1843423) (lf 1843423)) (lf 3490065)) (node (node (lf 3959644179) (lf 1080987063388209176) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1062972119552196658) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 3359055)) (node (node (lf 15100813469) (lf 13825409102) (lf 15100813469) (lf 15100813469)) (node (lf 50033618231379) (lf 122609640112210) (lf 50033618231379) (lf 50033618231379)) (lf 16846332147) (lf 837759150552727568))) (node (node (node (lf 9195012228) (lf 12885450816) (lf 9195012228) (lf 9195012228)) (node (lf 7852154901) (lf 122604674056200) (lf 7852154901) (lf 7852154901)) (node (lf 66526426882073) (lf 7969795161945964691476) (lf 66526426882073) (lf 66526426882073)) (lf 909375)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 1004421475300212774) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 9002857882564526833714) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 85837127663781805736280084) (lf 954848890963263516) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023044231) (lf 1004410481660166204) (lf 127008023044231) (lf 127008023044231)) (lf 200119438647402) (lf 3440993)) (node (node (lf 466983) (lf 138553095848026) (lf 466983) (lf 466983)) (node (lf 8929188018558074372242) (lf 129757338239068) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664461525) (lf 107214061027352))) (node (node (node (lf 13624369291) (lf 16107462768) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 1004410478438940684) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278171) (lf 7969903248337021779988) (lf 51133398278171) (lf 51133398278171)) (lf 8658067577)) (node (node (lf 1946361877) (lf 981880382318559256) (lf 1946361877) (lf 1946361877)) (node (lf 16980123837) (lf 122607492284464) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 8560262128882793775160) (lf 16443580645) (lf 16443580645)) (lf 3473719)) (node (node (lf 221199) (lf 123157516910646) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 972885278027612228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194347) (lf 3457393)) (node (node (lf 1342130966965370923) (lf 8855419053356566134862) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 51133264076821) (lf 9002677715489687502856) (lf 51133264076821) (lf 51133264076821)) (lf 66528306077753) (lf 138546787147800))))))
set_option maxRecDepth 524288 in
private def p20527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x97c160c30905810b0e18482c2887b12ec21e443f897610fa1cec4bd07390dc6199837086eb0ccc1ba436f86660dba1e4c3350791133e25b84ce899b12dc2664c838806320a689c1b91a250b4e18882d2869b0cdc1a6411189820442194c30f06510cb60e1832c9b7b071c6de4db7862236da6e3c33d1b8d36560db8d9498d31a446344da38a8a368a6c7c5cd1b1d37b60df84d89aeb011c6ba4c478612311a1a2c3310689045e18a81169a77140469d422f862a08ba11ac31504690e9e26283a689171304245437f86760dfa143c313050d0a2e189828a851b0c4c14642d986220b620ecc1c703b107560e381d483b7071c0ed424b8396092a127c1cb049d0f8e19e83e287bb0cf41ee41d3838e074a1b3c33906cd11462618450889f130c227444d89861132142c31305090a26189828885e70c4417942538396094a126c1cb049909460e5825084170724105436586720d921b0c33906c10d8e19c836287c30cf41f0444989861122225c4c308950c9e1878326864b0c3c19244938982124a247c4c1091d1236260848c89231304248436986720da21edc33d07b5366e0de8d9a9aaf130c6ab46eb83961baa6aec3131ab9352e0e38d4a9bd713fc6ef4de989fe178a6f3c1311bcb1d7c366c7910d9908c60e981d90a3e08c26f1c0f102291b8637081869bc313bc2f146fd8f221bf26efc5830b59377602b8c0e845719ec11581a486d3014429283689bb702fc05d80229a2712dc34884ce98f331e41f58405080231da63ccd1307f20fd463c4d139902103468943df867a0f7a6ecc13b02bd375e27e85349bab06b43b3815f0dbb1c7436e42d38c360b4a269c4b709a50d36014834c9ba7146c29a45818b0215fc27d4dd18ebe1e3e3c8878e9b9f02640b94dcd8a3614c268fc04500b3009c02c4c8d991a345c1fb8d1e9b971994335864487bf173407c83de9b93248c02b88e885ab0c4416a46ef8e1e1bba6e3c0f107c13716008801900b1370e6dd8dbc9b83005402c4dbf898612fc23a4dbd808a07621edc4c109860f6a6ddc5230a3e19ea6dcc33d01e20f7a6dbc61b05a90ca634b83289b6b0cf41ef41238516048c02f4db3867214641b24d43838e146c0ea46f19a861bc26d8c0a904490b5e18882d69b5f052c0b84dad8cfe17543194233862a08ca6d5c30f037a0c926d4c22f1b4f162c2c384fa88db10c42364341865e0d02101c0690405369622f845d13c50cb634d832c87430e841bf46ed866615143768da380e2080a61fc5e50b821092392c7590e491b163ac86c49873140c32185e28d8f1c3c3634c37986e102c1f98c38986f30dc1fc8c3e9b4313b427786229b3f13942738622920714944814d9d8d36070c1954d9b8602366634b832a9b2f1a1418d4d95896e1a342684d9383820caa6c8c339098a130c1b44d8f81f20f8a139c30b04e531a61838c689b1b1ea43784d8b8eba35ce3cf86d68c2b185c30a84fa83af071c0eb4903838e240a6b6c30f0659358e27f85309ac318643244d038af608ec2cf4d01896e06e463484d119eb1c643b1c7650ec531a60dc831e988f184c0a182c089b312fc26c477389820c44310867a8dd7173407c824e8d4f02dc0bac1c101b905ce0b9818902e91a862708d730abd0d16289803d06b107fe27384eb1ac633fc27e84ff1a02340c1358cf51ada09741a28cd70e3e1c8412886a10d4e0aec16286eb0ee6329c29f81ff0aba08ec65d43459ac633fc2808cf709fe13f46808d61188e0cbc681826d04d609746348cf519ae03bc015816b022a0f941a24d898056361e0b5810c9b0b186c33d4d838d2619126c0c6190c8935fe0ab810c9afb1d2c3d486c89af718a42af4d798d4e1dcc2ae4d778e521c7a6bac4e909c60d926b9c7710f321da26b8c5970ab935be29e855c9adb09b412e8c6901de335a6b5c53f0ab935a61a1855f1acf1c846b2c78b0ee5358e0f68cba9ac3156468184eb09ce0cbc19f85091ac209b466b8c6904d603bc1288cf505760b1465380690a7e080c37586a10e3e1dc41a285d90abd358627f8d5f84ba340a6aec5fb024e0a22399c7330f321c7a6adc0130016356606b805a9aaf17ec093844c9aab06b40c384cf0dbe1ea43ad4d538e661e643584d51823a17bc09a86091a9f1b443b287949a9b107c03141178b0608ca088c619091d018e08b800d02210186031800900c1352e28d827d009a07626a4c0eb021903b629e855e81d703b407581a49a8f0c54118464d898a16341d3464b8c96198c3264d33839634ca398c7590e613516330859f0f4e350e3d4877c8e8f1e6439947298d421ca2395c7990dd51aa635487468d471a8c3954d41875211ea69fc7370f161d12376c3730d561bb269ec55f0e771ccc3cc8770845b0c5411646ab8d561cea69dc41d1a730cdc1a64d378d061a342ad4d3581e2104c08a46bd8f021af24bec121024a008a48ac123023e008a195c30f0655240e02881d885e70bcc0de832a8bd71c143d4879a863b0c1c18e45e58bd6139c2f2429185222454154829712052456148897d052a2452148c2a305220a844824d3381de170c1274d318316064c0b84d2d829605246964d2f831a06540b84d2b84c234aa696c0ef004613e41284d2b84d632fa694c2a105461fea693cd2708c2115c50c4d27944a115450d4d2580560452641c3e907f6320a691c1b90635) (ReplayFast.packedGroup 6 0x34ea75ec5c304993aee03480889d7314fc1014e39805e38e275bc6430bc93ad627f85e69d57009c7554eb38a1e00d41ac4eb1888236e2757c5b901d20f1a756c4191d5703c40894ea98a0e106c1a64e398a0e38e2568c313061e0ad41488ad09d4f1084752c02f1a713a8e283834c9b8f17046e34ea186260c3c1584e9f86260c5474ec04503a510f622f843c9d370bac3ac4e99861218443744e978df21c421ebc4ef06ca0f5a117c1c9038e08ba1ebc3d708a1171e2e585c69d2b184431a4e418046376c7204e938bba177c6d34e2d816238b2748c6650ce216b2747c4970c1e1a0c0d68e2305de348a746c09b037605c2745c1530c42123a72bc6831cad3a2605980b500451afe35f831e9d0f04ec30882c09d0b1a542ba82f90c913a0e2fc828c9c430bf41954c2d836e388221ec11d0bde10f232cc65903e607ac65e4659981e07b461645998ebe1d843c7877b0c1219642cc4a2388ce11745114e8188a6119c22d8449123539c614e8e709cff0a7413ac11b0be209d273ec91f1b4b36944e84e6b9cd6248a73dc12708a1385e0d98e1691fb125c47e4d2d8c1e34b273cc1b3026939de73a89d508ce246a73ac45b08ba248a739c5ef0c0939c608d8e669cdf00a402f4e6d88c6272a735c461123139a6005801300bd399e34481b308ce385a732c49f06e9398e0d882eb0d0a0a8418d4df98622052c0d242c3858636de38387128f5f06e46fc46df860615d4051821c8db3052c6db45398b86179a29bc53709c614e20e7c0bf039e08ca36ac6df019d04a60db84b701a21adc35e86ad0ec204a426946af879a1132097c4b708ba04743d784d2819304ec18481a90daa057406480cd0d5e1b3409746d58db21b5436686ad019604ba72ece5d029e092a730c5030bc539362c68e4c9cbb1bac72e824c9cbf03fc0d3815e9837097460d4e5d8b96123a72dc0ef04953966093844e9caf133c691cd230c65395617e8d9c9ca7178c2154d2d8d0634b2728c233039e0ada727c33d06761232726c0c30465392e0c180d09c93009c02d8e47802a0432722c6cd0d5d390e36e86328daf129436b4e41840e351a71fc083043138f61e68d5686cf149402883669a070bc46814da9818636a271dc0270f5a008a700c6191c0138e62108d389bef06e46fb4e3781de044a71ac4e509ea179a719c56d0439388605580ce9a07340c102832b03120634710475b8e961d6c2694e1f8d32364a0a4c13b1c3d051e0a381490045387e1738e1e9b3307046cc4de5829a05c236fc6bd0dbd1de62698de5026d157e2af86b50ef138c62b486489c5f17cc33d4e2d8afa0e6a2e3c5c70cf538ae0de8e298d320caa111c57d044536be0de8dae9c4f1c643b184d28d571aac3714e258aa6082a711c4a50d061342681c2050cc6199c16b81950f491d963b0877b0d7a1d6c6c68243015215ec681876503ce0342710c7a50cda0b5a70fc611058538762838d389c371dbc3894e198ab20e5270bc4d31bca04d270acd8d0d6d155e10485569c270c6c6f881349c2302c41ce4e0f8c42124a18ec23d01520c7435f80ce8f4b08146a346dd8dba1e92706c1430c260b0a705c20b043134b669684d09c13146c0eb4e07823a04d2702c14d0921380e1e6848a9c030de4248465182a6188424845a18202057a2cdc5a10ca2166a6ffc1ab1bfb1a3c18e46bf8d7e1c626fdc0b71a8d37e6348831c9bef1a4418e8df599ea13426f9c4ff0a691e1638d87849be31b4438c4def89a2370e3b187829b63160c6a34da98b1a351a6cbc57d044935a62808d558a3214d2360c0d10d82167a6a8c6a90e4534b631a8d238ede1d72196c30f065934060068db48e4b0d0c39286e28f5f1ab43ad47ad8082010c0d247ab830e1daa360c6c10f091ea605580d08f4f160c117479f8e1a1d9a3cec0f90b9a0942115c31504550e8619d83a08f3312dc6aa4791865e35a2118c1c70461048e18981228f170c546d44789838e370a3c3c45f1aa11e061838d008eff072c69646ed80e21bb23b2c30d1b611d661838d968e8300946ac431f860e0c7a111c30d04450dde199837689a312dc268435386620d4a1acc33106b109d61858274844b0c34112437386660dca138c30b04e10afe18482be8e3b0c1c691431b860e0c6a18cc30706310d0e1978342878f0cd41e3435586620d521abc33106ad0d6e198835a87870cd41e143cb866a0f2a1e2c33507890e6e25e839a8da71c74369471b8e3a1c6a386c71d0e191c0e38e87028d831c7436041878eca061a36dc7650db51c3e3b287408d7f1d9435f46d18eca1b42003c70f000d1ad638786b48eaf1d643ab403f8f0200fa3bdc7810efd1bde3c886f68edf1e7c3ce47078f3e1c1a37ac79f0de91ba63d486e88d5b1ea4356474b8f521d2a39fc7a90e7d1c163d487048df31ea437c476d8ef61e223aac77b0ea91d3e3bd874e828b1e2c0a247538f161d4a39bc78b0e6d1ace3c586b28dcf1e64373469f8f321a7a3a1c7990e8519863d786608ed71eb433047698f561982374c7a70cc116ee3c385ba89c31dac27046e78ed21382372c76f09c11b8e3b684e0830f1b9c0c346df8dca061a369c6e9030d1abe37181868d5b1b7c0c341458da6051201fc6af007d001e35680068d4b1a94003469f8d3e001a36bc1ad096e13443ae879f0dae04ec0af879d0c2218cc3ad87a90e0a)) (q (ReplayFast.packedGroup 6 0x2e22032cbe9006e2e24032806d12c20e1c1c08bb2870f2f6c19b84c3098211f45e18d8f12162c6c59e406d952a12fc261819103321304239840f083a2f6c5e18ac702da05640368bb3046b11f44a8406d897e130c239841d158e103c5e18bdb00a61ffc1c38af917ca14fc1fc406580ca2ecc01b83811711019654a8a65006e2e240c8819909822f6c0328dbf081e10745e18ac702da11f40ac895080cb08445e78961025611f4563890b178500de5f4803707ca08d201bcbe904da01945638be91b6a16c41de892906821c8c3aa871f0e860cfc1978211147219bc33484bf098612d426084c5055217545ed847d08fe2ecc3ff8af91d9612cc0ab81a700c6108c2298037078e288406f86450ac63c440864037823a17bc1e081310d921d2c356843f00da00dc34f4ecb842212fc26184671e1d01965f48db50b6224a41a087230eda1c9c35a85db17b61304262847d093e18a45d98be50716152c1bf8a9500ca02226dacbe9098613045e1833d1b1e097459e492997d2130c260892917860cf46c78b3d12c225ac58dc25f158d25ae2098efe92c3084425f84c309822f3c4b08ecb1435258625f84c30982117c766492997d20d0438f87430b620f0c4b08dbf125125861de833f128339942114787855e1e1a49cc73306810f760238d90846b10341fa8235158d0f6e1ee83db001a139c69c4931882a3c02497c50708363a92496c4c3098a37b2495cea5158d24a625f84c114122f3c22d8a0a921f12fc260896908b625aa485c4171dfd241e27a83e2920318942f148ff897e13044b08a0d0932284a47cc2bb06091ffe26084c50def02042aa837e8873170c1284437887210dc1cc83970f5508d677f8bc2815f12fc2628234815b02b4057869e8d671db42ed42359252116c4954211842236d4492421197b612fc2608db511f206440cc82110443028c0b6421197b612fc2608db511f2084417e82350d0a3c3411082db0b9e0a3c07d86b3092e128438e892f0e2a106421086f717862e241378eed1dd11ace5ed8211097e13046da88f902d61acc2ac82211e1224e424d8931083e10642108bcf17860e542188f168d672f6c25f84c11b6a23e410882fd046a0bdc16d82210b9e3c34147891f0d0a125c38e890b0e2618443b78630846b12fc2608911092e243a108cbdb097e13046da88f90cde19a40c8819916da05c43168be504220b94175832b05ae241a110cbdb1b6a2fa478e8f1b158e1acc3148be504ba2cf425f84c111f23c3417b820f1cb609dc57c8677034612fc57282350ffe125c11089008fff130447f822184422c6a359cf1b158e2f6c25f84c11b6a23e478e816b152a2fa40ab8f09098a24f43ff892d1282125449a810904ba2cf478c8bc3078211f45d98f1f04a213bc27a837f00ca004c0408d9115f22e7c75d83510d653c7e5ed8db5097e130447c82f71e3b2fa41358b6c9e3709b45f44f198986130477e4f17973e130c26084c506c20d8c276801306fd3c5600d801501de364459e84ed1dd20dfc23e8bb29b6b3c346da8f1385fe0ae26dacbdb1e1219bc33484bf098606440cc84c116da191c3248f131e2a05c4015838b1766096459e85c301de36d40898bc3083e11f45e7893908b624ea78acf130cde19a43238f0d1e12067c26181910ce613146a68063179e10645e18431173e0da478a80ef051a0cac15a4f15898a130c086800906c53c4e5b68269158d3c46005837e9e1b3c345f4826516b123e647c8f111272129449e4f118932127c4a04f0f88f22f3a786cb591e1a0984131825516da2b1c59e85c301de0bdc1284f0d9e122d640cf84c30ce613141318255158e2cf46a680631a662f3c20c828b06d22f0c2188b9e844702c411149679e1a130c2608966935b35b44d64967943a12644b34f0d8986130424b84a512c53c2e6e1859e8d671acc3524f098986246a783c39117c9369625f84c308ce3692782c04500bd29ce5398a949e0703c41f14eff8986130477f4f018b820f6a77fc0f107b93bf619e8d8e94e707b45394e65897e130c23c4ded808e0d8a6c2c6951bd935ee24b895a91fb14f473248fb9ba2181247cc8f911fa23ea5fac41506991dde3498d848eaf146c77947078e0e0b02362c25d04da2fd21fcc3f90b62038c0ac8d7b0ee21ddc3ba87430d8a1d5c3b683c7020e04741fc85b101c6056431481070966176c1338e6680070f1c00183589df7151403483750e7a1bbc35a82010472021a77cc61909153bde035808686e701ac1b94ef58a1e00d41ab43738a7a0dca779c27703b13bc613b824e9ddf17ec73d4d3d80d614f469e83729ddb35441a04eeb9dc61812774c0e90b720f223b5cec90ed53b9e28185e89dc71c6c3cb4ec1804a3b02732c3411ace1572568c53f1af52986035847d06e929065308ad103da07cc5204b1981da14f47324a419d3e2902530cad11d3e3b8c58c8a609dcb13fc20d8d389dc70c4c56883151a851cc6189830f05211b8e39886e2963307ac58c4ee1823a39cc76fcd4f02613b7627a85e29db717046dac0f1083236d276cc009002a044a76bc24d049613bc00a81da9dab01dc1054ed380d2021a768c5550102082a767c54506e53b362338a189d9711745124ec9897a02c40c34e6580d639940444ec78a1e0d4a762c0710a8a0dd2761c06b01113b060238d589d7f17042f04d3b805e) (q (ReplayFast.packedGroup 6 0x15140428af7098215d41078089141a0bbc5b540859dfe2efc19984c3098a0cd41b689ec80db130c26285110a1e2b8c1b48b9a80cb00dc0368f01040610dc0428bbf170a01941f4815a81cf039c5cd406580da00dc1018437096602145c28f01177e01ac1a0871f0e8e1d0c1a883751dd2151459c8af70b6a0b1403243519e022efc19983350986270a19ac3c10d3e039c5cd843102b736fc5e540e78066130c2628362810b021407383ef07ce36fc5c040e79e0212fc2618b7d07f603962398bba810b020c1ca84b300d63c04042847d16fa0d0439386b50112055c0ad849f16ca190c47f4085896601ac780808516fa0d0439386b5078e0222042c083072a12cc0c8819909820214072817116be056c4ad40e58982130c50184c513de140c03583330c8617a427785c316520cd40748749000e00cc1a88d9116e9021626284c113de12fc5048083072a140c2ac84b300d6173c0c88199096a0d0438f87270e461d1c3a186b50eaa298419a84df0a860f2407280e7078e256c258808502e2189434180ab036e0b6c31885e90f46170c5198186878f020c1e38394896712cc3138bb68da712fc4e346278aea1792259c0831c3110de2838ea4878f12fc26083c7141212942ba8a0c878f12fc26084a3094e15d451342039e02020c0c8819915862ad40b68ab908fa0f1c565853d04050f1e21b815b078e2aa221bc4bf0982256c4b484a10aea25b2036c03700da0e1a1e3c20f153a3bec550438783da2a8219ac47d1dd1080e53087470ee214f46b88aa080db10841c383e50842106420f806d096601a421b8bcb177e2ebc5c283350a8a0d0438f87270e561d0c10185b5167203a42dc83c7000e1b9c21880330a1636445cd4437806e0f942108419083e01b42598069033219bc3138ba717562de41a0871f0e4e1d0c36984df0dc210dc59746e188322e9c19a841f17560f9426184c501d20f1c003843100660d8c5c846d38e861cac19a8069040616d459780e90b720f1c00386e7086200cc2858d911721189e2a2862716fa11f4530873d0e721bbc3548ee9165216d4101c2bb0405189e2a283410e3e1d1c53085b783da2c422dac5c30a9703bc12844b38cde06645768af115e62bdc23e83410e3e1c9c39087470e861ad46b28ee916322ba457e84378b8603bc1288c3905ad01b6210808300da0e521c3c083072901b601b820f07ca108420c841f0106130c0c88199098205c40368b8116fa2de45c28b5f08fa056c487896280db0d04032c71f0e4e1d1c3a186b503e2078c0f9838700d6022404380c700da2dac5b2847d00c90e1e5b18259070d01962e78ee900ca0e1e56d8b4d165e084613b8d3280cb3ba4035837101120dd404384df018e06a405583c901ca039c032806d82b6297c68f8ae280cb12d451a826f0dea1b8201bc4b312562e2403283e5006e08441c38157086e2b1c20c8bc306821c7c3a18ee9167a0a9469980ef16b209dc036810c886f0e1c07f8210870f24ac5c4806507ca0d041c3854b17b62b1c54a87270d6a10dc0448af900d61d2a2a5c4b312562e241c38a9500ca0f9401b82110832107c5e18bdb179e0d0438f87270e461d0c35a8755011212ac002845d078912ce5ed8065096600dc26184c108fa2f0c19e8d8f08322cf412d8ac689672ecc5ed8387152a1ffc57c806912562e2403283e506821c9c35a8437158e12cc5f2853f0112127c3c844b3870e2a543ff8af900d21304262854b06fe0224005801b1afd10de1c38a9502b23aea1c3c065006e0e1c5e78bdb08222f0c1c28bb308fa0e145d9892b171200dc0328387179e107c56383e506821c7c3a18747042212cc08e84111786038c1978a39097e12d426083c909be16d44b080ad06ea01bc21b843f0e9a27640d986d2886f01941f28037070e2f3c2088bc312562e2420f8ac717b60d0438f874301c60f241978727096625841a880070b6e137c1088a39096a01bc78387211aca1c8c3aa8967095612a40d38627086d259e0d98d37086d258603283e5006e0e1c5e78411178624ac5c4841f158e0d0438f874301c60f2426f874706de2582259c4b312c30e145d9462d8f1e1da2259c92b171200dc0328387179e107c5638bdb08222f0c07183e508fa3bb41e2438b8e460d021c3cbdb00ca0f9401b84c1098a299438f8743070e0e2c259841900562f0c2188b9f1e2a0432259c4531256019426184c10c590e2e108838708ba2994391875508a624ac03283e5098613040ab84ab09660e2c316cac7084a0cf46c7825b16790e2e0328037083205ac5e18b6d08fa18b45d9838b17c90e1e532871f0e861d1c03283e5006e258420c802b17860e1c086816b12ce0e2c5d9847d078a0f0c00284df06e90e1e01b806508322f0c1f280df01de0e1a4b3cbe50cde19a425f84c316da19243168a210146259a532c92b171201941f2834092c31304229892b00ca109426180370b820f8c00a8211158e04ac3a08a6492570e3c0328037082a2f0c20d8bcf04221084563812b14ca24b45cf843117b6130c0c88199152a05b4494c159129d019601b80651712141c495803700ca2e2428382111b7e2f3c095834d14c9019601b8f01178601941f78bda8e971ffc5d943f9807a144c1ab4387967a16e41e3406d95ca009c0f08a6480cb084425f84c308e6270c4e3845d179d00de0328037071e) (ReplayFast.packedGroup 6 0xf764e1845d138d022626184c1067a363c04483c984b62cd2044c4c109860cf46c7812b0111056e732815a86b3399404f83ed06821c9c36384bf0982246448e891f06b212fc48f84c3123639d45e5435981f6130c2608499084a041c2e080df07c5027e73284bf09862e0404f83c906b229321e4c3f9013f39945c084330a5201941a88a7f07822df42188b85098613044e7847d070a2de2044c25b148d000e0018e6515bd000e25f84c30a52000c56b809f011228fc1acc12b123e39d448d409f80ca0e3c53840038866114c1b48529013e01941a88a7100062b7477f841907ba0dd2001c331098610c41f4887510ee0d0438f87290e86000c1ac86e7006616c42dc8ae707922b3a04fcae308660fb41a0871f0e5203ec1b484bf098606440cc84c1080a273c4e88359093200cc01a894f147e05b404f809b00b5101621984c3098210c456e833d1b1e096c567408981f612fc261819103321304571808915b60e24538816d02b2253c4a9895108b60cd2044c433146203ec261819103322b8c0448ae70a0e10145fa8a7102da2b740ac8431129d02262fe8088880b0e2456d84c30982141c5718bf509062b721eecae70bfa2b7a159c6690322011413b8ef3056613bc126832b04ee19e40d183dc87f319e40d1826d04d2098c12d840515ce2dc45ad8b41008a09dc77984ef07f1101612d8263080a3aa456b8b47165209dc15b440584b6098c134843709022b5c5af8b471652170c20244818866096c13184c309022c8c78c8b4f0862246c6d289d48903141c0148d390866096c1348415090212c40f68b048963170c20a84330962101456e44b189861304218840515c60e044e7847d15b5101633b81a3008a1012240c0fb098606440cc8b39166210c42408b2f071205b44948a768903130c2608480890710c4240c47d139d10de12d826304d219dc0d18b5315be2d9c59a80450b86101613b81d3049a0b146a343ed87ca36fc1f283ed1e0210dc5f08405179510de20583ff17ad0fb61f683ff07e62eea1f6cbbf07da2f2a219c43703e610ca239c0ef022910de49681ed16150fe612683dd858a08c21b4c5290a16144428781f308660f7456c836906da0d421b4c5110a1e07cc219850b15b2096c1318369086e0fe21b4c4c3098a0da221bc0451de50da65968369159d10ce26184c514a20da451f43f9898613145a4836915a50fae1a880ef07d600ac051810c87d7019453943db80ca0e4453943c9805619bc0cc80ef0b6a008c03b8d8705ad0f1e2188a1a8783106477f439784ee09321c3c4c1098a01e41bf4351870e00da1a2c2a1026237c418d40af80360452032c065070601943ff8e3e80db03bc0864065810606440cc806500da2b0c55a816d015e2b345618351068a2b345618aad080e13041de842b13890d1626184c106890d4626184c108fa0d1655c833d1b1e097455240af959a00dc25f80af157e17f41a2833592ae12644f14203866a286a057c085157216c41018ab10a1e02ba101c4c3098a0d8428580af84060e3429e8aca810b130c260840f07b501b6032806d010a0e5c057835112160dd42608bbb08fa2772057c06d00ca02141cb890b006e0d441e085fd177616c401b83c9015e14441e343c98a1e0f1e101853d071a2f4a1e0c4bf09822f5c5e3847d13b2130c260845b139d0e661cc85ff0bfa2d4a1cccbd70c022d6a1cbc03717720e642fe839687330dd41cbc35117550dd625f84c313c639d44ea4351883a36fa199c6c90269000e26f84db00050216732808484070ccc3558a60810b01b40328037010a2de410181e315ad0d1625f84c30982286c512833588ba24ea101cb8d170217f451b84c3098a0da45ba8089897e130c25a84c1098a26fc4f189dd13aa0e641cb84cb0992120c240843508661eaa042c06500da00dc04480850bfa080c19a81e714b50cd6013825d166a3c64077832f8846044a101c03715be0db40adca5b03f22c4a042c15b010902be26184c515be0da45cb4089806e0224288850f015d022601b8bd704060d0438f874717720224394832f010a0cd407384ef06a21b9c1a28ae706da07cc535436d804e3c121a2c4bf09820d141fc845b06da27621a8c4c3098a0d845d1433597ae12fc26184c108462f1c23e8a0908b6280a101c40707f62f5a0adc4bf09821374288850f015e056c20384230682282c5088723092e1aca0adc4c30982131419e8d8f02b60da412e8b2c82b7097456740af8986131457383691745021619784c1010a2ee45eb83fb06821c7c3a380890dce277425f84c3098a0db450089f908ba02ba073c4c309823c0a044c4c30982137c2d78a611e062f1a042c66f0cd212fc260840706821c7c391876d010a108c5058a11092e12642ed8a1712be16bc2d985b10c8e0bec2a58b30810b101c19784c309820cf46c780f107c616bc2ed86290c5609743738b3f165e2c942a2820f15d101b603284c309822f840368bbf067a363c12e8b3880db01940368085077a2502042c03717c2242c20e8bbf179617f426184c5010a10c45cd8369125a2b8c0f38a5e810b130c4ea406d97c23bfc5df85b1006e01b45d7806b0666130c260808517be14f46df8bcb07d617f45028a0b078210c437280e7000d02160428b85005e141469c40859dfe2efc2d8806d175e01ac19983f506821c7c39386b50dce)))) (q (q (ReplayFast.packedGroup 6 0x153c1054b198a0a21aa588c4ff0a2924a60c5892890d739dc73e464f94fe193a3f3cd2910d60aa43f34b0b821a10aa582c1c904312b3e2788ace95fb0e841ca4af990c20ba4406407580ea01cc0d24af381ea0b1c1254af180960d92576c9f91cf92ba62338a7295cf109421685c10bc52b9619e833708451ac635889e28bd717ac74a415f8c1e127c09e815e8b1317543448588906f1f9c14e883695bb190c2f446dd83d630122c7c4ef09ea163a0afc15f0dba36b256dc11b0be228fa56cc2ad1cc6175477540c985c6032256bc3cf08992b4e2b4864494cb129c5324a738cfe06b45394acf89ee163a565c2e110e92b1e1b28eee956b19b433385dd0c890f4e1e9837909152ac6015810c9553071c0e58286954b37443034a7385de12942ea858994e6133a28ac5150a5d0f062c483c0954319fc2e986049513049c5448eee953b32242cb8c86952b353c21b4a8d8baa1d6a544c5cd05192a162268449024a0d9253fc33d06721122362c1eb0d8929de0f68cfe8f1307240e387888c9f25f4227460b83da077464f46078c16193c3034a738ebe1d743c7876f0c0a19546d64a7183261142532c6330dba057a530c78f0ede28ce2ea8a3294a311e4528847a94b707b40ee8c0694af1a0c70b440f881e1142528c3cd1ddd29362ef8368947f3b7c3024a39803600540624a37824e0a3251acdd509a11b2e2ea867f0d961b443b78795146718c432a86048c5b183c3164a318312123a0ddc1bb017104d66be81349453046c2644a258d2237d42c2443f8bde10fa50dc68d09a5025e04b8914942f119c4d14a159c8a04c24a0c685128128466a781348a2711ec1e6847886b7144c1ad4a0f826a353c3024a0d824e0a2a500c0f51401282e0d582ed0eb11b163628bff04b6308209bc13717f928161e68e8a826f096c60f4133826e05e40994a0388de0dd236bc6830dad02fe1b280bf0459257e02681d892870edc23c49418362384a49fc04308a103860708943142a118c514493380a2075a47dc04d12bd0e6e4f3846713c1051634581b112810386070893f08c224ca070c46708ca283a037c5d511f6134a02ac5d50cfe02ac25e81af0c0a1e543c686d10e1e061c74c86e9026204d41cd80e100de183c07f8055028a1a92500c2c704a127e63588e6a93db06cc23385f102361a24269875f0d9a1bf43c784c90262097c30249dd8cfe175430247ab8be2046c3d549679a9606924b1c04500860a324b0c6890366119c269495f84fa07624adc45f1c0d21d60dc8874928339fc74b831a92770edc23d49319bce134a495c16b00c524a60cd80dc921f344c67a858490eb1a4471385848fe307046b647ef808e36ca3c8cdd109a5026e0dd809b01b91e2605b822c8f0308a42c747798312065406e4777808e0d921d1c3a309051dc601280451ab11db633686670c911d9e27384e304ee3bcc00a82528eb7117c770474d845e39023a5c1b30ef104be0d9812e8e4b02fc72843a18a9a0e8238ec4971a590c760da831c8daf0b9436b46e79d3e1e220b0c49902c1022622d80888dc30c443bb46b3861a3b22358c4671cd91aae34c8d6c880b17ec202469f8a0e2fd233bc2e71d0d189e2098eb08bff186c74245db837e37922dbc1ad1c451616348871c8a8710646e3453b83d21962288c0eb0229143e01381128a0b17ec72c44dd89fe374a26dc5150a2e19ea265c1bd1c4113262f88272896b0f34259c14d091d12c6027836287af064c0c5816c8243005409083d6890714741b2448180960692236c46d19e209b4630446d84ba096c647443d8b8e094205cc4c50172069221bc1b10261101673d81270822113a1fcc7ef0fe213ea1f6c1ab036a06c4462423588b608d21f1c7530e890f7623184a3190909be123826e87b70bfc6cc43c18b0a13ea1cec6910f010e1e055857907390dd60e1869b09b10da6333866d0c89058609e8160856706b40af4161835a0582056c0ab015a1ac404342358d1239ca0adc7670e3631a204fc4bf098227644a884a513bd022634481b30eb610f2001c191033214a473280891262027c0018a8d1776019407d816d0a5201945e5815909820e0411a8baa800702244988003177e02242838ea7086610c429483510112000c19f83f90986297c095891a800710cc04f80890a52000c21884c303220664159894f02da03ec210806502b611f41c08a84856710c425f84c30982273c24c89d08007027c0448931000606440cc8529151201940ac80fb02da0acc0228e6e8567295c09588f682b7130c260843107ce280a04fc38f01133994219833106d214a404f808900ca0d441ed83c102b60acc5468bd317762cd42dc87250a7614f41c38baa8567056c294808906a20f0404f852906a210cc001836d06861c7c3a182b303e6295c523834f88623aba159c3e907f62efa0adc52901120d441e08e65086601940018d3304ee056c0f88b5282b7130c26083750c022d3c53d8431070a273c5a6847d16a902260ad8e650792000c0448e6504c60acc5a9415b82b6027c1f6843306821c8c3a7834f097e19cc12d83dd1e320f8c740891e87c711b42db43dd83da2bfa0adc0030112011426184c102b617041f1800d00bd056e732815b03da2c4a0adc3ed1cca03ec212815a86b3090c068415b897e130c1ee408987da399407d84bf09860d64044815b084a) (q (ReplayFast.packedGroup 6 0x31c548859104e216a45ef4271868223f43938baf0d6a1ffc7698af6840312fc26283bb0b222e142d48bdf072a0d043ff872115ee35946b541818282297c014818107722c5c02e81dd008a2b8a0c0c13f0a0214cc0bfc51b162e07745714177897e0f940bb8be11e022efc1f4847b179505de200840d07ea2f2c561896b177d05060f58b16827f00dc0f68b16807f1a1415187590e2a29843894007852e091c2f886110cfe175438886f902ee1bcc3c6879b0eb209bc4ee86030c6618c407d83ff04e21c2433b8c4705820afc0bf817d030204e409f81410a7e132433086ff0e06164c28681f303c6001c0838d790d85001e229846708be0804003872f0d461aa401f84e08403080440e8869037a0bf40b7420186ea217a003c0070e921b9401fc3c50b75001e3778007040200fc2be835284e31754308867f048e0a5c37c85f10f1a180c37e81e304e105de14b824702ed1be637c870517352fbe25281ad1cad162e18a858b0cf52fae5f5825d17dd05460a88e069c370bf4714432583820c9259fc6331c362cfa710c95301fe247a1bec61d09f60df42484e198b7e17042594e1382a6188416a45a1894e390c2d04e1189fe1782707cd3f1b49381e0a780229c0b1864249461f82a6383a30ec61d0c3e13ea6fec4b9096e27624f7c4bd097212dc4fe846f13dd37d6007801f021d02be00580ae9be307e45834def805e105c69c4de7880e2f726edc02d1a7115166d28733068501c625e84b900e215141bb4b1d83da2c722adc53d06de1cec2ad4d8f86de363c6da4dd58bb234f25b3c16b16cd374625e84bb136d371e394871f0685369625e84b91b49370e2008407179136d625c84b71b6916c625c84bb0b620f0a1f1c4b9097616c41f88dc307c60f0a6e1c4b9096e18a41f884a89aa312e425d83f50b6235441a04db58c5212a26a8cd5107850dbe25e84b90a7a0dba6d6c4bd09763b1a6d2c06b06e1365e0ac84aa9b2312e425d80e30789363e3a387509b0f07b458f4d7d8e523aca6b8c4bd1adb12dc4dd4d618316112a01ac03506a9300634b8326944b06e45124787835e015c3c3405180a2300262ec26d04ba3172600c52506c9182e3058c00889f17dc2274d5f89da139429a4d538b8e09324b3c05711ed17264b381168177004c05d81d9022d17162e485c50cf52bc66d9851915e2014408b4d4f8a36076269bc5bf0b7a19ea1e9c61d07a534b6084810b1bb5348e69184cc96a702c46cb4b5196a62d440d240d1836a0342304c5ef08be182268fcef71aa60dca35fc1b500ae08fc068c6bf01a110fe08e845f087d325e6af8cd68e0f1c1c0f88c9699ff148433d4cf589b614ba678c22f0046376c0228232993307740f48c9899d7003c00b805c976706d45d946f186760cdc1ca42258af61674378822499d313fc29784ef1d6931a6277852e972f13bc578470798d232f20bcc2fd1b2505de0bc81770e0d1c4638a87110dfa1c145cb8272993f19b433185ac98c7028c0b94ad7800600da544c5190a651e0619c8c628a9f153c3c048cf835e233a2f9c5f315ad286e2fd8a88941b15f470841218be60482499c6191c091b662fd8a0c85f7149449940ad85f61b62033c067015924fe023893e9397272c50d4c9783be325a644c9e113b612644aa4c87808e010c228847898d3078c6494c638a3a13ea630c689099d307e006801500bd301e06b821c980b003c00b805e9803333c0f18c9497eb2fd44ba823713412fd611d824112e12fa6336867108a22f960c9848e97b70d04254851f8ea61c820eac51f03a92ee665d8cff03f230a252dc68d1bde16723c2ca5b17711a3e3c2868e8f03147c3c04bb39bfa1e163c28bb297a701c47674a5b83d6296a5e7c1ef18012f0e28f81d697732f0c5dc8c18978707cc0f08c96977707c460c4bb983e6078c6004bb7982e078464a4b659dde11e2594cc1703e6333a4eac5cd16c9157e29f80690abe021a4e5c68d1e15103e23d840f08f1270e59489c3139611644ea42b3827a126415949f988fa21e2358c9f90d62247a347c68f063d20de227886a85370a6c156883697671a3c2ce459b9b86166a5d5c6b113f224421eec10107b92e9e233899e812f06e434884d319ea1eba047c08f012d2e8e23d83d108f12e7e07c842885af08140a582f705ad1e7e2db879f0291193e229864e8f230c0c6b0406f8d1201ba386c68908b61e4411a47078e0e1322330c3090be20a5c12386610e061c345cdc4c9172f05f41604b918ba611842508e56970317545c08e6297130bfc10e4b819dc6181a02ac2a908be17bc08e805495d30aa45744a298f3a3bba508c11d142239ca2d0c4a70b41195e2378e3c819303fc08d829d048e04ec0648a290cae1c1e38386fa8bd717ac0a44b7983161362327c64f10d5057e177815e956b062c1954a4d949a2ad42c04b75876a23925b6c5d50cfe06d41518e9b1dc639ca467c1b1034e233a5b5c1b909a52d9e0778ab096cb03e41f0435b8b8210442f3403d807a0d6a5b1c02500b51ac64fc86b108ca271a592c217065601dc0c48b2496bf03c42114b5985ca251a14dc83705361f825aac0ff12a92cfe345831a967b170c12746ed857a1bb2597c25d18c52c96336820d05aa2c6a54eca9d04b62c92596c1b9035a06cc47a49c388ca117c4e14b299232246c22b8922964b33a42cb8cea9637) (ReplayFast.packedGroup 6 0x17a627c802109d2004421d81150e4217a44494721866e0044076843b03c2006419d87210c8635641ca47218022008408a84f90e0e20443f682f901fe094446c432f89f2008419b833b065e099412a8ced1a363454128834305760b1438f889719510cbe27c8021066e0cec64b8cf704a20d0c15d82c50e3e1cac67e8da3194d03b627c84e9066e1dfc68383430e42359419785e30676342431280ed0aea3432197c3370042004419e8d0f04da0cbc639477f8efe0cdc19d882b013a0e542ba88b3101920ae6e281e08eff078400c801106762304415825904d2338c3bf8c7e9183078400c8011067a09641348ce50efe3202415c91313f2078400c801104b209a46738c850eff1dfc7468dc483c325ac43081e110560bc417e82ff109220344438a3511821f1a51ac3b70dae21f2415c96b00ba20ac43081e1146a1f1c70f823b110128d646081e092d7078411f82410f8e0ee444048c1847e08e445ac05d105522ce1778886912f1cac6d148938e0e21ca413cd7d0e3d078660b84e903c207cc64a8dd3199d1b760ee86dc87bb0f744564707866e0cf463c8d1519160fdc68e46c3815e1c1a1eec33b067a381204dc09d04290176361805d01360f72404c0110042043419b833d085520164048827000e20121eec3b707b91b0e02e83db10c1026e02e80b70032004402f809a8cc31b0c330488b8baa33521acc1af00ae0d62360c687015615e4121852d0d81213613f81d88f57119c4494783823a117470b477d8fe6187c3f2471d86760cf4424861f10f11bc619c833d023604742f5c8411dde2292286c2ff1b3901763e3886100ba13144d982fd14c10ca627c84e9066e0cf42f18422860306f41808328870f06bc3d5405d90c201744d98387077510ee010833700220cf4514438789d213c434c856d0a1901761c3801d1a0613e401084f71b3a0ed410682ff08760554311805c8b3b20147778814870f2034378856d035228dc3788559136613e4010801d09ee340c2f5820f0876188c0aa805d116a090c38e838680bb006427484f1002212fc19681c30d360174299878503b223ec52f443b86760cf4727848b032a19b46a3438783520ce419e888f117a214c25e80ab0af21a04184813b0b3a1e0c3be870f030e3a641c381190bda10ec4b545eb9b3a28d42f5471d9166213444b888b05ce1c722f5c1a9042a07ec2f58243116b230442a86d7116928d619d833d1c9e122c0c48663065517ae51a85eb1166230436b8854916715e445945eb909a225c17385ea946b22f451a82ef198522ce52d84a5093222ca548c68714cb14b43c34a619b3a0eea52fc27f04550f7627c802109d20cdc008833d021a178c215847b10e6203443e83dd0fd128de2ba86f0946b28d424f84a5115928d640f84971031041608285d914c928a60868424942f0cec19e8ef89367163419c833b01860e9a4d4c0a3072925ae22888a492270534727489d985a3854111477188ce22723acc339067a046c08e86f88c9b030c32646f990763bbc44c45c59b6e311a2a4c4390f3a03d40884483942e24321f0c2e117210ece7268483046500960128051075a0182012c025008e39342418233016e0182012c02500c10ec611d88d2810f17141f04025875a244c1d884c7008e017c01487410766031c17d836509da00942a4875907061be403580870d6a1c9c1a083e508f61dc2012c21d05e200921d8c91305f60ec44d48047183e0ecc49680af04760eb46f6848313c20c3c34c8e1f05e225aa4d4c2fb122625cc1d8c30f183e011c496869b1b3a0cb41d882f11bda120c4b5c2b7087a1c0a489c3b305f60ae405747ef835a126451a43b38a6e0ecc3f748fd8aa60b2c10548f3808e39ba2a4c1dd03da3102242c4850855151e2a385490cf51d263a4832a91df090c12088c691bb140c75f48d99916097462f45658ae6159427d48cd848223622f5c683094a17aa465c4e51db921a6466823f1225217e17e8daa903b2074121824111b92076479823f13651ffe477823f13511e6e2fd82b68ee3182c3ac83fb03ba07b4650475983da077464d46f983da077464e44f589ea1be23a4c18d046502be0f68c9881230244057472f843a01dc10b47138ad6085a21fc79d1ab904d622f811d026a10fa388c0b7046513460d6849909a11c0e2fd8a368dff32cc12d8c568df308243c546f3873e0142377c1d91a8601246a346e5873e0d92361c25d04d609b462d46618cc2096c1348cde8cc331d412c8c648c6328a46ae4025801600947054609987e178a0d0c0a302e106762038340831f0c44189860917aa063c75e8b32831f06740d0818f032e09547508b508c130c44189826d04ba2aec72d8b328b770bfc195459b95ae34da2c9c4c31c5d143629a8dde89c313bc2738534898b06f470d43d5829e0f5424640eb81d6044a16fc2b905150b0e16f8dff02760b0a193c699064d0d4e17f8c008583014428242bf8b363652003c2e5000d077e0ef81e1181d0a5e5e78c9284e33174670825b18f9080627984eb0a61060627684e50a5d05fe28282fb0db105de345811d152a18220a0c0cd010d04fe0d881b51195022e045814114bd022e0458b1703ba1dc4571408b9522050452f8181170a05dc09f8201018e09c40bf853309fe2f841a0872704da097435a8ac31672022c01380ef1afd05fe0bf813e84e3))) (q (ReplayFast.packedGroup 6 0x5e643783a90231046e442803f06720cf408d4131848a1a3a08cc03f08f6046208dc5ef0be21be2080c5790afa20ca065c339067a17bc2f88100807f221401f887d01961fa44b0875f0f1e0ce419e8eef0d1202b419b883902360a740b880fb0be204c20bbc0ad0c0a17c441c415b82b62daa0b8c1b31261032e01f80ad04e613dc27880cb09d213e41fc803f10fa02b419b833d00a625843af86cd08f2109407d82a9026500fe065803f0d2a21dc19c833d08de358426c416f88f2108a09cc05b03c1043e34b87f081971fa405680ed007e043c43085ef023a04e416e82db01962124349861b1c6104e60d8868b055202b419b833d06360d1438a80fb0f1e04c613786048197043c43081b10d160c1c08e82a90bde12ec217803f015a0cdc19e84790d2a135c06585cf085603ec1a2843702ee0b6c16e86c90d9a191c38a860d0c360c7c374859510a9032e430868b055206c4183811d0bde12ec0568e730eb6283c3c6879701f61c6c18f831b05b60b7457c816f0272052c35680cb1b9e1f02087c03f1b360044010810d007e1a5c1ed810f026203fc3de817101120c5c02e80ff100202a4186811d055212ec0568337067a10ac50b85cf103208d43ca8763030e11fc630413187b6043c0088021021a047415484bb015a0cdc19e81310da21e542868179046a09be2e7842a82f30f6c08780ad02f220c43ea8329142a04e409e83dc82f31a5c0b8c81f038616ea087c1a7035e1ef201fc03f110d0266624825d189500fe137830d015a03b427c84e909ee13c4159803f0ff6118c33f89dd0f1a02643fb846f07f212ec08786e91d320c2a087c57b0afa1fe41d787ea813302b423189dd0f2a1d8c33f8a730fba244c3f98497099900fe159826f09f213a42f183e5015a0cdc19c833d060200fc43080990cfe17540b881b31012244c21580fb021e1d6c24b84cf1a32345c3af86cd0f1e04cc3038827068105c627c84e90bc6008419b8011067a2c2c1378301007e218404c867f05660c34056891305d615ec0b8817b035e05e423088ad0c5a27720bcc69b02f21f1a175c1bd05fa38a44404171807e218413783010132175433f82b3015a03b427c84e90bc602b419b833d085603ec3ad817108c21bc451f417188de21da04cc823037a0bf47148459117e026472a88b88133244c45780ad0366125c26782eb05ca21640a5876502e202643eb42eb815a244c4578497099e1d743b7860f066e0cec37a8634807f0c0415984f909d2178c05682eb1cc61c54366803f0992208a180c4f909d2178c2ce42b3815a0cec19e828f0fce17ac3fd832d10be22e4411868303660bbc25280ff099e1d746b982b3060217a22f5c28f015a1754154832d0fee217c3ee82ef17de1844185c60f061509be1378d2900ba1f7c154883484df13e427485e3015a09bc3fd88350bd60172264c913099222bc45c8497121d09be05684f909d2178c33f85d5116a0bac13785ef16da39cc56c87b90f2e1c6c2c283b70fed09be05680ed09f213a427b84f1007e0fe423786b30fed00fe175867f015a0cdc19d8ad90b3a06c4137803f0deb15644d446b385d602b443a45eb9cc61c5438c86cd0ec6167441184c9122622e445784971a251676010833700220cf40ab8b0a899302b419b833d15ca10ac23780fb114e119608e843688c713e427484f709e20ce419e85ef0be20fe477787e088c30ce419e85ef0be217aa22cc6810cfe22fa21dc2ad14150ca605580a911210c2e19d833d0ef90c061738dd884e711e40f0426f86720cf42f785f10b39091e2be876a823302b4076410f815a0ce419e875b15b604064508eef107902b6010833700220cf4229810f02021dfc21280fb021a0cf42298337021e04043bf8425015a0ca2080c461021d02b6229810106720cf477784f900420cdc0088113049e108c05685cf02320a3c18082908233043c2298339067a0404225818b14fe199426c86710676066c1d384630cd6122c08c85ed1dde0c2c3fd8843115e21640d98143048e09cc38086fb0d661bd441a826f05ba0172185c10f08a60ce419e81010896062c53f866509b219c419d819b074e118c25e866b091604642f68eef08ce1a243f087f30fca0c2c309824709921bec37e86f50ed209bc2be82dd1055043e2298339067a0404225818b14fe199426c81191dde008419b80110fee22e44208465053a1dc421184250b9e03ec699810f117a04340568853048e132437d86f504de0b746cd8860821f0cf419b845302020ce4225818b14fe199426c87f7117211943b8842309f213a4480410188a613e427484f709e21c8421d83f9114a04046c28329114e119444c410188a6008419b8011067a28a4390843b102a13dc27884e909f20fe4010833700220cf444c810f0202320c63d83e718ed10ee22987ab087611623d5c4530f56361419484588f571fdc22f88b888c7223c3d587ea88c3118c23048978a5a3512342c68501a120c6183830d00ba20c2449c21d04320bc41054891911e26cc418482b80ba1f7a22cc7e908b221ca3b8c7711135203605587cc88c311843fd477f8ee21fb2390c87708ba1fa230fc57b112117a642c861f115d0f2e0cc867a865f12ec25c83ca81db03b42f4830309f213a42f18337067a108c16d81e100a6008400881130e0e227c3f6832f05fa1d64147894110c1) (q (ReplayFast.packedGroup 6 0x4640ae84c1094212540b8816106060bf44d74171898613041818a1c82c30574181811908aa1254250815d05b6130443a82a11279046608c84c1138904660ae82db097e06440cc816102e205dc05182fd02da26ac08c82a1126904664d584c3140e03ec2c287150d9a046449a4177860605720b8c3031425058624b86d282bb06440cc81a082b712fc26184c11442289c1df8a12827b17bc343889682732f1c12e8b30825f2f5c12e8b34823704740b840fd83660aa438640e7885a039c21140cf8986130423e83c681930aa45c040b184da2cba056c2fb0a0902a61368c58807732fc12e8cac807300e41d5803a8137306c6064055879a112a01cc0550071025e62b825d189901562c8803b84020aca01cc43710fe08d401c803b10f600740db80970136015409c82f110b6129400e82db10ae1f8c154811a80ab007416d8847015a05dc432886d027a1a0c02a409b803a0b6c0f0823d0d2237dc3d7831d094a1264251871901061c3c04d884b10b621444278e2d0d2615ac30c8d8106d60e5420a848a813702b40bb88b0812f007416d81e1100e0a7405682f1104a202c04d823d1bed0156747826d0fdd00ee01c8235086e1eec3e987bf015a1f4424c813d003a0b6c17881770f861f643488a251d1e099c3f74039846a21fc21b801d05b60784186805500721eec3e487d3035a04ec22c84bd01621f0c04b87af1bee1c64252849909461c3c0c387d90fa21f2c7168a0d086a18641b58e030f9d00e602a823510fe007416d81e1061a02a406484b7036e00e409c856d160a020c06786b70d721af46c6873f1ae61d84097813b0b6e0584356815d112a1edc07e8e2d141a088c01d81fd087504be18b812e807308d401c88f9003900e606481b7096e07840548055057608d443f801d05b60c342b5815b04a6202c3d98863160a020c06786d5113a1adc35c81fd1b1a1cfc6b98b531c5a05740b0803901fa10ea0adc1e1003a0b6c348815b0639032621b887a80ab08d443f843703c20c340e581c70f8a08f409780c9111a1ed4433857d027222dc3fa88bb000e015441f8703114504be0f0830d0396071c40787b1101615f409c882510421f6c003805510061c0c40940c983c21f14054887f061a072c0e3813b08c204e436b88c30ffa1a24064812f039111863e281e1047a217222cc1390dae1f6211ac87f0ada08d221dc6a50e6e3b1221bc3b510fd0fe62818adc87c3013c24043dd860e05b21e5c1cd1b76146c56b40c18182008a082c61102090d5e3718356831711bc26c818b0d5d0f0628e8cfe802300442b24387802213d21bec01106f90d16008861c82a300440a8433d802233c219dc0111a59051e0088146811f004404743398022293219bc01107810ca60088e92863f00443a6431b80223a22185c0111b4d0c1e0088e3a860300442c042eb80221e2a170c0110c290b76008891485b300444be40238022008a169c01109f50af611482188567071c6028784853b00740bb8303100d0a6e0cb83ca84e729042cd41df83ba077a0dcc3cf04e504fe0dc813e852f19fc51940c985c60322139c4ef158d051614c814484df0aa44f64253908e04ec405409b84a6129404d4253902e125c40d409b893e22aa00ec09b00390726454870310890076675801d0391041609d8104848f06f46f241c989d613cc2988246803b072400e4247838e1e1211ac0a31609034605580d0845f0aac35f41e19052005e3c4822f038e07243d3801709d6071c007851500b61e120dac0ff0363015c09941778396072417c82d282b7020c582413985fe0724389409b8392026a056c1530159046e233858882331174232410193ca254c24f89d881db127425384a3144d032e0d681ab0352236a056c1cb0392188416c405d8ffe090c466403f91de21a2010c69102b500762b682168033077c14b40118232004400c85ff109100464438011003a126c00c871c8023007444285d3003a13e4274803f0bc2008419b8011067a044c646401d807e21ca00cc03f10e604e400e80ed076e0ce419e80191dde0ed427c84f70576244c31184bf110a078433f86110612174c056805d10c20c3c34d83a902022b3c33d85ed01960a3c19640cb82ee1e3437484b910f102b6308831705c20a6c05681b503621ee2056c5d30cfe02b418d8b3f0e2a126c3c780cb154103b6442803f0236204427c84e90272178415d80ad0042004419c833d022a1c1c4028eef08ed007611a81e1110a00fc00e80ed000e20ea00ec88503c219fc30884f909d200fc09c85e1057602b4010801d09ee174c250824701da0174129820b19de32ac15e8d228203040430f882c848f18440dc83e0846b078444280ed000e2102076c339067a3bbc01f80ad08e203b200cc3b70031078609c888682f33bbc238411b8272221c01f811b094e21ca08dc03f02f21fb40bc811b05ce221433f861102760c2401f81a70eb2078441782351112091c1d680a90f99091e05687990752226a11ac4bd048d078601f8759034e221405689b300ba2224156890f087612f444d8719030e0edc406417985ce22142e9867f0c2218cc3d186db0f421e3c09d80ad1cbe0acc23186048273285c08c83b702f2006601f80ad0032004423b813882f3046418488790c2605e41da81430972221419c833d1dde1fa444087c710721a1c2bc80ab070d) (ReplayFast.packedGroup 6 0x12644ef453f986a07cc688428d86260b7401180e701ea0a32299c4a51299038e071865887b30f64088451d8622039a28ace690c9d0fae15c83ea85830b04381451190d612540288702853b0c4c093829d1ab913ee4888ba7136113e621d828889ef066c6a5823288c3118447244f58f3611e2279c5fb10d513c60d18d6289d7374c74144e98d1219fc51544db89fe18e411044cd89fe07942f144c98a32113a261c6930b5913060f28e6088c71234311415f81fe057a21fc98f08c625fa0e9c43f1aad036614f81d281a7036406980e6897f10ec076449f8cd60b24144449d8092076221ac43518dd126e113828c892b114c58c448181da058421d81d888ff09fc076426f93ca09bc4f5447d8b2617dc169426f924a09bc4c14465987210b2231c00713c5118646888eb11922ba4474427592f6268c13a890c88b306cc46344579bf6199c3f8445588aa10242058cfa88ab33e42068d04887b101c635425f84be0d9221dc5f90bea0b4a21bc55101d910d612d8cda88671a1c34489e084e709cc61c44318c76190407641458b2e26844c089e7028a24821fec07b01890fae36c847887c3148c42643b3808e01441d943dd8c7a07921e5c3e51d690f260238b62878f0b8432243c1868a122a1dfc15501cd0e6613686fe87271d3c234438984ca315a11bc8d3046e235a1b5c19f049d0d462a8837e863b0c1c030430d98a6096c6574307877214da179c8d904da096c67642ed84b6098c66b42b3894a125c4a842b1858a1e7214fc04d0092039a07cc0f90b9a3bc214ec2cd01cd06960d2816301cd0a5616c810b07ad01f603e80e6845308a458d414781ce051c083426788322372130c5e104c216f42df85a50b5603b2130cc690bc1000e00183e084bf000c1e0425380060f7211ec0031aa508d60018546810f000c04340eb800603aa115c0030b15088e001843c8443000c67a41fd8006172203ac00300e907960018d36834b000c28841a38006136a0d0c0030dc1067e00185c68333000c6fc419180060c1a0bbc0030f5905c6001822a82c3000c6dd415d80061b9a083c0031a9103b6001867a81cf000c0d240e3851e07bc29d8bba819f000c0b18d48813f000c1f0836481171d5425440038006022a042c2ed1449019617e82b8806f00247234003833e12fc2618673010a039c11080370006027c56b841f039a0a2c03282950552261c4c4845d02ed027e25f84c308f20792032c4bf098611e407381a0806f08840b0803704c600dc110835100ca0994130825515322d045b38b70806f08840738b5b013e29ec01b8351019e097459140cf81ce2d6c1358b67168500de04280e7006e03ec0b8842b1e322c8a04fc221010a0f940738037168e0d0439386c701c6019201bc22101ce00dc1a8809f04da2d6a04fc221006e098c1a8403781da24b411080e7010a107448580fb00ca00dc1cc80cf04ca098404f8a9902d62dc2067c0e70346067c0c88199169229ec5a78b510712033c5a640ed81ce03b4524826514d5027e337866915320e4c04f40e381ce02141f284c309820564083817101c60574591417181ce095c12f8b5a81db12fc2618479044203b41a8817103cb039c0d1819f097e130c0c8819910d62d441328bd682e308840738085033e12fc261867315ae107c0e6828b10d605da076c0fb03ca03b478c8191033e039c0d184bf0986066423c886b166a095c5a840ed81ce08840b880ed169d079607d8221006e0ef40b881e715ad072648e891f092e24920bbc0e70346067c0c8819902ee2d420d0c1a3033e12fc2618191033221ac5a841779a66095459a4139854a0a7c48640e781ce07940e68433044200da097c0270219039e25f84c30006039c43580fb03ca07f473283eb025d027e322809e81cf04e40f282770006146c72d81fd1cca039c29982230cd2027c17982b08273000c0e4890b03ca07f428d8e6501ce14cc11184bf09861304097813902ee10c40d089ce839307940fe8e6500060db404284231e3208d40f581c8846b29ac12e8a4681cf039c042422183ca07f473280851ba6039e270850101cd000e73281e5010a000c01b822103ca02141a38dd2844719bc3348ad2800739940f281cd010a12fc2618003084e21ac78c812e844313742164201920e0dfa0fec1cd0cf219bc33483cb1be62b5a0f2c4bf098621ac7328adf03ba2c4a04fc4bf0982040404f8499092e25620e4cb2104ba2bfa0d0c49713a1061e29f86a082ef12fc26181771442288c49b4177897e279422e892482e3021425f84c308f2109a072c09d02e9021604280e502c32b5c0f1803681cb36fc04284ff0a72039425f84c300c62bb41e48abe81db079456b40858cd219bc07680850c8903b607280ed02c223fa076c4bf098203b40b88495093625ba0b8c4c1097e03b44b684a112d102160b881a102ee3bfc0c3840b0109061e5668409030d06861f883ef030f0e345c64177978e101c1c68b7c82e303940b0857511fd058607284bf098205846bd895c82c312fc26084a5093e28220aecefd169d056e2e28318823318942f2408582322b341f8840715720214556411987fa2afa072c0e50322066411040e582ba0c0c77f811902e2126c0b084bf0986056c07284c3097e288422b8a2c82e3058408c815d0606130425f8a270bb212fc26184c11a4e179423a8bd682c3))))) (q (q (q (ReplayFast.packedGroup 6 0xa4782838d008a009418e832d0fe2043c19286070cca199c20781230e222bcc44988cb05e503861db80af1cde010c0148f05008a009418e82b70c0e151c30540c7815e00a4782831d05721b0a057c061076e02bc23d80af00c201142d08537018e0adc07e85e5021e04e40708a7681fb031c15b85a10a6e02bc030804501fa0c9460f86b105e2092c17940fd81c203f2063c5a10a6e02bc0308045004a141457681450bca054c08780c682a70f6c15c4145815e0114012850515da168429b831f0b4202bc29b8045004a141457682f304ee182a07ec2b9018f04e453b40af80c20edc0a280c70b4214dc0308045004a11e40ae830f064a03f40a98e9d015d054e0308325021e0bc442f805302a6115a07ecd5d024e3bbc2e680fc82bb051423c80c700c201140128173075a05fc2ba8c0704320e5430f86f70a262fa430c842b0e2218fc0ae417f808a16845fa85a10d3a01140128061018e051423c81730a6e02bc6de860f09c613bc2898e5282e7036c06a83131aba049c77781730b9a1614500821482e70a74318414580c20edc2d08537018e01140a2886b063d051602280250a0a031c0308053028a0c943f8810f10be0bc43328449079e119410c815383f609bc21f85950f3e25e44c98e711211051602285a10a6e031c012850500c204e40a98c0704320b6c1d68bf514ee08143038121039a05fc0a2843482a715d42b98ae6818f031c0308943018e307c73482b9061e0adc03080d5008a00942378405024e29442c28153077e055410a82cd0cc1054e17e8172818f011401285a10a6e01840a98c1f076e031a07eca010b09031e2e782b70a0a12540638399153a274c49089e101fa279a0a9c2b7008a009428282b9061e0184214815309460bca0a9c2790f3a3bf40a9858482ff31b412d8cd8818f140c2ba8608808b39a40638045004e3c142d085370d85031e0228027183e044c097805f180a018406d80c708260ae412981651b3a0cac3328c86818f011460f812f00c2035406d802700be010c0cc8c0505720c3c0bb816506ea0cac3328515056e33044b185b504d6334a022c04500c224ec0228061018e307c0bf85e50c4a06e41db86b1188a314c668830d04d2157c21c8cc1058a328a0dcc5030bce0edc2e186b1061905fe0228061076e1ac42f6404580c20b7460f804511e60e3473784151d52010c22583b710d60e641864045983e0b7403080d502fe0adc59e81b9082201142a883b7075a0e5409c84790fe2043c332866311960dfc247819311260ecc2284045983e2cf415b85a10a6e154409c8325041e011436141b9983e0b740bf8b3d0b4214dc176417f983e0b74030817f0822098c1db83ad072a11e409385fb080a24fc0dc836484c70b740bf8411062601841db83ad08f217ec202893f074601440dc83eb086239820bfc2dd0b4214dc0308445076e0eb40bf849504c505fe03080d5076605fc3bb8613057111162818ae70c86366415c81390be103d607a80f30a3a093216ec2dd056e0e2216ec445180a23cc03082dd07120ae42f6837509291116222860087130e242fb460188561bac04b4445885a018418980db01aa0edc2158479088a0f3c07380970f3a2804166821485db0adc176855108ba1804152829385262412131cc5304c6096c3108cba84a70c3c0de8252877f0c3c19082f1077d12ce25983048c43182c13b8cae8c2b0c3c09781bd0c2a36aa30fc5750432087417c8ed08aa3313c12d8cac89db1a5c2a8436586ca01442768e8306fe2814128454d85e23b4221bc54d086d187617e82468c2b0594129461389da224a1c4c2630711183e6de804502ba08146d04171845623ec0b8443188623662303c495056e02ba302c0ef173d171e2e382508733171c21c42ed85da314a04bc399012d0e9e0c683a681c303841208baa897f0c4c25f448989120e5216ec02905ba18120bfc047076605fc1b144a3876e21aa250c4a30942256219ece69183e0cf45fa431f83d229da0e7c1cf063d18161db8546846336840b040459d3e011474e80b70461048e78281228b9700346e045a18772018222ecc5504b632c208dc45d023504161728104870f13941c342eb802e0baa2c0c7310b010b262e582c889d31a1c2744161839a05822ccc1a70b410c56343859883fb0c540fe45ff848a2eca2fbcc4f04da32fa2fac23f004117c665a8269189d17b6629826d19a508de11b8239047e25c20afc1a702bd0a364b1828c8bd704ec72f45e98b4a16ac14d44f985122aa416e428583d630f20e3c4f9038e0a12275c4eb0a69174e10c85c7041517260f48c168b8f0864162821c8b8b30ec66681f91a4106e623c81b908f516f623c8ba31ddd16ee17c879d084916de15089228b3b114c41b459b81ea039a2c0c5811481145602f80470a2916562ca89568243092c090824c887f10fc4f2444d85b211322cac94712b2001c4a2459393d6255c36b89928b17131c576458991fa08622c2c0db01aa039a23ec47d01d90e6607d839883bf1a4c32441d58b06075200cc01903be07ac0f48c028b03077458042c9859209322bec29f03ad15962b28cba812b30ec0f58ccc811b023404a80228af71b745db457988f211ec2098eee8acb07ac61445518c3203b22a3c4790bf6103a0b0ca4102c10ace25882fb1d060d82056c0ad0e05040608082b312b2) (ReplayFast.packedGroup 6 0x37602b8025182d02e6139830f004e00ac3bc81c1125202e406e86a700160ee410e821911260a9c15b8323030208043c242738772019a0c7ceed069d03e628c86e481df03bc13a836d0c1503be18e857b09ba334c0c7826b04e633043ab827701f203bc5798009053e108c0b4811486230fbc1a0418b879a062c26c866b146108f6076827b04790c3665881f318190bce1d5851085df0a7c1f0420184fe0802175ce4d0b1a11fa060c2fb01810b7620e839485ab0bf410e42bf90d60bca129c19f04a603b2159cd8106a21912153c0b30b110a160588cf304b63242100c54f01d903de033821880ff03dc03f8487040109d659481ed0509080e101845b04e9080e19a820284eb253c24c89ce827f04fc13a429b827e0a6c0d788da853b1dcc13d8e12853704fc13a89108527006c1e8844c84eb06dc22c410182020daa139ccd304ba32ba115c5f9045509be1f688f484c312dc25d84bd13ed092e2b68066822700ac08941f99866342c0fc8cc0832f089c1fe40cf832e033a0a7c14f07b1092618784ec802f005c1c34247852209d211dc33106ad08c631f84da834b00ac0d2422d89fe0982067c189019d089622f8a108427084c26941b1855e06c2084c10b0212008a109c1b3053905d60718dcd003105ce3328b7882df0ad409ecd5710d504ce12e8cb080cf0094033411b88262d92080c311049503ee0a882dc81b311e4289832a81831c0c15940bf9b5208b402884e3017d02d60b382a680cf14dc03340a58c6e18f4110406f96be10b2033c06f076e0ae40378d9d05fe0bc410982db0d3639541878559051e0adc052878504ee0dd4229846f00ce353426083a90aee05bc6e880b50182036402b80ff17e607b45fe40d992422424491891b04860c24308813c816b232446880ff0169019e08080fb016a030406c811b00ae06d45f586c90d9e1b2c38286bd1106279c4c9867706b20ea41248067137d046e490892302e6090c44540d9924a27a44f58a9113ad03064ac88f712aa255c186894e816b232447388eb11d2234447081a70d022a32052c5e500c602263c28277020101be15c806f05fe0bf4190832305e2084c1878559051e04cc353817512521de405280b507061e140e682fb05a203645e1823107c2075c1398a51091a113c2ce82f30b8a0ef407d808913c2278c4b9843304760892044c0c10b26046c492808913ad04ce15c806f05fa0bc417f8559051e118417581330b26119c15f88f6828f09bc2ca843f05262ba42c941018d8a025a037c575057201bc07281951d1a364c33183830922040415b853f05de0b5413b878480df0e4415c8365061e06f42658665028e0bac1478559062a06dc265867d0aea134c3b0829b0d7a01bc4f389eb1b920d640c18a5680df134c3ae876f0ebe1e3c18985d500de0a5c32a82e50c5e125c1238daf13190c4e18989e8862b239c46488e90a5a25842338314828f007422986b110d6318c6978d310216051c2ce85f306be0042175c2eb11c90d962ba801d0ab20a3c23082eb056e04cc22986b110d6125409385f3002214943c24133836e0304269875f0ec20a6c36686bd00ae39e4099818306b22d5215fc92102e6249412184a5057d0bae4f0891f13c6015c296824318310a6e4908173062a248a120c29b11ce090446b42d184ee3b5a14dc243047e2682116cda900a20bac5cb822c84f309e413d82d10536039a0b7c9eb11d624944e0816f13d10bbe1778b5912b10bbe17782e31329046e25288f70236253a19ecd330dd61092060c4e90d061a3451740bd817a030219dc01d0ae20b8432342d181ce0b44091432b94e21232118c23103ad0c960a6848c862714b418a430d8cfe299212cc30d04d60964676430d9a1e097466e40f581ea093a176c2c70ab90b761a28492859f033468f409f883e3ad202fc05f1be501f600180e7013e02f4011407b80f601f2062c0ef044500a600a80c50051094e167825285470a8c2db42cd88aa319c21e8c70858f359c1a142c5831a0cec0b642a78212058c0018022853b06dc0d688c4852723dc13786d712110a362ee85df05a50a2e0f28e10850f14046e9426987560662131c5011d49055600a815484a7154c311421582c215f20ccc051033107d62108394821f34ac08782651989052e2b285c90aca07d40a541b983460b4a0ccc6d906c212c4290828a82a72ee40f881528323146c37741558026055414f417f88760a1a0b9c9210a5a248a0b7c057035e1b020aec7230bfa0e4a0a9c1ef1879052e0f78c16828b0d9c6ab89030892112c291895e825f0a941538922824700a4128410f9a5632d207ec48309f5038615282a70525026604c825b04da329206dce8b096503564d2899f092e2672063c279058e039a012c06101ae0092057c01d02d637d202fc639034501162718de0808709442c78222805303cc2cd40258052010c1878025071a39bc0308c051cd2307c01b80db0322059410e402580860c3c0148027008a00940308c051cd2307c78280d501b618540c8812f022605940a58d9d0656199415b828d0b6a152c3ce8a1b02dd010e2d0853700c20edc01480270086307c08940438052009c02285a100be010c2098479127e19c419e40438052009c02f804302720ae402280250b4229dc19e86710b3900a603080e1015e018406d8e6f018e0c3c0bb80431cd2)) (q (ReplayFast.packedGroup 6 0x5040ae8dc317060e046ea8bac807b12f425d803c82bb05740a083e501622e0c08a8d51177a03c40f8854506862eb438f80030e5200d45cc4187897212dc6b8837913b1057605885d900d6050425e83811a7a2eb20a0c3e5016201ac25e8629080e0fc4205807f16f60e0469e8ba480ff01ac058862900fe2aac5838eab03d6292a03fc381097a01fc69e8ab280ff098c25e8d3d176200940f98a5280d701a4058807f171601ac1f28bdd08162b241318b1d17c501ae034807f17160e045da806b0a022f8c0348b1c80d701ac034807f171602c425e84b906e21ce435487550b622f146f78ac9030e2f7203fc069016201fc5e8840102ba05045f18bb503ee2e840ce8d51178907de03480b102ba2f8c20083410e3e1ca401a831d14cd067625e84b90a320e7c1b089b9079a26d203fc0b100d207dc5d0819d178a000c5da8de70281000e220839f06c6098403f84d70005067603480b107ea16c43548723033a2f720fbc06901622f740ce871f0e5200d40128a6682bb10040ae41f18a1e29720aec4bb096e05720c3c4b9096e365a034c38d00d1050649c8da480d3092c0c3806903d22d12034c141049601a40c3838306821c7c3a38da503d22d2a0a0c1410b5214da0a0c391049629e454981f7030d01a61c880b1030e01a453e83e51706102c1f88aab16f603c41c18b7700d6369439e86b50282143c52540698802101c1fa811517922a3c5de8383175a01a457a820f04d62da2034c4bd00d22f4c39e86b51d8605040ab817714b907be1a08d771b5905760ae8340830f02c41258265160505d60f881ef14c5056e25c84b7043624cc5044115880e1034560410386de1cec6b74035897a12ec01a40b1816207ac58f40b194d2361c18e8be6814b1ccc1b7408780ce087202ec2e30bd5016e321801d014900fe01f857500b60e3c1da82310439016e28682b9061d00fe0588695007e186c1c68644807f016c1f2803f1a7200341a6821b00c61a541c68d8106d2021c111810303e611b202dc38d00b6017428682910d2a191432582c9056a02a6054839904b6033a054c25d0151016e02e850d043600fc1db802f006e016c1da82b502e9017602e80b1876a14da02ec6950c8a0ed4286864b0436186c01f83b700720f1c285860d05b60da46e58d810c4a01741a48139016209bc3ce8223084e005423781150a4e0ea41b1411583a20b4411b85f6816302c400d82b909f102c608681cf046e025a02ec1ab00c634e44cd894d1316246446f89c910e2003415080ff048a088c1cc805d058602c42d98186820730dc1cc83d117f501764cd89c502b6262a01fc3470436018c02e85070a1a0ed41a383b7007d01762b786950a0e1914325805d041a186c10d834b068e139c27281030416006c2e38115012d040e02e85010206089c2094103868e086c031856f0a0e0da411986950c8a192c04b838904ee0b2202ec56f071e086201fc23500ba00fc0818398846b20742eb805c837306e411a43ed83720fb20ddc1b9037502960dc80a480f706e403d423d837208f207ac1b901e9031e0dc80c685d706e4175420183720802129c1b904a502d60dc80b4886f06e427840c58372031202fc1b900bd0a2e0dc828a80fb06e403e421583720852091c1b9024505560dc8154886b06e421b4431837211f2118c1b90461034e0dc80d284bf06e412f429f83720a7a116c1b90459000e0dc8002810f06e404340eb837203aa111c1b9044508860dc822080eb06e403a41e5837207920d1c1b90345067e0dc819e820f06e408340ed837203b2073c1b901cd10a60dc8480884b1abc1e68be4829f006c71a85e7029e0dfa021c41b1c3900a60dc8043003600a2211c1b900f6082a20ec4d907750bb629e82ec810b129404243b389ae10b21d8c3b304860ec2209c0250f090ff61fe802517ed0ff60f58c5084df00bc03641ab8356233c137430387720c0a1f6c5ab0b4a13321f5c39507561bda1dfc99b047e237a177c96711a10b866078cb7197232f44138342846b0b4c17082350c9106960dc81a4808306e4020429b8cea0bba149c00d0525065e34a8d80831711bc0c5413f8536131c09f40498092065a0b7c45302dd0a9617e83be816b00ac05a405f8c7e017a0dac2a503690cee19d864a87bb028c30e4237846e0ee45fa43cf87720f3c10e43db8ada327a1ecc02f082e378a0d5c1a7035206ac46343d187e22fe21e7c53700ce0c3a093c12708f10ef61de86890d16267a1dec9e30d22268a1d9c8e7047225d21cccc5703d607b45ff831d191d095612a80ce8213042423d4393883e11ec1c3c06306d7086c2f240938056006c049810c86cf15a432543318b0e0cc20dccea10b01029628181b901490d965f681eb18850d7e618825d183903d60cf80f486b30c3c28d801886af141c20d8dda86a314646b1434f9ba600620bbc0271a69033e659802503d63082020c03700820024067816702ed04863ce8eef02410cd636c82fb0c610cc630b8556854f0ae4153432b92c2119c552430380c20062153c13915da11d40ff421b8606318c1538383054e086c34a8791062b0ea437b421b854e0c0c1c2821a8627147c1a042a7860636142ba80a3054d0c3e01280e2854f192c497839484f31a646ef40f584f203d20dcc69309fe18dc2b085a307ba06e2139c6eb1d1639720c0ce4d15e1) (q (ReplayFast.packedGroup 6 0x1a40c58173013e0cfc1338394826301a40c585c1031236e40c3813102e6027c19f84bd096e18641ca8503033a18f42b1801d08620cdc4dd418b82e6061c0c4809f067e01a477c848b072a16fc7734189830e04c40b980690cba12ec25b8419083e194477c848b091a0c9433586630312064c357826112ca28844cb83ad075607d417388f1143e15642ff824b1359061e0988dfc82f734fc0454131875201a40c3841f026205b408a413180d2061c20f8375083212f425c84bb124e27d44d38d5702620a644c24131897a12e4034841f06ea269c0b9865d02f607d41db83b50ab223b409889fe830f05cc04f833f00d20e5475b83a9097a12e44dc85db00c505ce0b9806300d205cc1b5818682e701a425c84b70832107c0de817303160e7c224844b0cd6064c24789d8831701a420c841f037a35c40b9c4bd097205cc1cf89b902db062c332816c82e711240b9844a837b06f408ac4bd097604520dec4b9097612dc1308379143106e60dc8068837701a42da8d33037312f425c84bb096e106420f8e8b1aae28641d489f4833b10642e083f8830b05640bbc313095505b63318424829b13fc2d58141834614d208cc9d1022b0ea44db409f813e0454555805b028204645c14141813e12f425c8177037e05b40a6814082ef027c1eb84bd0972061432984b713b226ec0a681bb02da247c47281bd045e267a08ac09f00d212f425c84bb096e141c08a838102ee27644dd89d110f638640a6837d066e05b41ae83a682ef04540df816d029a056e25e84b902830ea44dc411580b612f41c683810282056c08a815917ba2eb41678b1482b70e041c684bd15822b245598da50e721aa43aa811502b6065c2538d3c82b701a428384b9097612dc1f2841509522adc31283c30b5e178a0a0c38100d2141c25c84bb096e050451e8ac115663a8c34f8da507ca2adc39c86a90eaa0f0c25485af120105061c0806902823a8c08c8a5c828301a41f28415022a05645de8bad1c1e364208cc159022b12f425b894b0752254a04fc09f00e2045418e8a4a822b01c40f58b06813f01c404f8b8703c60db456a409f80e22e1c6f88a4a80e338e4034405b80d2016c53680711c7229f2038c141013e2a0408c8a87022a01c4229833f00b629b403484bd097212ec1a0871f0e8e1d0c77483c3078a29d426f80050b6a0cf41bb8e8b1aae2a0c1cf89f4828304540cb411980d2016c5368419022a12e425b806302ae0d043918755151e04642564115822a01c204fc071013e04561fd8a8e813f027c074c7290e3e0d0204fc05b14da00f401a8a6f06da28ea045c5b901d20cba038c245151601a402d8a6d083e022c1168a9300e22a5c1a181e70e3e29bc3948747006a0dbc54086f31505022e312809f097212dc1a0872301162a3a04fc09f00d217040a0409f80b629b40348115013e2a4a08ac11502832a1c1f78a8e822b016c5368627150202c66e38dac80e3016c53680690a0601c405886370c8618f4547801d07de2a1c76d85c10c4e110c54081b902c229bc6e3803c816301c4034850300b629b420f8a8f07de3afc543407180d2140c03880b100b629b4034841f1d7d02c6038838300b629b40348edb08822a0420f84b9096e18940ad8a8f02ee12a451d81410ea101c6034850300b629b420f84b9150e0d0438f87431dd214e453a406b9dda364202dc06b14fa016c1f28069097612dc1a0871f0e461d0c3a78d91150e1044545846b00b60f940358a7d068212e454784b70e461d5407f84aa80d7016c1f28069082a2a1c6c887450e6e0e04541836f071a2a5a02dc069151e01ac549822d0c4a016c54b807114fa0e04541855b0b2233a2038c4b9096e10245ed406b951e01ac540807114fa10240f7407180d212f47518a3b071a0e0477a8a9715061cb439b836e80d701ac5478069032e0fcc2048a8714fa17042208d01008501ae5458a8f07fe065a034c06b022a2a3c0358115033a29b40348a9700e202c42058d8f07022a0a0cec11500d606745438069152e02c41f18a8e833b01ac08a8071082e00bc0348a97016212e425b838115062a3c1b786290e721d5412e84af14ea055c2394115871e01c603580b100e20f9408a8a7d1706102c555826b12562d720aec36f16ed045603883e500d602c42038115151e09ac4958b6880e3098c0ce8069070a01c45ee807f175901c605883410e461d5438f874700d212e425b815d09522ed4315807116de083457d426380d601a40588a7d17162e0c6c7838516ed09160128a3a846b0e145d6421b870a2ea20fbc38514a50676058806b00d22a5c547815d862636d20a0c729006901fe49c836e80d702c4035814100fe35441a087230eaa36d45de814100fe02c40ae806a832f12f425b89c7075226d20aec3410e461d546da871f0e5609ac12e8b69166e1e7415882bb1d722bd203fc0b104da05740cb8381175a0674559841700fd06760ae814100d602c40ce8ba50b621d143a98db5175906761c08197816201ac0ce815d16ee05040358069016212f425d8b830c5236d43aa877515a22bac0fb8315032e0de44fd83cd13e507de6fe837903e312f425b8261079a27c20cecb7b07c62e0a0aec141016201ac25e83730e721d546da8b83097a0dcc39c87551b6a1aa42d88bbd097a0dcc39e86b504da3b0c560815707b1050603580b1097a) (ReplayFast.packedGroup 6 0x172c00a8019008305840eb403d80360dfc272814e806b0cdc1bd84be8067087c0f0830a8003000474c402d80021ab2011c63f0c7203b200ec42f05c1004607c8578800b00144f28953094e271a002c4a10a662732001c4ff03ca0b4a000c005003a000c01a80010022001400e851900d213fc001852f0b22040c10d401d8022000403484ff0a3214bc0218011077200e4000851900d213fc00184bd097212dc1c283b507560f044fe400180022e640008011000a2e5403484ff003a0d6c5c9401d800200145ca801100060e3c5b9806909fe0c4438f874302e6022c5578b2b083e14e2008c001006600440118053003a05d45ab401d83e6008a008c023003a004401681f3170d00b60168002803b008c002801d03e62f3200ec069072600745ec8ac5008200f45e0404182e61aa43918310803b01a41c980230086011c00e8ac107de0102023c1ed161d010e03484bd0976104422089b7075211c2011c00500d212e425b8023004a29641c98a5d147a10241a0871f0e461d0c3aa81730952295431284110bc900f6208844108ed008e000800300d200440118ea91d822dca011c011000601a41ab8a4a803b0fdc0354011800a000c1c78b7e800b00f400280430046004453140058086001400e812b03da290a00ec005003a100c098404380063b0401ec0010046293c18e803381d22e72011c005003a100c25d84b7025602c200ec0010006008c0018043003a3b04525401d808607cc5c380118a3237cc0344005800600140088005003a000c0b3803300d100760028003012601a400e80339c72000c01580691d5a01b45bd8b2702f600ca00ec03d000600ac03484bd096e05ac00e80b51d5a03ac0388b7b17060e941f3838713e100f6000800300470e3c5b940058002000c03480050b8200f401584191b72012c027802300ea01642238b6102d6378a011c003005601a420c85c11b72011c01c80f11db2008a02cc00300d210642e08db90056000425e807900ee38dc03a844716562bbc3768b8e809f06fc6f1404b800601a420c80f10096013c0b38d248097000c03484190b8236e4023803901e2150c015800100e602f401181f100960fec5cc404f800601a420c804f03260692027c00300d210642e08db9008e00e401580e701220b62023c0f10056378c057816302ce023418d812501cd00f601e8005097a12e402389b9079a05dc4da404780022abc001839f15660e4456480a5068500f625e84bb096e0462002c00100060014557803d079200140008aaf00d2061c0028a3d156e0fa408a8041025a2a9a020c069097212ec1a0871f0e860f1404580df15462cf413b805a807b00140008aaf00d20ee454f835103da2b12002c00100d2173c32d8653097612dc020803d008e04b402c84ff013e0d0438f87230e8e1d0c3a784690c061e4c027877b077200145448b92800b000432e84bd0972194c25d83c50786001426f81eb06ee2c24586859f073e26f2027c09f007201a402c84ff000600ac00084b9096e0d0438f87230e8e1d0c3aa807d17261464027852f01f236cc07d83af13b101f625e84b909760f141e1800501be137c2d78377000601a425c84b7156237a40ab8625095a08d202cc041000612e425d8bc107d20d0438f8743078a022c06f8b3b0376044a023c04100b2011c1f4815880b3016406b800280b30ee4000806914c60d4452740478002000c0238a63149e146402780f900f9011e0008059008e056c5c9407d8722294c03f8a66809f00e40158015021a013c00a802b02c6059c03e415b8072000c0158d5b0002000c25e84b909760e141a0871f0e8e1d0c1e2800501be0dc40118047171d05660128a54807b045401e8131897612dc0584115897612dc1f480b188d61d3c1c540418162000c01580411ab2000a074c1ed161102c60018069097212ec0f98a5507d20d0438f8743078a022c06f8a45022616d40dc8b3c813f0fa401ec3fb177900d61c88bd08067000c1c8838502ba2e2a000c0010086000c0348391070a2e2c5bb836f0e6a1a8c01e8dad15aa13745c340019b8e12f425c84bb006a0d54000803306861c7c3a38371013e07dc001409f8e82000a021c38f000500b6016804300d1016e0f38a9a80230e3c55540038022016c001809f016205b40cb40b1822a004204fc15b0021016e001805b013e12e425b80e9016206140ac813100d22abc3798189153628f40f38187958a13fc6aa40b1813e04c403480b1030e2b141a0819d0e3d061e02d809f097212dc0c240e98006027c0c38189173207bc5ec80e90379062600884d502b201a41cf8047074637b46ba825f03ca11bc4f786190bc1061e52e806903e62f6427f8dd3162a07745704003813e061c0c5840907ee2f245de8003173206240588bd88313027c0c5840907ee2ef40c48068837b01a401e84dd15c1062e0c38131013e2b0455e83ef156e000c55780b103162b120cec729007a137454d400380060562058c0b1013d062e0348131013e2b041f78ab7031317041e541878262027c0bbc40307f62b020acc13100b6027c25c84b7030e2eb45598159081205da0c3c05b0a8a027a0b9c3f71b21004625c84b713b2004425e83ab1ad9004600884bd096e0eb44dd4011877600e404f833f06f20e542ba824b00d205cc1e98011004a0d620b9cee711ba16fc24541318262)))) (q (q (ReplayFast.packedGroup 6 0x179420c800b01b60e840fa4079807e00ac10e8219005e010c1c980ef00ea01f403c807a80fb179420c802b0cc60c8c0b780db062a07d203dc5e503ca178c07682cb1b3e0ae41ba886b1c7a0ada03cc043005e00fc1c980750bca042c015821d01de0ae4178837510d617ec0a34075805600fc5c482b8807f009c071802b007e003403a84e10b8d01d6021802700e7038c00c851b1be600ea01fc02700ea0c3a01dc03f0075019e0cd849a8087019c15c804280cf010c015800b001201e404380f70a6e0c8c03388fd0082104a033c043005600bc03c808706420c8c033807301720034005807b083a0bac0618e4d04fa01f4073407b808600bc015807901ee082403980870646019c29b800f001a002c00483930a1201ec13e82bd044e10a403fc1d1068a0a9203dc537082501e60218073004e00bc015800d001613140318079043a0864178807b0b4a357c44983b500fe060424a811b0db901fe178807b09ee0c8434c827f044e03b40fe807d89120a9203dc6990b5a09e458d40798496010a03bc86b04e9010e03b807300f209a4015821d00e6009c004804300f6018c23b82f70c61010e00c80430a7501ee03983b5023501e601385370a7501de013853b00eb13f41a7407380120adc01380191a9e14ea038c66b093e031414440038032000c5f68073185e01c41068c2309ba09ac61840738ace0d3a038cc0b184a1644037c2c71ad5000e001856d1c7d000e00c851b0106000c6eb821c8007006428d83b90072020c10780710aaa01bc34c854d065a0eac2c1802315e21bdc0018c3114a209741398c1c80e330bc612859105da309a037c20f0066146c040855500de350c2e981c709fe0d7a037c5550102083c1dc80390b06081418286930756000c159406b90d611e40244069808a37ca02dc66716490166484899515d2264a02ac3070772009415b80e5013a0eb405980b7079e092c19182190f0a23f4100405384b62fca027c5bd00dd013602b81c880972cb40658948809332ec0248c29063a0c7a024c1eb1975010e0118e088067146c02681d90502352c26e80a90066146c1b6804d03b20a046a58043007607ac1af4043809a38246a5851b083e13fc01185308067146c02681d9023e38246a5811300c614dc0198022806b05940b480e6803714046e983b5063a34ec00d847b0836010c0ee81eb04da302200dc38d071e087428085a50b56050410c8d3b009223f4005801b1dca00d404b40498a0216942d581411ba635a433583b50466066c2074047818e048a01fc26504a900f66c1861907d5008e2d580250096160c01187a7032235741da886b0295008e1dc80230186012400c4023822e374c28d802300960eac1da803d025e07fc288895f03b2011c01b403d8772083401580a3064e071408340238096008c01e831d0032146c01f818d093a1aac6ae8139069e07fc21689c2807f012c011803d063a160c3d2803f0d5604e4054403f869e00fc0e980e1015100fe15f81c3076600fa01ec31d09fe0d3a011c04b0b52160c1dc80390a020e3c143803d1abe138429a8219046605fc28b81a3040a06540c683810d560a44054802305161054231404b8b06012c08080151a9e0c0a025c31d003216a42c18dd3050e0a0414184ff01da012c102849f042d012e0e982230c0a270c0a540338b520ed41dc803908f211ec02581171b62374c28d828709fe0e541f5821d096a00cc242404b832a0b12023c45307562bc42d4886b092a132405d8453077200e4358886b0a6a0a54280805507d500b60168332808707ac0ee8bf0807b16a41c7821c806b067c2e3403382ca05a4019829f00f6081c09381da806705940b4829f021100a612181b70d12015c23382af1396399c3a5865f030605f40944017805200d401e85df0066008c13d801705fe00fe4e1813903fd00f6019802304f600d400b8643007a00fc1dc83b7046221ac01281528067190c019803f008600d42e18a01008e177c1ef811105f2094400d8afc808f190c019803f007b170c2f3801705f216d42dd4033806a18fc2e1863900660be43388251002a03cc02082ff05bd00ce1db85c3039602dc0198329054e070417a8122806b005c6ab82f90f39005e00b80290b8628040e58035011e034a01ac5c3006a141c20d85e6806b190c1ca863f002e0edc01485c30396250c23d85fb080a177c01184350f01005e321803f0086170c1ca801709ca177c01a824f04e6006c6a0837e806b005c2ef803f00860e542e18a01006a38041d4839f13aa05e201ac0170bbe00fc021839505f2170c12885490079005e2e18043007e0e5450085e70822044400b83a100360be421c40178b86179c021803f072a072c31c863f005200d40238023097e09ec17c804b0776135c00b404b84a206641da85bc80530be475e4017802e00a201fc5c305f2093401f8023050618fc31c823d009e1b0a01fc04b007d013e02585070c7e18e4110404b8b860be4283863f03960c04011824d0bf2072c18085350b5900fe2e1850703960cdc01f83ba80870be402140478c7e18e40e58161050610d414640438b8618fc31c8043076a10dc12885cb01c60e5c3c24043870a08342e18251002a093431f8639008e0104021823d00962c44209404b8b4a104a023c63f0c72170c0e580bf066208ac32682d31bd60eea021c5c304a2) (q (ReplayFast.packedGroup 6 0x134068400f876a003a009cc9f03bd003e00089eb00522492006c1af1219002e1d58998800f093c0064005875626fa001c097000301140018001000e01840028327065a0bc41878019025e01ac19a8d42800b000c00080070d32092c002800b0b5a327c2bf841303aa09dc02080130416224c178805a8017000402780050006001c17883210016066c6af8422801700040038321006e0184262803d056e138402386c4800b000400384c50496085c1908005007a000c17f82f104321a642c882b7001e00dc1c785a501ea002a007c3210496018434c8c9f1d220e14209802705f600bc2f28405076a036403b4005800e0004125821706421a640ca8005193e003c2094005849600dc0008003000e085c17882190d3216441c785a5000a3624111800b813209c40378284800b0eac51c40038002001c0308699098a00e46818583076a000c125827900ea0bfc19082b7003602fc6d887a70432002c0ca8dd30536003c05083851b3e073c06c83d5000a025200dc075056e083400d80c3044e2bc424a857b09ea11e409080668037160c392811703fa00f46e9828704fe17a401881511b3d000e0008007076a018426283270d560d4c0c68db1041a083c13c8023003604bc2308003019a0d92005c453017e2c62003c2b900020c0c0008237005a001c005402d800204e40308237006614a4011802d08a6012411f89a3121a015c2ea8c308093235c47480c9119100ce312803300ba04e411b805f0092235c47488c9010a119c46882d700a90126019805d027204fc03081cd00ca01440348049047e03f2034c139077a114c269875f0dfa08fc486824700ae294406a8c2a80cb0eac000405f87b6000202ec8e5047e267a02ac8d711ca2b2c46a4033876a0002005c9a5047e23aa003c5830016374c01680328003090400382b7000e00041218054800f000412183b110be23441a988eb065a239468186d711a9000602f89a10762340c4c8805d00da27a4000832d10be01944f0400193ce19fc473806905fa255400381a9130204144e4892100022ba40af89d313c2195c4ed406d86a60bfc034c24b042d017602f89a10762340c4c885370826279c103822900d201b44f486df0a1a255421989e112420e6c15b805d04fe0924644406d80be26841d88d0313220b9402f89a10762340c4c881fb13ce239c03887090e161b343b1806d12aa1b5c4f083751242114c0da4071829238344aa83dd13b501b672a89e112c22482034c32d06a6217c4f089e900cb1b5c4aa405f862e090202ac2410a6e104c1d881d11a06235402a82e505c623ac36f88d080ab0ec468188d511ce23a4343853711920a3c02f80550a1a395447588d10baa18440d380ff0b321d6c46f8a0311c1015647488c9004a2394233805511a2118407f82ff0d2e0ff419d839303f1015636f805511d5017e09d814311a20f74471405592c21d743b7875f0f1e0aa423382e50baa0a5c2cb832a808b01141dc82b900d901161838055061d00a6156802913ca114c010403b87122d9c01d4037806e013c29b403789fe0ae4191803700d100f60048106805b13fc6f985371ba600b4022403380663c4c0324033806614dc28084fd007a0862019c5370d260ee403c803300ca0bfc02f850109fa08342d281911b06372c0388289059a17dc3ce842b077d01e603282ff0271019627e864a80bf13f417c864a805b00b418e805f00ca0062016c367004a3c4c00c400182760c2415780570cfe06a42f7811d08be256c3c38135044a00b4364852b0ba2029c0558705000208ec2a0814880db009429b80e280532794233802911d601b44f28467134a0ab415c8048805327942338029134a0ab42fa402980f200a44f4407993ca119c34482af00ae012403c823912ee27942b6827907562bc43c182b70a0a275a03cc9e508ce0372014c02913c901b602a82a90091013e15b807900da01f40274079856e15b46af872f042e01e403ecd9d057101e613d806500ea082c2d585a5053a094a036c4fd0b4e13ac55a82b8809f013c03284e11bd201b413d866080db08742d2821700ea357c76a85ab053a013c03284e11bd2094c330404f843a0e3c03284e11bd201d400483ab01460adc03680631562030402740758b5616a403a8583042e081415c87491ba61d9c33085a9042e08142d5858305721d246e987671c5601d427b800907562bc403c82590a220ada03cc4791a6a1e6c228407587da01962d28d5f0d2615ac10e821706ce13fc0a68dd30c363b543a482b8806f18e40a04035806a00da02ec1b3099e362c02e40439c96399a01fc79d058100360548265001900be0aa8040801f0a6c007402b87d2063a014c52d0051007e00f8292804f02240714011898e080a007c171042900361cc80cf04ae02a2005c56b09850026013802f0056003c006800b001200fc03a8079043a086403e803f005601e410e8043001214dc15b806500c60ed400882dc808700fc0158079008600bc006807f0a6e0adc27085c7076a0bcc077407f807e00ac03c821d043200bc03a8027001e0034005800900fb14243c282b9056e0f84178832304fa08a40768e25044e01fa03dc2d5057101e6125803e80eb00fc125803f0726010c017802b001603bc03a85e5008a232c20c80790ce201ec1ba889310d61634542407b80f219b4015821d00ea) (ReplayFast.packedGroup 4 0x1314007890d001e0014262899f0002011446b800d00ae004c4d140098002303a002c001008a0014472895313c606a4030891f00ae005c35d86cd12b627442fd8e2103622fcc22986b10012007c0864005800a255c02288d1036e0004177801311ed0016005800100220014491801b0ec21af41d58917185a020c01089250dae29cc2ea805910d61ac47478a05123900862b68b888037248c344804504261344229886b0d6238f448e4005801600440228061035a000400d805701fe2fcc004810d01e2001435d86cd036a114c09e400580021ea4002401b802206b40008057002725843b086bd008500462b6804508c20d4c17f804f0025002e022800f0096235c000890d00ae00443d4800a8023003c486899f0d7a1d844b089a2801f00040228317001e0044147801b03560ed4472891f12a6015c00b86bd0e2e0ba418c401b80220a3c0078001008a0ed4472891f00ae0eac4dd80ab0d0a1b7c4f2401780021ea41d589ba8023003c0228b75001e00042d083b5123e0aac6ee400f80020a8c0108453073a003c2b680450072006c36f80110b060da419c876d002e02b42c5401188a61a4c0d080ed0c3200446ab83ab007d006e00082a30042131c279400f808a1a4400784c7062e000409c839d0042125c229886b0d620eac71e89b911c6))) (q (ReplayFast.packedGroup 3 0x2a007c00d004a04da006c005004a038c00282b704ee104a004c02503d607a4004400b82663352003c00700c60034005841907260512006c0370825002e003800f006e1084000800b001a304c0f98cc8801b0e4c21080ef006e106400881f3001a332a008c393084203bc20c8037182a0036015841304220c32005ccc703e63042003c24b014601ea002c537000a001c15b830e800f002c00684e10a3637cc00282b703b2257c24e8015006a001a005c00b0605003671980250016000400c80110a3637cc0064011871e0064000800501c2240c1da801d00d5003e0228e48801b00ec087400b856e00161da812f000a) (q (ReplayFast.packedGroup 1 0x34012809b03e600140054003800600dc00881eb03da003a008c003006e00340128011061a07cc0294003801a000a008c00d012e00dc22e400b801a) (ReplayFast.packedGroup 0 0x100120004006802500e500060008003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20527 : (runProg 6 (evenMask 217) (s20527,get4 s20527 0) p20527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h18 h20 h22 h26 h36 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u2 := (R u26 (R u20 (R u18 Z878 18) 20) 26)
  have u50 := (R u26 (R u20 (R u18 Z879 18) 20) 26)
  have u84 := (R u20 Z970 20)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s20527 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4132,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5833 u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2150,(R Z6765 u88 88),Z2150,Z2150⟩,Z3091⟩,⟨⟨(R u65 Z239 65),(R (R Z4580 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1381,Z6067,Z1381,Z1381⟩,⟨Z2303,Z7158,Z2303,Z2303⟩,(R u63 Z3266 63)⟩,⟨⟨Z472,(R Z4962 u76 76),Z472,Z472⟩,⟨Z1542,(R Z6354 u88 88),Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z7680,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3578⟩,⟨⟨(R u15 Z734 15),(R (R Z5614 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6552,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u127 Z2837 127),Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,Z5859,Z1130,Z1130⟩,⟨Z2182,Z6817,Z2182,Z2182⟩,(R u127 Z3166 127)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4676,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1406 26),(R Z6116 u88 88),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2360,(R Z7392 u110 110),Z2360,Z2360⟩,Z3318⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1644,(R Z6400 u88 88),Z1644,Z1644⟩,⟨(R u113 Z2634 113),(R Z7843 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨(R u79 Z754 79),(R (R Z5714 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2006 104),Z6595,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R Z2885 u40 40),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4456,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1200 20),(R Z5974 u88 88),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2217,Z6929,Z2217,Z2217⟩,Z3218⟩,⟨⟨(R u79 Z344 79),Z4728,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R Z6155 u110 110),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7517 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3399⟩,⟨⟨(R u15 Z632 15),(R Z5053 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6448,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,(R u49 Z2713 49),Z3686⟩,⟨⟨(R u79 Z792 79),(R (R Z5767 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2096,Z6663,Z2096,Z2096⟩,(R u113 Z2946 113),Z4004⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4516 u36 36) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u26 (R u18 Z1299 18) 26),Z6018,(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2254,Z7104,Z2254,Z2254⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z411 1),(R (R Z4862 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1504,(R Z6279 u110 110),Z1504,Z1504⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),Z7596,(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,Z3462⟩,⟨⟨Z695,Z5177,Z695,Z695⟩,⟨(R Z1812 u100 100),Z6499,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2781,Z3761⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R (R Z5783 u36 36) u100 100),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z2134,(R Z6700 u110 110),Z2134,Z2134⟩,(R Z3012 u124 124),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4144,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1053 86),Z5843,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2154,Z6778,Z2154,Z2154⟩,Z3096⟩,⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),Z4624,(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1390,Z6080,Z1390,Z1390⟩,⟨Z2341,Z7165,Z2341,Z2341⟩,(R u63 Z3270 63)⟩,⟨⟨Z492,(R (R (R Z4992 u36 36) u76 76) u100 100),Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6367 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2593 u82 82),Z7707,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3593⟩,⟨⟨(R u79 Z742 79),(R Z5648 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),Z6560,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z2849 127),Z3847⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4330 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R Z5869 u124 124),Z1168,Z1168⟩,⟨Z2186,Z6824,Z2186,Z2186⟩,Z3194⟩,⟨⟨(R u15 Z308 15),Z4690,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1410 26),Z6128,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2369 u38 38),Z7482,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3324⟩,⟨⟨Z569,(R Z5032 u76 76),Z569,Z569⟩,⟨Z1655,Z6412,Z1655,Z1655⟩,Z2647,Z3642⟩,⟨⟨(R u15 Z760 15),Z5735,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6611,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u104 Z2897 104),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4476 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1241 26),Z5984,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2236,Z7069,Z2236,Z2236⟩,(R Z3227 u110 110)⟩,⟨⟨Z356,(R (R (R Z4741 u36 36) u76 76) u100 100),Z356,Z356⟩,⟨Z1480,Z6163,Z1480,Z1480⟩,⟨Z2466,(R Z7536 u88 88),Z2466,Z2466⟩,Z3432⟩,⟨⟨(R u79 Z646 79),Z5144,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1756 102),Z6460,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2731 113),Z3706⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5771 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,(R Z6675 u110 110),Z2108,Z2108⟩,(R u113 Z2955 113),Z4018⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4539,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 (R u18 Z1305 18) 26),Z6027,(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R Z2263 u36 36),Z7113,(R Z2263 u36 36),(R Z2263 u36 36)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4866 u36 36) u100 100) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1512 26),Z6300,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2528 113),Z7624,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨Z709,Z5183,Z709,Z709⟩,⟨Z1817,(R Z6519 u110 110),Z1817,Z1817⟩,(R u102 Z2793 102),Z3765⟩,⟨⟨(R u20 (R u18 Z981 18) 20),(R (R Z5787 u36 36) u100 100),(R u20 (R u18 Z981 18) 20),(R u20 (R u18 Z981 18) 20)⟩,⟨Z2138,Z6708,Z2138,Z2138⟩,(R Z3016 u90 90),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1112 86),(R Z5848 u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2165,(R Z6796 u88 88),Z2165,Z2165⟩,(R u63 Z3128 63)⟩,⟨⟨(R u86 Z281 86),Z4640,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1395 26),(R Z6088 u110 110),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2345 u110 110),Z7172,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5008 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6380 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7727 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩,⟨⟨(R u79 Z746 79),(R (R Z5669 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6572,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z2859,Z3861⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4356,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1179 u88 88),Z5890,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,Z6828,Z2191,Z2191⟩,Z3199⟩,⟨⟨(R u15 Z320 15),Z4706,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6136,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2373 u38 38),(R Z7498 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3372⟩,⟨⟨Z588,(R Z5038 u76 76),Z588,Z588⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6428,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2695 u84 84) u124 124),Z3649⟩,⟨⟨(R u15 Z764 15),(R Z5748 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2065 104),Z6619,(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u49 Z2920 49),Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4494,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1286 u90 90),Z5996,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,(R Z7084 u88 88),Z2241,Z2241⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z378 u40 40),(R (R Z4758 u36 36) u100 100),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1492,Z6246,Z1492,Z1492⟩,⟨(R Z2478 u40 40),(R Z7559 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3437⟩,⟨⟨(R u79 Z659 79),(R (R Z5152 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,Z6474,Z1783,Z1783⟩,(R u113 Z2743 113),Z3742⟩,⟨⟨Z961,(R (R Z5775 u36 36) u100 100),Z961,Z961⟩,⟨Z2113,Z6683,Z2113,Z2113⟩,Z2966,Z4030⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4563 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1363,Z6040,Z1363,Z1363⟩,⟨(R (R Z2289 u100 100) u124 124),Z7117,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z441 65),Z4890,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1528 86),Z6320,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2532 113),Z7631,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3536⟩,⟨⟨(R Z721 u110 110),(R (R Z5454 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1893 u38 38),Z6532,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u86 Z2797 86),Z3810⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z5819,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z2142,Z6732,Z2142,Z2142⟩,(R u63 Z3025 63),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5853,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2172,(R Z6803 u88 88),Z2172,Z2172⟩,(R u127 Z3153 127)⟩,⟨⟨(R u86 Z287 86),Z4652,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1400,Z6100,Z1400,Z1400⟩,⟨Z2352,Z7340,Z2352,Z2352⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,(R (R (R Z5014 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨Z1627,(R Z6390 u88 88),Z1627,Z1627⟩,⟨(R u113 Z2623 113),(R Z7793 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩,⟨⟨(R u79 Z750 79),(R (R Z5709 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,(R Z6587 u110 110),Z1990,Z1990⟩,(R Z2880 u40 40),Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4432 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1188 20),Z5942,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2204,Z6873,Z2204,Z2204⟩,Z3210⟩,⟨⟨(R u79 Z335 79),(R Z4716 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z6148,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7503 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3393⟩,⟨⟨Z618,(R Z5047 u76 76),Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6436 u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3666⟩,⟨⟨(R u15 Z768 15),(R (R Z5763 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6628,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u49 Z2932 49),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4508 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z6011,(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2246,Z7095,Z2246,Z2246⟩,(R u63 Z3241 63)⟩,⟨⟨(R u104 Z394 104),Z4852,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1499,Z6260,Z1499,Z1499⟩,⟨(R Z2503 u110 110),Z7575,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3454⟩,⟨⟨Z689,(R (R Z5156 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1789 u36 36),Z6484,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2753,Z3756⟩,⟨⟨(R Z967 u84 84),(R (R Z5779 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2128,(R Z6691 u110 110),Z2128,Z2128⟩,(R u26 Z2984 26),Z4046⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4572 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1370,Z6055,Z1370,Z1370⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z7132,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z452 65),(R Z4916 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1535 86),Z6340,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),(R Z7648 u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3572⟩,⟨⟨(R u15 Z727 15),(R (R Z5588 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),Z6540,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u63 Z2814 63),Z3817⟩,⟨⟨(R u20 Z989 20),(R Z5826 u124 124),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2146,Z6742,Z2146,Z2146⟩,(R u127 Z3062 127),(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4138,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5838,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2151,Z6767,Z2151,Z2151⟩,Z3093⟩,⟨⟨Z247,(R (R (R Z4583 u36 36) u100 100) u124 124),Z247,Z247⟩,⟨Z1382,Z6071,Z1382,Z1382⟩,⟨Z2304,(R Z7159 u110 110),Z2304,Z2304⟩,(R u63 Z3267 63)⟩,⟨⟨(R u26 Z475 26),(R Z4980 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u86 Z1546 86),(R Z6355 u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2572 113),Z7681,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3579⟩,⟨⟨(R u15 Z735 15),(R (R Z5616 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6555 u110 110),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u127 Z2841 127),Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1153,(R Z5862 u124 124),Z1153,Z1153⟩,⟨(R Z2183 u110 110),Z6818,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3175⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4678,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1407 26),Z6119,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2361,(R Z7406 u88 88),Z2361,Z2361⟩,Z3320⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1645,Z6404,Z1645,Z1645⟩,(R u113 Z2635 113),Z3637⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2009 104),Z6600,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2886,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4464 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1201 20),(R Z5975 u88 88),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2218,(R Z6947 u88 88),Z2218,Z2218⟩,Z3221⟩,⟨⟨(R u79 Z346 79),(R Z4730 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R Z6156 u110 110),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7518 u88 88) u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3415⟩,⟨⟨(R u15 Z634 15),(R (R Z5054 u76 76) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),Z6452,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,(R u49 Z2717 49),Z3697⟩,⟨⟨(R u79 Z794 79),(R (R Z5768 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2104,Z6664,Z2104,Z2104⟩,(R u113 Z2947 113),Z4006⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4522,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u26 (R u18 Z1302 18) 26),Z6019,(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2255,Z7105,Z2255,Z2255⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4863 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1506 26),(R Z6280 u110 110),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2525 113),Z7607,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3463⟩,⟨⟨Z702,Z5178,Z702,Z702⟩,⟨(R Z1813 u100 100),Z6504,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u102 Z2787 102),Z3762⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z2135,Z6703,Z2135,Z2135⟩,(R (R Z3013 u90 90) u124 124),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4146,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,(R Z5845 u124 124),Z1075,Z1075⟩,⟨Z2155,Z6781,Z2155,Z2155⟩,Z3097⟩,⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),Z4632,(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨Z1392,Z6083,Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z7166,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3271 63)⟩,⟨⟨Z503,(R Z4997 u76 76),Z503,Z503⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6368 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7724,Z2594,Z2594⟩,Z3595⟩,⟨⟨(R u79 Z743 79),(R (R Z5665 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1960 102),Z6563,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 Z2850 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4332 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1174,Z5870,Z1174,Z1174⟩,⟨(R Z2187 u110 110),(R Z6825 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3196⟩,⟨⟨(R u15 Z309 15),Z4694,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1411 20),Z6131,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2370 u38 38),(R Z7485 u110 110),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3326⟩,⟨⟨Z580,(R (R Z5034 u76 76) u124 124),Z580,Z580⟩,⟨(R Z1656 u88 88),Z6415,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u20 Z2656 20),Z3644⟩,⟨⟨(R u15 Z761 15),Z5737,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6612,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u104 Z2902 104),Z3883⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4482,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1282 u90 90),Z5991,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2237,Z7081,Z2237,Z2237⟩,(R Z3228 u110 110)⟩,⟨⟨Z359,(R Z4747 u76 76),Z359,Z359⟩,⟨Z1482,Z6164,Z1482,Z1482⟩,⟨Z2467,(R Z7554 u88 88),Z2467,Z2467⟩,Z3433⟩,⟨⟨(R u79 Z647 79),(R (R Z5149 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1757 102),Z6463,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u113 Z2732 113),Z3716⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5772 u36 36) u100 100) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,(R Z6676 u110 110),Z2109,Z2109⟩,(R u113 Z2956 113),Z4022⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4548 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 (R u18 Z1306 18) 26),Z6028,(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R Z2264 u36 36),(R Z7114 u110 110),(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1513 26),Z6311,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2529 113),Z7625,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3517⟩,⟨⟨Z714,(R Z5185 u124 124),Z714,Z714⟩,⟨Z1871,(R Z6520 u110 110),Z1871,Z1871⟩,(R u86 Z2794 86),Z3767⟩,⟨⟨(R u20 (R u18 Z982 18) 20),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u20 (R u18 Z982 18) 20),(R u20 (R u18 Z982 18) 20)⟩,⟨Z2139,Z6718,Z2139,Z2139⟩,(R (R Z3017 u90 90) u124 124),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4166,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1122 86),Z5849,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2166,(R Z6797 u88 88),Z2166,Z2166⟩,(R u63 Z3140 63)⟩,⟨⟨(R u102 Z282 102),(R Z4644 u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 (R u20 Z1396 20) 26),Z6091,(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2347,(R Z7308 u88 88),Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5009 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6384 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z7754,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1969 102),Z6579,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2860,Z3862⟩⟩,⟨⟨⟨Z88,Z4360,Z88,Z88⟩,⟨(R Z1180 u88 88),Z5902,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2197,Z6834,Z2197,Z2197⟩,Z3200⟩,⟨⟨(R u79 Z328 79),Z4708,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6139,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2374 u38 38),(R Z7500 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3375⟩,⟨⟨Z589,(R Z5039 u76 76),Z589,Z589⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2696 u84 84) u100 100),Z3661⟩,⟨⟨(R u15 Z765 15),(R Z5750 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2066 104),Z6620,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u49 Z2921 49),Z3931⟩⟩,⟨⟨⟨Z141,Z4500,Z141,Z141⟩,⟨Z1287,Z5999,Z1287,Z1287⟩,⟨Z2242,(R Z7090 u88 88),Z2242,Z2242⟩,(R u63 Z3235 63)⟩,⟨⟨(R u104 Z383 104),(R (R Z4803 u36 36) u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1495,Z6248,Z1495,Z1495⟩,⟨(R Z2479 u40 40),(R Z7560 u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3445⟩,⟨⟨(R u79 Z660 79),(R (R Z5153 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1786 u36 36),Z6476,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u113 Z2744 113),Z3745⟩,⟨⟨(R Z964 u84 84),(R (R Z5776 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2115,Z6684,Z2115,Z2115⟩,Z2977,Z4034⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4564 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1364,(R Z6048 u88 88),Z1364,Z1364⟩,⟨(R (R Z2290 u76 76) u100 100),Z7123,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z446 65),(R Z4901 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,Z6328,Z1529,Z1529⟩,⟨(R u113 Z2533 113),Z7632,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3563⟩,⟨⟨(R Z722 u110 110),(R (R Z5469 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1894 u38 38),Z6535,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u102 (R u86 Z2798 86) 102),Z3813⟩,⟨⟨(R u20 (R u18 Z986 18) 20),Z5822,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z2143,(R Z6734 u88 88),Z2143,Z2143⟩,(R u127 Z3056 127),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4174,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5855 u124 124),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2176,(R Z6805 u88 88),Z2176,Z2176⟩,(R u127 Z3154 127)⟩,⟨⟨(R u102 Z288 102),Z4660,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1401,Z6107,Z1401,Z1401⟩,⟨Z2354,Z7359,Z2354,Z2354⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,(R Z6392 u88 88),Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z7811,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩,⟨⟨(R u79 Z751 79),(R (R Z5710 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2001 u40 40),(R Z6588 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R Z2882 u40 40),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4444,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1189 20),Z5955,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2209,(R Z6874 u110 110),Z2209,Z2209⟩,Z3212⟩,⟨⟨(R u79 Z340 79),Z4718,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z6150,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7507 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3394⟩,⟨⟨(R u15 Z621 15),(R (R Z5049 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6439,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2700,Z3668⟩,⟨⟨(R u79 Z786 79),(R (R Z5764 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6656,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z2935,Z3978⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4510,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u26 (R u18 Z1296 18) 26),Z6012,(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2248,Z7096,Z2248,Z2248⟩,(R u63 Z3242 63)⟩,⟨⟨(R u104 Z397 104),Z4855,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1500,Z6264,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z7576,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨Z691,Z5173,Z691,Z691⟩,⟨Z1791,Z6492,Z1791,Z1791⟩,(R (R Z2774 u38 38) u50 50),Z3758⟩,⟨⟨Z969,(R (R Z5780 u36 36) u100 100),Z969,Z969⟩,⟨Z2130,(R Z6692 u110 110),Z2130,Z2130⟩,(R Z2986 u50 50),(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4574 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1371,Z6056,Z1371,Z1371⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z7133 u110 110),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R u127 Z3263 127)⟩,⟨⟨Z459,(R Z4917 u76 76),Z459,Z459⟩,⟨Z1536,Z6343,Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z7651,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3574⟩,⟨⟨(R u15 Z730 15),(R (R Z5598 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),Z6547,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z2815 63),Z3823⟩,⟨⟨Z1023,Z5827,Z1023,Z1023⟩,⟨Z2147,(R Z6744 u110 110),Z2147,Z2147⟩,(R u127 Z3063 127),(R (R Z4116 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4140,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1051 86),(R Z5841 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2152,Z6774,Z2152,Z2152⟩,Z3094⟩,⟨⟨(R (R Z269 u2 2) u38 38),(R (R (R Z4584 u36 36) u100 100) u124 124),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1388,Z6072,Z1388,Z1388⟩,⟨Z2338,(R Z7163 u110 110),Z2338,Z2338⟩,(R u63 Z3268 63)⟩,⟨⟨(R u26 Z478 26),(R (R Z4989 u76 76) u124 124),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1549 u90 90),(R Z6360 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2573 113),(R Z7684 u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3589⟩,⟨⟨(R u15 Z739 15),Z5627,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6556 u110 110),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u127 Z2846 127),Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4186,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R Z5864 u124 124),Z1154,Z1154⟩,⟨(R Z2184 u110 110),Z6819,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3177⟩,⟨⟨Z300,Z4680,Z300,Z300⟩,⟨(R u26 (R u20 Z1408 20) 26),Z6120,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2364,Z7422,Z2364,Z2364⟩,Z3321⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1653 u88 88),Z6408,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2636 113),Z3639⟩,⟨⟨(R u79 Z757 79),(R (R Z5716 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2010 104),Z6607,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u104 Z2891 104),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1202,Z5979,Z1202,Z1202⟩,⟨Z2219,(R Z6954 u88 88),Z2219,Z2219⟩,(R Z3224 u110 110)⟩,⟨⟨Z349,(R Z4733 u76 76),Z349,Z349⟩,⟨Z1478,Z6159,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7521 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨Z643,(R (R Z5117 u36 36) u100 100),Z643,Z643⟩,⟨(R (R (R Z1737 u2 2) u38 38) u50 50),Z6455,(R (R (R Z1737 u2 2) u38 38) u50 50),(R (R (R Z1737 u2 2) u38 38) u50 50)⟩,(R u49 Z2719 49),Z3701⟩,⟨⟨(R Z810 u76 76),(R (R Z5769 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2105,Z6667,Z2105,Z2105⟩,(R u113 Z2952 113),(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z4534,Z194,Z194⟩,⟨(R u26 (R u18 Z1303 18) 26),Z6020,(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2258,Z7106,Z2258,Z2258⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z421 1),(R (R Z4864 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1507 26),Z6284,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2526 113),Z7618,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3464⟩,⟨⟨Z703,Z5179,Z703,Z703⟩,⟨(R Z1814 u100 100),Z6512,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u102 (R u86 Z2789 86) 102),Z3763⟩,⟨⟨(R u20 Z978 20),(R (R Z5785 u36 36) u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2136,Z6704,Z2136,Z2136⟩,(R (R Z3014 u90 90) u124 124),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1110 86),Z5846,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2156,(R Z6793 u88 88),Z2156,Z2156⟩,Z3124⟩,⟨⟨Z275,Z4634,Z275,Z275⟩,⟨Z1393,Z6084,Z1393,Z1393⟩,⟨(R Z2343 u110 110),(R Z7169 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6371 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z7725,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3596⟩,⟨⟨(R u79 Z744 79),(R (R Z5667 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6568,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u127 Z2852 127),Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4340,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R Z5871 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2188 u110 110),Z6826,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3197⟩,⟨⟨(R u15 Z315 15),Z4696,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1413,Z6132,Z1413,Z1413⟩,⟨Z2371,(R Z7489 u88 88),Z2371,Z2371⟩,Z3327⟩,⟨⟨Z585,(R Z5035 u76 76),Z585,Z585⟩,⟨(R Z1657 u88 88),Z6416,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u20 Z2665 20),Z3645⟩,⟨⟨(R u15 Z762 15),Z5739,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6615 u110 110),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R Z2907 u88 88),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4484,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1283 u90 90),Z5992,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2238,(R Z7082 u88 88),Z2238,Z2238⟩,(R Z3229 u110 110)⟩,⟨⟨Z365,(R Z4748 u76 76),Z365,Z365⟩,⟨Z1490,Z6168,Z1490,Z1490⟩,⟨(R Z2475 u40 40),(R (R Z7557 u88 88) u110 110),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3434⟩,⟨⟨(R u79 Z648 79),(R (R Z5150 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u100 100),Z6464,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u113 Z2738 113),Z3724⟩,⟨⟨Z917,(R (R Z5773 u36 36) u100 100),Z917,Z917⟩,⟨Z2110,Z6679,Z2110,Z2110⟩,(R u113 Z2958 113),Z4024⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4550,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 (R u18 Z1308 18) 26),Z6031,(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨(R Z2266 u36 36),Z7115,(R Z2266 u36 36),(R Z2266 u36 36)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z437 65),Z4878,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,Z6312,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z7626,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3524⟩,⟨⟨(R Z719 u110 110),Z5186,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1885,Z6524,Z1885,Z1885⟩,(R u102 (R u86 Z2795 86) 102),Z3773⟩,⟨⟨(R u20 (R u18 Z983 18) 20),Z5817,(R u20 (R u18 Z983 18) 20),(R u20 (R u18 Z983 18) 20)⟩,⟨Z2140,Z6719,Z2140,Z2140⟩,Z3018,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4168,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5850 u124 124),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2170,(R Z6800 u88 88),Z2170,Z2170⟩,(R u127 Z3151 127)⟩,⟨⟨Z284,Z4646,Z284,Z284⟩,⟨(R u26 Z1397 26),Z6092,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2349,(R Z7315 u88 88),Z2349,Z2349⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5010 u76 76) u124 124),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6387 u88 88) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z7762,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩,⟨⟨(R u79 Z748 79),(R (R Z5671 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6583,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2866,Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4364 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z5910,Z1181,Z1181⟩,⟨Z2198,(R Z6835 u110 110),Z2198,Z2198⟩,Z3201⟩,⟨⟨(R u79 Z331 79),Z4712,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z6140,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2401,(R Z7501 u88 88),Z2401,Z2401⟩,Z3380⟩,⟨⟨Z590,(R Z5041 u76 76),Z590,Z590⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),Z3663⟩,⟨⟨(R u15 Z766 15),(R (R Z5761 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6623,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u49 Z2926 49),Z3959⟩⟩,⟨⟨⟨Z146,Z4504,Z146,Z146⟩,⟨(R u26 (R u18 Z1290 18) 26),Z6007,(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2243,(R Z7092 u88 88),Z2243,Z2243⟩,(R u63 Z3237 63)⟩,⟨⟨(R u104 Z386 104),(R (R Z4839 u36 36) u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1496,Z6255,Z1496,Z1496⟩,⟨(R u104 Z2497 104),(R Z7565 u88 88),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3451⟩,⟨⟨Z669,(R (R Z5154 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1787 u36 36),(R Z6480 u110 110),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u113 Z2745 113),Z3746⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5777 u36 36) u100 100) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2116,Z6686,Z2116,Z2116⟩,(R u26 Z2978 26),Z4036⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4566 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1366,Z6051,Z1366,Z1366⟩,⟨(R (R Z2291 u76 76) u124 124),Z7127,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z449 65),(R Z4910 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,(R Z6335 u110 110),Z1530,Z1530⟩,⟨(R u113 Z2534 113),Z7638,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3564⟩,⟨⟨(R Z723 u110 110),(R (R Z5470 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1896 u38 38),Z6536,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u102 (R u86 Z2799 86) 102),Z3814⟩,⟨⟨(R u20 Z987 20),Z5823,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2144,Z6735,Z2144,Z2144⟩,(R u127 Z3057 127),(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4175,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5856,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2177,Z6806,Z2177,Z2177⟩,(R u127 Z3162 127)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4668 u124 124),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1404,Z6112,Z1404,Z1404⟩,⟨Z2355,Z7374,Z2355,Z2355⟩,(R Z3316 u124 124)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1630,(R Z6395 u88 88),Z1630,Z1630⟩,⟨(R u113 Z2632 113),Z7836,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩,⟨⟨(R u79 Z752 79),(R (R Z5712 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2002 u40 40),Z6591,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2883 u40 40),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z5959,Z1190,Z1190⟩,⟨Z2212,Z6875,Z2212,Z2212⟩,Z3214⟩,⟨⟨(R u79 Z341 79),Z4720,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z6151,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7509 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3395⟩,⟨⟨(R u15 Z622 15),(R Z5050 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6440,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2706 49),Z3670⟩,⟨⟨(R u79 Z787 79),(R (R Z5765 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2083,(R Z6659 u110 110),Z2083,Z2083⟩,(R u113 Z2940 113),Z3980⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4514 u36 36) u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R Z6015 u110 110),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2249,Z7097,Z2249,Z2249⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z400 u88 88),(R Z4857 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1501 26),Z6272,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2515 49),Z7583,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨Z692,Z5174,Z692,Z692⟩,⟨Z1808,Z6495,Z1808,Z1808⟩,(R (R (R Z2776 u22 22) u38 38) u50 50),Z3759⟩,⟨⟨(R u20 (R u18 Z971 18) 20),(R (R (R Z5781 u36 36) u100 100) u124 124),(R u20 (R u18 Z971 18) 20),(R u20 (R u18 Z971 18) 20)⟩,⟨Z2131,(R Z6695 u110 110),Z2131,Z2131⟩,Z2997,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4576 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1375,Z6063,Z1375,Z1375⟩,⟨Z2300,Z7136,Z2300,Z2300⟩,Z3264⟩,⟨⟨(R u26 Z465 26),(R Z4920 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u86 Z1540 86),Z6344,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2568 113),Z7662,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3575⟩,⟨⟨(R u15 Z731 15),(R Z5606 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,Z6548,Z1911,Z1911⟩,(R u63 Z2826 63),Z3826⟩,⟨⟨Z1037,Z5828,Z1037,Z1037⟩,⟨Z2148,Z6745,Z2148,Z2148⟩,Z3085,(R Z4118 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),Z4142,(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨(R u86 Z1052 86),Z5842,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2153,Z6776,Z2153,Z2153⟩,Z3095⟩,⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R (R Z4588 u36 36) u100 100),(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨Z1389,Z6079,Z1389,Z1389⟩,⟨Z2339,Z7164,Z2339,Z2339⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z481 u2 2),(R Z4991 u76 76),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z7692,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3591⟩,⟨⟨(R u15 Z741 15),(R Z5641 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z6559,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z2847 127),Z3841⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z5865,Z1167,Z1167⟩,⟨(R Z2185 u110 110),Z6821,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3191⟩,⟨⟨(R u15 Z305 15),(R Z4688 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z6123,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2367,Z7429,Z2367,Z2367⟩,Z3322⟩,⟨⟨(R u79 Z557 79),(R Z5031 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),Z6411,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2645,Z3641⟩,⟨⟨(R u15 Z759 15),Z5727,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,Z6608,Z2029,Z2029⟩,Z2896,Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4470,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1236 26),Z5980,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2230,Z6977,Z2230,Z2230⟩,(R Z3226 u110 110)⟩,⟨⟨Z353,(R Z4740 u76 76),Z353,Z353⟩,⟨Z1479,Z6160,Z1479,Z1479⟩,⟨Z2454,(R Z7528 u88 88),Z2454,Z2454⟩,Z3420⟩,⟨⟨(R u79 Z645 79),(R (R Z5128 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1755 102),Z6456,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2727 113),Z3703⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5770 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,Z6672,Z2107,Z2107⟩,(R u113 Z2953 113),(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4538,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1304 26),Z6023,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2261,Z7108,Z2261,Z2261⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z4865 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1510,Z6292,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z7623 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨Z708,Z5182,Z708,Z708⟩,⟨(R Z1815 u100 100),Z6516,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u86 Z2792 86),Z3764⟩,⟨⟨(R u20 Z980 20),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2137,Z6707,Z2137,Z2137⟩,(R (R Z3015 u90 90) u124 124),(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1111 86),Z5847,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2164,(R Z6794 u88 88),Z2164,Z2164⟩,(R u63 Z3127 63)⟩,⟨⟨(R u102 Z277 102),Z4636,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1394,(R Z6087 u110 110),Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z7171,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z507 u76 76),(R Z5007 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6379 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z7726,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨(R u79 Z745 79),(R (R Z5668 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6571,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z2855,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4344,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),(R Z5872 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,Z6827,Z2189,Z2189⟩,Z3198⟩,⟨⟨(R u15 Z318 15),(R Z4704 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u20 Z1414 20),Z6135,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2372 u38 38),(R Z7496 u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3345⟩,⟨⟨Z586,(R Z5037 u76 76),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2694 u100 100) u124 124),Z3647⟩,⟨⟨(R u15 Z763 15),Z5746,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2064 104),(R Z6616 u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2912,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4486,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1285 u90 90),Z5995,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2240,(R Z7083 u88 88),Z2240,Z2240⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z377 u40 40),Z4757,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1491,Z6244,Z1491,Z1491⟩,⟨Z2477,(R Z7558 u88 88),Z2477,Z2477⟩,Z3436⟩,⟨⟨(R u79 Z657 79),(R (R Z5151 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,Z6472,Z1765,Z1765⟩,(R u113 Z2739 113),Z3729⟩,⟨⟨Z960,(R (R Z5774 u36 36) u100 100),Z960,Z960⟩,⟨Z2112,Z6680,Z2112,Z2112⟩,Z2965,Z4026⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4560 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1311 26),Z6039,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2269,Z7116,Z2269,Z2269⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z440 65),Z4886,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1519 26),Z6315,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2531 113),(R Z7629 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3525⟩,⟨⟨(R Z720 u110 110),Z5189,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1892 u38 38),Z6527,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u102 Z2796 102),Z3774⟩,⟨⟨(R u20 (R u18 Z984 18) 20),Z5818,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2141,Z6730,Z2141,Z2141⟩,(R u63 Z3024 63),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4170,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5852 u124 124),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2171,(R Z6801 u88 88),Z2171,Z2171⟩,(R u127 Z3152 127)⟩,⟨⟨(R u102 Z286 102),Z4648,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1398 26),Z6095,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2351,(R Z7317 u88 88),Z2351,Z2351⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1606,(R (R Z6388 u88 88) u110 110),Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z7765 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩,⟨⟨(R u79 Z749 79),Z5694,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,Z6584,Z1989,Z1989⟩,Z2872,Z3864⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4428,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1187 20),Z5914,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2203,(R Z6870 u110 110),Z2203,Z2203⟩,Z3208⟩,⟨⟨(R u79 Z334 79),(R Z4714 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),Z6147,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7502 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3392⟩,⟨⟨Z591,(R Z5046 u76 76),Z591,Z591⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6435 u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3665⟩,⟨⟨(R u15 Z767 15),(R (R Z5762 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6624,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u49 Z2929 49),Z3971⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4506 u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u26 Z1291 26),Z6008,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2245,(R Z7094 u88 88),Z2245,Z2245⟩,(R u63 Z3239 63)⟩,⟨⟨(R u104 Z392 104),(R (R Z4849 u36 36) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1497,Z6256,Z1497,Z1497⟩,⟨(R u104 Z2498 104),Z7573,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3452⟩,⟨⟨Z671,(R (R (R Z5155 u36 36) u100 100) u124 124),Z671,Z671⟩,⟨(R Z1788 u36 36),Z6483,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2750,Z3747⟩,⟨⟨(R Z966 u84 84),(R (R Z5778 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2125,Z6688,Z2125,Z2125⟩,(R u26 Z2981 26),(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4568 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1369,Z6052,Z1369,Z1369⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7131,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1534 86),(R Z6336 u110 110),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2535 113),Z7647,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3566⟩,⟨⟨(R u15 Z726 15),(R (R Z5472 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,Z6539,Z1897,Z1897⟩,Z2806,Z3816⟩,⟨⟨(R u20 Z988 20),Z5824,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2145,Z6737,Z2145,Z2145⟩,(R u127 Z3061 127),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z5857,Z1129,Z1129⟩,⟨Z2178,Z6815,Z2178,Z2178⟩,(R u127 Z3164 127)⟩,⟨⟨(R u102 Z291 102),Z4672,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 (R u20 Z1405 20) 26),(R Z6115 u88 88),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2358,Z7389,Z2358,Z2358⟩,Z3317⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1631,(R Z6399 u88 88),Z1631,Z1631⟩,⟨(R u113 Z2633 113),(R Z7839 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩,⟨⟨(R u79 Z753 79),(R (R Z5713 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2004 104),Z6592,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R Z2884 u40 40),Z3875⟩⟩,⟨⟨⟨Z113,Z4454,Z113,Z113⟩,⟨(R u20 Z1199 20),Z5968,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2214,(R Z6880 u110 110),Z2214,Z2214⟩,Z3216⟩,⟨⟨(R u79 Z343 79),(R Z4724 u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1469,Z6152,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7511 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3397⟩,⟨⟨(R u15 Z630 15),(R Z5051 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z6444,Z1712,Z1712⟩,(R u49 Z2707 49),Z3680⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2084,(R Z6660 u110 110),Z2084,Z2084⟩,(R u113 Z2943 113),Z4002⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4515 u36 36) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u26 Z1298 26),(R Z6016 u110 110),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2252,Z7102,Z2252,Z2252⟩,(R u63 Z3245 63)⟩,⟨⟨Z406,(R (R Z4861 u36 36) u100 100),Z406,Z406⟩,⟨Z1503,Z6276,Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z7587,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨Z694,(R Z5176 u124 124),Z694,Z694⟩,⟨Z1811,Z6496,Z1811,Z1811⟩,(R (R (R Z2778 u22 22) u38 38) u50 50),Z3760⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R (R Z5782 u36 36) u100 100),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2133,(R Z6696 u110 110),Z2133,Z2133⟩,Z3008,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4578 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,Z6064,Z1376,Z1376⟩,⟨Z2302,Z7147,Z2302,Z2302⟩,(R u63 Z3265 63)⟩,⟨⟨(R u26 Z471 26),(R Z4961 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u86 Z1541 86),(R Z6352 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2569 113),Z7679,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3577⟩,⟨⟨(R u15 Z732 15),(R (R Z5613 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6551,Z1923,Z1923⟩,(R u127 Z2834 127),Z3829⟩,⟨⟨(R (R Z1045 u17 17) u22 22),Z5829,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2149,Z6747,Z2149,Z2149⟩,Z3086,(R Z4119 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20527 ok20527)
