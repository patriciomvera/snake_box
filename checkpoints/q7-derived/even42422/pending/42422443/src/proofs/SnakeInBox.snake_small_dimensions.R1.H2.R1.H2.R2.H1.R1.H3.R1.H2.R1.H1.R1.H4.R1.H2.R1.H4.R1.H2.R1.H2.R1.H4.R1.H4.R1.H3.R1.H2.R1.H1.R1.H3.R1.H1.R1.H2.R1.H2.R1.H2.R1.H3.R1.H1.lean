import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s26264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 1117012562409111568) (lf 127005875364007) (lf 127005875364007)) (node (lf 182525104881738) (lf 1116992771199664182) (lf 182525104881738) (lf 182525104881738)) (node (lf 7584194605) (lf 1044938474622779440) (lf 7584194605) (lf 7584194605))) (node (node (lf 11476787339) (lf 92369915805712) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 136347495497752) (lf 59927477723173) (lf 59927477723173)) (node (lf 8043744303020015894674) (lf 860280997248581652) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 15570141288) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558702747794) (lf 136350381572148) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094074901) (lf 7600842277067709333544) (lf 4094074901) (lf 4094074901)) (node (lf 8389369947) (lf 765686710691774472) (lf 8389369947) (lf 8389369947)) (lf 141304224719037)) (node (node (lf 10551960966120767406094) (lf 783718697226534928) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 68723570860061) (lf 9298276000423524368428) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 6936741473815424745508) (lf 1925315) (lf 1925315)) (lf 3424537))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 783718697226534936) (lf 3288670245) (lf 3288670245)) (node (lf 131405532684431) (lf 981901273039798344) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 990907372917112880) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 138549404860432) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 1135039055815114776) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443482325) (lf 120959097602096) (lf 16443482325) (lf 16443482325)) (lf 16577880279)) (node (node (lf 10330320810210796666888) (lf 1080966176089964602) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135801968320663) (lf 1008898681950765096) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733455517) (lf 115457848393736) (lf 121510733455517) (lf 121510733455517)) (lf 974943)) (node (node (lf 2214797329) (lf 963864884028997648) (lf 2214797329) (lf 2214797329)) (node (lf 1135011022429847708) (lf 8855446057362144362542) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 7674692301558441803812) (lf 1892455) (lf 1892455)) (lf 3326245))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 1135001672419213336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434513) (lf 8265105228598277226574) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 108864268189756) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1204243) (lf 131954482479128) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 85766739230748) (lf 7583703085) (lf 7583703085)) (node (lf 15101255893) (lf 13960208464) (lf 15101255893) (lf 15101255893)) (lf 1153058410315284712)) (node (node (lf 8043618171440365453450) (lf 1008923977362178134) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 991285) (lf 6715398563727063498796) (lf 991285) (lf 991285)) (node (lf 1843423) (lf 801722100888240148) (lf 1843423) (lf 1843423)) (lf 8658067569)) (node (node (lf 1466531) (lf 102258474123280) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 1135009369000722484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 11140464678) (lf 66528037642313) (lf 66528037642313)) (lf 3277107))) (node (node (node (lf 79790579942186610048679940) (lf 3449251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498123) (lf 138546787024920) (lf 129204227498123) (lf 129204227498123)) (node (lf 131956429430990) (lf 9150566962934502342742) (lf 131956429430990) (lf 131956429430990)) (node (lf 16309182643) (lf 127556637229126) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837769598262853778) (lf 8265069172313467502620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733373595) (lf 6567707497755597504520) (lf 121510733373595) (lf 121510733373595)) (lf 2072701)) (node (node (lf 103914654638229) (lf 116553869885456) (lf 103914654638229) (lf 103914654638229)) (node (lf 102816351084699) (lf 1135001672419278892) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 108861583835156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3219847)) (node (node (lf 1026915284114751620) (lf 131948912115728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1117009263874179124) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425576) (lf 127554758180906) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3162451) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 1135039055815114768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 9298113876334496874550) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 13556596784) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 10939170832) (lf 13624500363) (lf 13624500363)) (node (lf 12684992683) (lf 1008919572671741976) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 9932890132) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513108) (lf 990906274479308880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1237015) (lf 1237015)) (node (lf 7852171285) (lf 837761893560385576) (lf 7852171285) (lf 7852171285)) (node (lf 8389402717) (lf 909801896485978120) (lf 8389402717) (lf 8389402717)) (lf 1153060609606975676)) (node (node (lf 1564833) (lf 954855485616750608) (lf 1564833) (lf 1564833)) (node (lf 4094009373) (lf 927837185984856110) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 846766893926055972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3293533) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 954855485616750616) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125265038) (lf 1008923970718318664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 134148204101680) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 107213926793240) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 756690504137375772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653364884) (lf 12819251250) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16577650871)) (node (node (lf 6107144219) (lf 117660831105096) (lf 6107144219) (lf 6107144219)) (node (lf 1107989974220062870) (lf 8265069178910537269288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103322218653) (lf 134149546344456) (lf 139103322218653) (lf 139103322218653)) (lf 2105583)) (node (node (lf 6509830161) (lf 95661001654288) (lf 6509830161) (lf 6509830161)) (node (lf 1564847) (lf 954863182198259764) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 108862657576996) (lf 6912794663) (lf 6912794663)) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 1080959575597105176) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 9150566958536455831630) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 120958896275516) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 107212853280796) (lf 5570207763) (lf 5570207763)) (node (lf 62125695639569) (lf 1008892084880834588) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354475983060) (lf 14093639762) (lf 136354475983060) (lf 136354475983060)) (lf 8255332411)) (node (node (lf 51131384569877) (lf 1080987066810892384) (lf 51131384569877) (lf 51131384569877)) (node (lf 991273) (lf 8855220876281263800364) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 945837291111579668) (lf 1843297) (lf 1843297)) (lf 1056889)) (node (node (lf 88255274414894044227608610) (lf 119852807651344) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821735768159698950) (lf 123151745351732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 1098969576328527910) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391803))) (node (node (node (lf 9195012228) (lf 3391869) (lf 9195012228) (lf 9195012228)) (node (lf 8633859947400709554314) (lf 1008906378532012056) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 8855446081551400173658) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 115462277578826) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46731190542357) (lf 100066497314868) (lf 46731190542357) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 9298113862040845713436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 6272631650169745866760) (lf 138003407790235) (lf 138003407790235)) (lf 68727329366077)) (node (node (lf 12684861589) (lf 131948911722512) (lf 12684861589) (lf 12684861589)) (node (lf 7010609527555859234970) (lf 8043618180232095678508) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 120956211920916) (lf 942187) (lf 942187)) (lf 3293449)) (node (node (lf 30239724199943) (lf 1008919572671741968) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385788735498) (lf 1117010363385823284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 1044928579286925354) (lf 7315742795) (lf 7315742795)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 837755296490422296) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300615) (lf 8265096210403906191418) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449731119) (lf 15570108464) (lf 7449731119) (lf 7449731119))) (node (node (lf 10470113412) (lf 107214866432016) (lf 10470113412) (lf 10470113412)) (node (lf 26941189349415) (lf 1080980466318344216) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045589) (lf 12819152934) (lf 64327672045589) (lf 64327672045589)) (lf 1135041812513980628)) (node (node (lf 12282159239) (lf 981891933365026870) (lf 12282159239) (lf 12282159239)) (node (lf 64324987297813) (lf 1008898681950601256) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820701) (lf 74774038839304) (lf 6241820701) (lf 6241820701)) (lf 1153060609204125884)) (node (node (lf 1826971) (lf 1134999473395925008) (lf 1826971) (lf 1826971)) (node (lf 95509714816837451367415836) (lf 1080959575597154350) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258149) (lf 1044925280483147812) (lf 7047258149) (lf 7047258149)) (lf 3473695))) (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 57727649128457) (lf 1134999473395925016) (lf 57727649128457) (lf 57727649128457)) (node (lf 6510223439) (lf 1080983764853276744) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991998988336) (lf 846774593728774194) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26940249612297) (lf 13086654488) (lf 26940249612297) (lf 26940249612297)) (node (lf 3288719401) (lf 9297915703657241051164) (lf 3288719401) (lf 3288719401)) (node (lf 14430134471) (lf 990895278490615868) (lf 14430134471) (lf 14430134471)) (lf 13872528070710259515496)) (node (node (lf 10537361547) (lf 131954482479176) (lf 10537361547) (lf 10537361547)) (node (lf 3691421721) (lf 9298113868637915480104) (lf 3691421721) (lf 3691421721)) (node (lf 1135030266232520860) (lf 6936714443421567451156) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056383)) (node (node (lf 1335331) (lf 927837185984806928) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 1116992771199516724) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 120957285662756) (lf 15638257831) (lf 15638257831)) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 102258474123288) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 53331750363153) (lf 8265105231896812109908) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 8117504244514963456060) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 92369916067880) (lf 10403094675) (lf 10403094675)) (node (lf 63225878437907) (lf 7822257242551085383708) (lf 63225878437907) (lf 63225878437907)) (node (lf 16644833492) (lf 15570108511) (lf 16644833492) (lf 16644833492)) (lf 16980599003)) (node (node (lf 10478164998020239958042) (lf 92361661284368) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 32439015923739) (lf 837764092583641132) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095471648) (lf 6936777493816350752788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249050873)) (node (node (lf 95119098552453) (lf 138546787024912) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575865442498) (lf 954876376337989684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136904835915945) (lf 11408900138) (lf 136904835915945) (lf 136904835915945)) (lf 3375425))) (node (node (node (lf 11275411588) (lf 3506557) (lf 11275411588) (lf 11275411588)) (node (lf 26941055131685) (lf 954865381221548056) (lf 26941055131685) (lf 26941055131685)) (node (lf 102158438020455122562727954) (lf 105015306608690) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 127557308317776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371656237074) (lf 13086818356) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7852171315) (lf 6420241649148895789096) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029609626) (lf 8560027915313891016712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672658288700)) (node (node (lf 8117414157133615939732) (lf 783712100156669968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 1008900880974020652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 7674755343157132083220) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 88859811120682653817520134) (lf 1135023662652096528) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 1135026961187029044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943787) (lf 936846584397054000) (lf 16040943787) (lf 16040943787)) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 981870486713761816) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912858267791) (lf 963883575726948424) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 945870276460675120) (lf 16175194287) (lf 16175194287))) (node (node (lf 11544002692) (lf 117660831105040) (lf 11544002692) (lf 11544002692)) (node (lf 11142049619144025096206) (lf 1008926169741606936) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16443416787) (lf 11409285162) (lf 16443416787) (lf 16443416787)) (lf 16712130803)) (node (node (lf 1677910037) (lf 107214866546746) (lf 1677910037) (lf 1677910037)) (node (lf 30239992635415) (lf 819747495990444072) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890978005) (lf 8560136001704948105224) (lf 123709890978005) (lf 123709890978005)) (lf 1007735)) (node (node (lf 2214830105) (lf 837764092583575568) (lf 2214830105) (lf 2214830105)) (node (lf 139100905906333) (lf 8855256906177794457646) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443580645) (lf 97867541135396) (lf 16443580645) (lf 16443580645)) (lf 3195173))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 128104447402121) (lf 94562832187416) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 1117024657037197384) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731804368) (lf 11946262578) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389090457605750792) (lf 113262784528408) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7583703087) (lf 8855220867485170778140) (lf 7583703087) (lf 7583703087)) (node (lf 14430036119) (lf 13288333382) (lf 14430036119) (lf 14430036119)) (lf 141303956283625)) (node (node (lf 14698111123) (lf 1080977171206242382) (lf 14698111123) (lf 14698111123)) (node (lf 991287) (lf 9298167911833444024360) (lf 991287) (lf 991287)) (node (lf 794719) (lf 9002749779680795328532) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 417827) (lf 1080959575597105168) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 981886979388424244) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 9002947946860493013028) (lf 16577781927) (lf 16577781927)) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218878664843) (lf 119852807651352) (lf 96218878664843) (lf 96218878664843)) (node (lf 132506252353743) (lf 8855446078252865290324) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880275) (lf 9003056046445689634876) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1134999476013858856) (lf 14161207443) (lf 14161207443)) (node (lf 102816619585683) (lf 954848888547246108) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 16376127604) (lf 121510733439179) (lf 121510733439179)) (lf 16846250203)) (node (node (lf 103914386186389) (lf 100059182202896) (lf 103914386186389) (lf 103914386186389)) (node (lf 11585104750433446215706) (lf 981879282806980652) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101304993) (lf 103364025614356) (lf 15101304993) (lf 15101304993)) (lf 17249018081)) (node (node (lf 774711505958748292) (lf 1080966172666970128) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 1117005965339246644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803241) (lf 8560136020396645777450) (lf 136905372803241) (lf 136905372803241)) (lf 3506497))) (node (node (node (lf 1171595) (lf 3506559) (lf 1171595) (lf 1171595)) (node (lf 59926403964965) (lf 117653516124184) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410819158163) (lf 127556167467103) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676543674628493180980) (lf 14093746258) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117108525670547) (lf 119857706909748) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 9150359772062875484200) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510321755) (lf 91268592222216) (lf 6510321755) (lf 6510321755)) (lf 139105067245789)) (node (node (lf 221207) (lf 963856087935844368) (lf 221207) (lf 221207)) (node (lf 4094124061) (lf 8265123224305089069100) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 6936723459416915230756) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 100616656707719) (lf 1117010363385823248) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315529803) (lf 1117024657037197364) (lf 7315529803) (lf 7315529803)) (node (lf 1126030764498567338) (lf 891816085010481200) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490125))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 6715398561535624495238) (lf 1080987063388209168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 182526178623562) (lf 8265069186607118663734) (lf 182526178623562) (lf 182526178623562)) (node (lf 8389501029) (lf 103361341259824) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 94568939094032) (lf 13624270987) (lf 13624270987)) (node (lf 11068532865974057410602) (lf 138546787188760) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8929188018558074372242) (lf 105013292957716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 134155988795496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116558232961156) (lf 136352529055796) (lf 116558232961156) (lf 116558232961156)) (node (lf 7852236853) (lf 7822203205952626606120) (lf 7852236853) (lf 7852236853)) (node (lf 6241869853) (lf 801715503818473480) (lf 6241869853) (lf 6241869853)) (lf 141304224522429)) (node (node (lf 1319067) (lf 92362466721808) (lf 1319067) (lf 1319067)) (node (lf 4094074925) (lf 819750793317351470) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 93469494558756) (lf 1925283) (lf 1925283)) (lf 3375389))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 92362466721816) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297862) (lf 1008922871206674504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 1098993765584617520) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 92369915805720) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 1135043453861691416) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832803989) (lf 122610311200816) (lf 14832803989) (lf 14832803989)) (lf 16577880247)) (node (node (lf 1269787) (lf 1080971125435793466) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 1080956277062434856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 139103053766813) (lf 120955406614536) (lf 139103053766813) (lf 139103053766813)) (lf 14093889000144529899614)) (node (node (lf 270361) (lf 1080958476085461008) (lf 270361) (lf 270361)) (node (lf 138551150084252) (lf 9150666020136072118318) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047274567) (lf 8560136017098110894116) (lf 7047274567) (lf 7047274567)) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 1044928033423917192) (lf 95661001654296) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223433) (lf 8855401038958056620110) (lf 6510223433) (lf 6510223433)) (node (lf 140753663492304) (lf 111063291478076) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1543675923) (lf 136352529055768) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 927827290380206108) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711868629) (lf 13959422032) (lf 16711868629) (lf 16711868629)) (lf 2056315)) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 8120606761) (lf 6862972516317008347180) (lf 8120606761) (lf 8120606761)) (node (lf 1827035) (lf 846758097833033748) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 1351717) (lf 4832264208) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 113254932742196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129453998121) (lf 936839987327270950) (lf 62129453998121) (lf 62129453998121)) (lf 3309875))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082649227) (lf 100060390408216) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430990) (lf 8855446079352376918102) (lf 131956429430990) (lf 131956429430990)) (node (lf 9224480056519836713138) (lf 13288439878) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 95668450787374) (lf 1220629) (lf 1220629)) (node (lf 1089973376620322978) (lf 8043735265026314502172) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139035) (lf 81372987424776) (lf 138003542139035) (lf 138003542139035)) (lf 68727732084845)) (node (node (lf 12684894365) (lf 117653515730960) (lf 12684894365) (lf 12684894365)) (node (lf 138001260109995) (lf 8855256905078282829868) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 111060607123476) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 1368103) (lf 136347495497744) (lf 1368103) (lf 1368103)) (node (lf 1477224663142154248) (lf 1135023662652096564) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1117024664621465768) (lf 11409391658) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3227975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 756690501989793816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100948774286038799349235726) (lf 8265123229802647207990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 13959299120) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611119755) (lf 13086654480) (lf 11611119755) (lf 11611119755)) (node (lf 12684992677) (lf 1080977167783411736) (lf 12684992677) (lf 12684992677)) (node (lf 64327672045651) (lf 990873288258060308) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 9003002014245277368400) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 107214598111286) (lf 5838675991) (lf 5838675991)) (node (lf 33538661720085) (lf 92363808997416) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510321693) (lf 945830694041813000) (lf 6510321693) (lf 6510321693)) (lf 9445872513900345000124)) (node (node (lf 1269911) (lf 1008898681950502928) (lf 1269911) (lf 1269911)) (node (lf 8389107757) (lf 954858784151732270) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 11006246948) (lf 1876069) (lf 1876069)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3342685) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 1008898681950502936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 1117010363385823304) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 103366038880306) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 95668450738200) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 7822176177757792567324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 11946156082) (lf 1761367) (lf 1761367)) (lf 9150697582724241866934)) (node (node (lf 3959644179) (lf 119859854393416) (lf 3959644179) (lf 3959644179)) (node (lf 9076653868811560468630) (lf 8855364989270316662824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053717661) (lf 6272631656766815633428) (lf 139103053717661) (lf 139103053717661)) (lf 2105535)) (node (node (lf 794657) (lf 819750793317302288) (lf 794657) (lf 794657)) (node (lf 499761) (lf 981884780365135924) (lf 499761) (lf 499761)) (node (lf 16040927463) (lf 111061680865316) (lf 16040927463) (lf 16040927463)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 1116988373152940056) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223377) (lf 8855446074954330406990) (lf 6510223377) (lf 6510223377)) (node (lf 7986896947) (lf 127555966140476) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422740499) (lf 783718705078321192) (lf 3422740499) (lf 3422740499)) (node (lf 7583703057) (lf 1080949679992504348) (lf 7583703057) (lf 7583703057)) (node (lf 15034138836) (lf 14765514844) (lf 15034138836) (lf 15034138836)) (lf 8255135803)) (node (node (lf 10478020867438799962132) (lf 1117015863829921888) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 991257) (lf 9150368781461153497132) (lf 991257) (lf 991257)) (node (lf 12987084341976450695248) (lf 990873288056373268) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8657969249)) (node (node (lf 88255274378863047984037892) (lf 123151745187856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 131948912115764) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 114360350015526) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178813))) (node (node (node (lf 92368171745412) (lf 3416479) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913990596238000266) (lf 1080963973643681816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222141603906) (lf 9298167939321234718810) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 134153975529546) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 46732801155093) (lf 107214597963828) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074931) (lf 8265105201110486532124) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956933029675210) (lf 738665108900970504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727329235005)) (node (node (lf 14832345237) (lf 136347495104528) (lf 14832345237) (lf 14832345237)) (node (lf 9224227824150620029098) (lf 8264979109117012951084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 127553281785876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 56628540203047) (lf 1080977167783411728) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 1008926169741606964) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 1098971775352274986) (lf 7315742763) (lf 7315742763)) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3342675) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 85766739034136) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 9298113878533520130106) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 884784) (lf 16175194347) (lf 16175194347))) (node (node (lf 11543855236) (lf 10939334672) (lf 11543855236) (lf 11543855236)) (node (lf 61026184060971) (lf 1117009263874179096) (lf 61026184060971) (lf 61026184060971)) (node (lf 1531287651155091538) (lf 11140849702) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 1135043461982748884)) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 14429642887) (lf 14429642887)) (node (lf 1499191) (lf 1080956277062271016) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 1098953083654111240) (lf 68725718556701) (lf 68725718556701)) (lf 1056891)) (node (node (lf 1237135) (lf 783720896249823248) (lf 1237135) (lf 1237135)) (node (lf 103916399599773) (lf 1116988373152989230) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852630117) (lf 90167201628196) (lf 7852630117) (lf 7852630117)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 783720896249823256) (lf 7046766601) (lf 7046766601)) (node (lf 7583965263) (lf 1117012562409111624) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991730552880) (lf 9002857882564526833714) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398537) (lf 107214597963800) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 774704901304713244) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 105015977803836) (lf 16577650899) (lf 16577650899)) (lf 136905775554793)) (node (node (lf 12550643867) (lf 138549404860488) (lf 12550643867) (lf 12550643867)) (node (lf 8120623157) (lf 8265123222106065813544) (lf 8120623157) (lf 8120623157)) (node (lf 1135028616763703452) (lf 90169885884436) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2023663)) (node (node (lf 303139) (lf 954858784151683088) (lf 303139) (lf 303139)) (node (lf 614467) (lf 1135007169977434164) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 11006738468) (lf 16040911047) (lf 16040911047)) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3506545) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 4832264216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843385361) (lf 8855401042256591503444) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 936852083834486844) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 954855490918711336) (lf 12013707411) (lf 12013707411)) (node (lf 92484965266054652776169490) (lf 8264979100320919928860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 1564780) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 10478164998020038606868) (lf 94560952975376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 67623924949035) (lf 94562832252972) (lf 67623924949035) (lf 67623924949035)) (node (lf 12987084341976450596896) (lf 97866467393556) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17249050865)) (node (node (lf 125905692598437) (lf 1080963973643681808) (lf 125905692598437) (lf 125905692598437)) (node (lf 963883583311200390) (lf 981897974504865844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803301) (lf 936842186350526506) (lf 136905372803301) (lf 136905372803301)) (lf 3408193))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 1135009369000722456) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020456222074355730) (lf 105015977697340) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 13959528528) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 113262784528436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661834789) (lf 774711498374479912) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956382669815962) (lf 738665112927502344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672121417788)) (node (node (lf 270363) (lf 85765396856848) (lf 270363) (lf 270363)) (node (lf 1548349) (lf 8265069181109560524844) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 9002947938064399990804) (lf 1876163) (lf 1876163)) (lf 3490065)) (node (node (lf 100617059377319) (lf 981902372551442448) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 1080987063388209204) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250187) (lf 990889780730806320) (lf 16846250187) (lf 16846250187)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 1008892084880637976) (lf 2751782921) (lf 2751782921)) (node (lf 131405532717255) (lf 1008919572671742024) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 1044949469739221040) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 123156241842192) (lf 1171471) (lf 1171471)) (node (lf 11142328842871013457934) (lf 1080987063388209176) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14295916693) (lf 97862910623792) (lf 14295916693) (lf 14295916693)) (lf 16712130791)) (node (node (lf 1677910025) (lf 927843788759089210) (lf 1677910025) (lf 1677910025)) (node (lf 65424633258023) (lf 7896026211044618059816) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 108860778528776) (lf 139103322218715) (lf 139103322218715)) (lf 1007727)) (node (node (lf 2214830097) (lf 94562832187408) (lf 2214830097) (lf 2214830097)) (node (lf 103916332482716) (lf 8855274920576303972398) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638241445) (lf 7674647265562168016932) (lf 15638241445) (lf 15638241445)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 1008900880973791256) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523123217) (lf 7896161339924160348238) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541480) (lf 134152364916786) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389090458612408334) (lf 116561319460888) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 62125695688721) (lf 9297942725255005323292) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650839) (lf 13557555274) (lf 16577650839) (lf 16577650839)) (lf 17249018101)) (node (node (lf 12550627467) (lf 1008922875703066708) (lf 12550627467) (lf 12550627467)) (node (lf 8120623129) (lf 9150666016837537234984) (lf 8120623129) (lf 8120623129)) (node (lf 778331) (lf 91269397528596) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 1351843) (lf 1116988373152940048) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1008908577555300404) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 765703199339659302) (lf 15503777959) (lf 15503777959)) (lf 3506479))) (node (node (node (lf 40133852274697) (lf 3309941) (lf 40133852274697) (lf 40133852274697)) (node (lf 129204361732267) (lf 123151745187864) (lf 129204361732267) (lf 129204361732267)) (node (lf 131956429430990) (lf 9298167936022699835476) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880243) (lf 1098981670956924988) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 94568939159596) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 963856087936204828) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 16375513183) (lf 138003542139091) (lf 138003542139091)) (lf 16846250171)) (node (node (lf 12684861595) (lf 102258473893904) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393267) (lf 1008900880973856812) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474257) (lf 7674692292762348781588) (lf 141302345474257) (lf 141302345474257)) (lf 17248952545)) (node (node (lf 1026915284316102818) (lf 113254932742160) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729796874311) (lf 981901273039798324) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117024664621465828) (lf 9002857878166480322602) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881))) (node (node (node (lf 1269899) (lf 10939293748) (lf 1269899) (lf 1269899)) (node (lf 59927477723179) (lf 119852807815192) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953375891) (lf 12818907144) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 134154512400466) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670533) (lf 123156241842228) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987412517) (lf 9297933724652820332584) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555816989) (lf 8560036922513145774088) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245757)) (node (node (lf 221199) (lf 1080949679992307728) (lf 221199) (lf 221199)) (node (lf 8389107771) (lf 9298167914032467279916) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 91270471270436) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 127005875314855) (lf 1135024762163740688) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315628107) (lf 1135039055815114804) (lf 7315628107) (lf 7315628107)) (node (lf 8389501035) (lf 909830483788398640) (lf 8389501035) (lf 8389501035)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 8486322024707362447522) (lf 1135030259721961488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1495254456089575498) (lf 8265096208204882935862) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 8389500973) (lf 1098981670956531760) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 107213926793232) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 954876376337989656) (lf 103915460059301) (lf 103915460059301)) (node (lf 8929206032956583854226) (lf 860290892853379092) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 16375513196) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954848892909928580) (lf 138549404860468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557072917) (lf 8855220874082240544808) (lf 3557072917) (lf 3557072917)) (node (lf 68725718605853) (lf 846751500763267080) (lf 68725718605853) (lf 68725718605853)) (lf 139104664395965)) (node (node (lf 1319063) (lf 92363808899088) (lf 1319063) (lf 1319063)) (node (lf 4094074909) (lf 837765192095268910) (lf 4094074909) (lf 4094074909)) (node (lf 1990851) (lf 7674611236765148987428) (lf 1990851) (lf 1990851)) (lf 3391773))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 819747494782369816) (lf 57727649128485) (lf 57727649128485)) (node (lf 8191291231262545068174) (lf 1135023662652096584) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855513644349823500462) (lf 120953527566384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 107213658325016) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 756690502795198492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 12818677808) (lf 16443416725) (lf 16443416725)) (lf 16577781975)) (node (node (lf 1946378259) (lf 113260637044808) (lf 1946378259) (lf 1946378259)) (node (lf 1107989974220161190) (lf 1116985074618269736) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103322218709) (lf 127552476479496) (lf 139103322218709) (lf 139103322218709)) (lf 2105595)) (node (node (lf 6509830169) (lf 1116987273641295888) (lf 6509830169) (lf 6509830169)) (node (lf 1564859) (lf 9298239972726016966702) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 846766897147379748) (lf 7047274535) (lf 7047274535)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 127554691580040) (lf 95662343831576) (lf 127554691580040) (lf 127554691580040)) (node (lf 7583965257) (lf 9150548944137946316878) (lf 7583965257) (lf 7583965257)) (node (lf 1990771) (lf 114361826410556) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 89620667072540) (lf 1812111379) (lf 1812111379)) (node (lf 3288670225) (lf 954848888547082268) (lf 3288670225) (lf 3288670225)) (node (lf 16711950551) (lf 14966980688) (lf 16711950551) (lf 16711950551)) (lf 8389615707)) (node (node (lf 33537051025429) (lf 1008926174237950042) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120606745) (lf 7822203208151649861676) (lf 8120606745) (lf 8120606745)) (node (lf 1827031) (lf 9932505108) (lf 1827031) (lf 1827031)) (lf 1056893)) (node (node (lf 55528357437477) (lf 113254932578320) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 116553870278708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 1044926379994775590) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326259))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 954863182198259736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16107962577) (lf 9150593984532266614870) (lf 16107962577) (lf 16107962577)) (node (lf 2007157) (lf 134153707094086) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496389) (lf 107214061076526) (lf 15944596496389) (lf 15944596496389)) (node (lf 1089971177395601554) (lf 8265096193911231774748) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 9002677715489687502856) (lf 138003407855819) (lf 138003407855819)) (lf 70926889558125)) (node (node (lf 14832378013) (lf 119852807421968) (lf 14832378013) (lf 14832378013)) (node (lf 138001260109979) (lf 9150404810258172526636) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 114359142055956) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 30239724216359) (lf 138546787188752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1008923970718318644) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449384) (lf 8117504234619358806058) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 783712100156669976) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 954865381221662778) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 14093533232) (lf 7584210991) (lf 7584210991))) (node (node (lf 11611119749) (lf 100066497314832) (lf 11611119749) (lf 11611119749)) (node (lf 103365704237220) (lf 981901273039798296) (lf 103365704237220) (lf 103365704237220)) (node (lf 51132995624981) (lf 12819136548) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863572) (lf 1098992666073202768) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12282159251) (lf 927848737836482614) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299813) (lf 954855485616848936) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 990866690986606600) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609606779068)) (node (node (lf 1269903) (lf 1080956277062172688) (lf 1269903) (lf 1269903)) (node (lf 8389107741) (lf 981880382318608430) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 936838887815643172) (lf 7315726437) (lf 7315726437)) (lf 3359007))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 1080956277062172696) (lf 3288670217) (lf 3288670217)) (node (lf 1712209) (lf 1135024762163740744) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 7674692309255023198258) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 927837190347636870) (lf 107214061027352) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959233624260750) (lf 8043537106642709839900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 12819333180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2039929)) (node (node (lf 6107389979) (lf 123156241842248) (lf 6107389979) (lf 6107389979)) (node (lf 450613) (lf 8265096200508301541416) (lf 450613) (lf 450613)) (node (lf 1135030266232520916) (lf 738671705970737172) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2056439)) (node (node (lf 15100813469) (lf 837765192095219728) (lf 15100813469) (lf 15100813469)) (node (lf 1056829) (lf 1008906378532012084) (lf 1056829) (lf 1056829)) (node (lf 16577798375) (lf 114360215797796) (lf 16577798375) (lf 16577798375)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 58827026571307) (lf 1135002771930857496) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965201) (lf 9150593980134220103758) (lf 7583965201) (lf 7583965201)) (node (lf 8255332403) (lf 12617351228) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 92369915904040) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 1116978477548339228) (lf 1466419) (lf 1466419)) (node (lf 16644751572) (lf 14764728412) (lf 16644751572) (lf 16644751572)) (lf 16980599027)) (node (node (lf 10478164982626875818004) (lf 1135030262339436640) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 33539064487979) (lf 9297942734051098345516) (lf 33539064487979) (lf 33539064487979)) (node (lf 12986944728738600452128) (lf 81371108605972) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1056881)) (node (node (lf 88255274414891845003001860) (lf 131948911951888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151111) (lf 136347495497780) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 127554489745446) (lf 136905372803303) (lf 136905372803303)) (lf 3277117))) (node (node (node (lf 92368171745412) (lf 3441021) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913991695749628042) (lf 1116992771199516696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 9150666044325327929434) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 115462680232016) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 102265520603188) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187621) (lf 9298167905236374257692) (lf 3557187621) (lf 3557187621)) (node (lf 8191345281055680184474) (lf 6567779555349635563528) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68726792364093)) (node (node (lf 121508719730837) (lf 138546786795536) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 9297996777246626889772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 9932996628) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 88859811120685952419553314) (lf 963886874261880848) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 1080983764853276724) (lf 120410416439435) (lf 120410416439435)) (node (lf 7181262891) (lf 846774590507466800) (lf 7181262891) (lf 7181262891)) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 927827290380009496) (lf 3288670247) (lf 3288670247)) (node (lf 114912858300559) (lf 8855446063959214129210) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 16375513136) (lf 16175194343) (lf 16175194343))) (node (node (lf 11544002698) (lf 13086818320) (lf 11544002698) (lf 11544002698)) (node (lf 25841409253391) (lf 1135023662652096536) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287651155091476) (lf 105014769352746) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 2023543)) (node (node (lf 14429905047) (lf 1008913531129298998) (lf 14429905047) (lf 14429905047)) (node (lf 3691405351) (lf 1116985074618105896) (lf 3691405351) (lf 3691405351)) (node (lf 8389369885) (lf 9002812823478508863496) (lf 8389369885) (lf 8389369885)) (lf 1056879)) (node (node (lf 1564815) (lf 94561490010128) (lf 1564815) (lf 1564815)) (node (lf 139100906021037) (lf 1135002771930906670) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315693605) (lf 1098968476816900132) (lf 7315693605) (lf 7315693605)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 94561490010136) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465169) (lf 1080987063388209224) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074449) (lf 114361155321906) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035244966473436872712) (lf 10939334680) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 62125695688745) (lf 6862963500321660567580) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134423) (lf 1098983325056270396) (lf 14430134423) (lf 14430134423)) (lf 16712130805)) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 450601) (lf 8855446054063609479208) (lf 450601) (lf 450601)) (node (lf 1135030266232471708) (lf 7674584206371291693076) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2023615)) (node (node (lf 319523) (lf 963865983540641808) (lf 319523) (lf 319523)) (node (lf 680003) (lf 102259413696564) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015)) (lf 3359023))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 113254932578328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 8265123246295321624660) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 9002947960054632546364) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 1008898686447255592) (lf 14161191059) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 9297996768450533867548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 884831) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846315739)) (node (node (lf 10478164998020239958036) (lf 95660598820880) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11584825526706189451290) (lf 927836086473228332) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305041) (lf 7674647256766074994708) (lf 15101305041) (lf 15101305041)) (lf 17249050849)) (node (node (lf 125905424130181) (lf 1116992771199516688) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035941177349128326) (lf 1008919572671742004) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506789388457) (lf 990885382684278826) (lf 132506789388457) (lf 132506789388457)) (lf 3440961))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (node (lf 59926672416811) (lf 113254932742168) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410953392339) (lf 1564767) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389300) (lf 134154378182736) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371454885892) (lf 117658683621428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 8264916056523206393896) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810525) (lf 9002749773083725561864) (lf 1810525) (lf 1810525)) (lf 114852565098911132447113276)) (node (node (lf 270351) (lf 85766739034128) (lf 270351) (lf 270351)) (node (lf 4094124085) (lf 8043735273822407524396) (lf 4094124085) (lf 4094124085)) (node (lf 1876131) (lf 990873289130475540) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 96218610196615) (lf 1008923970718318608) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 1117015860944044084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250155) (lf 1098976173398310960) (lf 16846250155) (lf 16846250155)) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 1080949679992307736) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 1080977167783411784) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 114356457701424) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 131952334995472) (lf 3154255887) (lf 3154255887)) (node (lf 11142328842871013425166) (lf 1117015860944044056) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134705007206611) (lf 1564720) (lf 134705007206611) (lf 134705007206611)) (lf 16712130775)) (node (node (lf 1677893641) (lf 927848738104918074) (lf 1677893641) (lf 1677893641)) (node (lf 100617327796375) (lf 9150404808059149271080) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890977949) (lf 111059801817096) (lf 123709890977949) (lf 123709890977949)) (lf 1007711)) (node (node (lf 270365) (lf 927836086473162768) (lf 270365) (lf 270365)) (node (lf 138551150198956) (lf 8855392014166615818286) (lf 138551150198956) (lf 138551150198956)) (node (lf 16443547813) (lf 9002812838871671652388) (lf 16443547813) (lf 16443547813)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 92919873962120) (lf 1080958476085461016) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192783) (lf 8265096221399022469198) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957392) (lf 8117504239017405317170) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 82209907429036952849072136) (lf 123158389325848) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3288703017) (lf 819740897712701468) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164807) (lf 13556768842) (lf 135804116164807) (lf 135804116164807)) (lf 16712114409)) (node (node (lf 14698111115) (lf 981902379597906006) (lf 14698111115) (lf 14698111115)) (node (lf 434217) (lf 9298239969427482083368) (lf 434217) (lf 434217)) (node (lf 778327) (lf 93468420816916) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 1368227) (lf 1135002771930857488) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 801731996492890150) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162419))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431499) (lf 131948911951896) (lf 102815948431499) (lf 102815948431499)) (node (lf 15034097870) (lf 8265123247394833252438) (lf 15034097870) (lf 15034097870)) (node (lf 16846315731) (lf 114362497499206) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 107213926858796) (lf 14161240211) (lf 14161240211)) (node (lf 133602945163411) (lf 1080949679992668188) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 6051198663690790535176) (lf 121510733439131) (lf 121510733439131)) (lf 16846119099)) (node (node (lf 14832345243) (lf 4832034832) (lf 14832345243) (lf 14832345243)) (node (lf 103916399583387) (lf 1080958476085526572) (lf 103916399583387) (lf 103916399583387)) (node (lf 17248821457) (lf 846758101054357524) (lf 17248821457) (lf 17248821457)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 119852807815184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 1008922871206674484) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063144) (lf 108863060230186) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3547567))) (node (node (node (lf 1400971) (lf 10938941456) (lf 1400971) (lf 1400971)) (node (lf 59926672416805) (lf 123151745351704) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605092909203) (lf 9127583752) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 14764834908) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85771907383428) (lf 131952334995508) (lf 85771907383428) (lf 85771907383428)) (node (lf 64324987412501) (lf 783718697629237288) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 765686706665242632) (lf 68725718605909) (lf 68725718605909)) (lf 139105067049149)) (node (node (lf 778267) (lf 1134992876326060048) (lf 778267) (lf 778267)) (node (lf 33539064504349) (lf 9150666019036560490540) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3326229)) (node (node (lf 127004935774343) (lf 1008926169741606928) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315628113) (lf 1135043453861691444) (lf 7315628113) (lf 7315628113)) (node (lf 7584194661) (lf 936852081955274800) (lf 7584194661) (lf 7584194661)) (lf 3408207))))) (node (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1117024657037197328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 182526178721872) (lf 9150539923744552026166) (lf 182526178721872) (lf 182526178721872)) (node (lf 110016824881924623630630956) (lf 13288128560) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 107214061027344) (lf 13624369291) (lf 13624369291)) (node (lf 11611234469) (lf 981897974504865816) (lf 11611234469) (lf 11611234469)) (node (lf 8929206034056095482002) (lf 12819005460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 9002947965552190685254) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 116558702747780) (lf 138546787147828) (lf 116558702747780) (lf 116558702747780)) (node (lf 7852171301) (lf 819747494782468136) (lf 7852171301) (lf 7852171301)) (node (lf 6510321749) (lf 9127198728) (lf 6510321749) (lf 6510321749)) (lf 1153060609606975708)) (node (node (lf 1319055) (lf 927833887449874448) (lf 1319055) (lf 1319055)) (node (lf 8389107765) (lf 95662343880750) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 801730896981262372) (lf 1990819) (lf 1990819)) (lf 3473693))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 92363808899096) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092566125297806) (lf 981902372551442504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 1098999263142838320) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 94568939094040) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 6862945485923151052828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 134153237332016) (lf 134705007206549) (lf 134705007206549)) (lf 16577781943)) (node (node (lf 3959660571) (lf 113262784528456) (lf 3959660571) (lf 3959660571)) (node (lf 1107989974220161174) (lf 1134999473396187176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890928797) (lf 9127690248) (lf 123709890928797) (lf 123709890928797)) (lf 2105591)) (node (node (lf 270353) (lf 1135001672419213328) (lf 270353) (lf 270353)) (node (lf 1564855) (lf 100060390408244) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 9002857874867945439268) (lf 7986798663) (lf 7986798663)) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 127554691563656) (lf 954858784151683096) (lf 127554691563656) (lf 127554691563656)) (node (lf 5436416017) (lf 9298122896727891165262) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 115461338054716) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 3422724115) (lf 3422724115)) (node (lf 7583703081) (lf 981870486713958428) (lf 7583703081) (lf 7583703081)) (node (lf 16711950549) (lf 14094426194) (lf 16711950549) (lf 16711950549)) (lf 8389615675)) (node (node (lf 33537319477269) (lf 1080987063388209187) (lf 33537319477269) (lf 33537319477269)) (node (lf 335897) (lf 8264925065921484406828) (lf 335897) (lf 335897)) (node (lf 1827023) (lf 936830091722620948) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 88253503491431971867082756) (lf 116553870114832) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 119852807815220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820840) (lf 91266713255974) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359035))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 92368171745412) (lf 92368171745412)) (node (lf 8633913991695816810658) (lf 981884780365135896) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 9298167937122211463254) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 114362765934666) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 29139004497941) (lf 107214061240366) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089973376418857106) (lf 8855392004271011168284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 6125057697579801018376) (lf 120410684874907) (lf 120410684874907)) (lf 68727329366109)) (node (node (lf 121508719763613) (lf 123151744958480) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001260044443) (lf 7822257251347178405932) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 115458653700116) (lf 942183) (lf 942183)) (lf 3211529)) (node (node (lf 56628003282983) (lf 954876376337989648) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107553867) (lf 1080981565829988404) (lf 6107553867) (lf 6107553867)) (node (lf 1925227) (lf 936842188229836842) (lf 1925227) (lf 1925227)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 85765396856856) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 1135009369000837178) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 14764703792) (lf 7449927727) (lf 7449927727))) (node (node (lf 94568470102148) (lf 107214597963792) (lf 94568470102148) (lf 94568470102148)) (node (lf 1433647) (lf 1008922871206674456) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 11006631972) (lf 64327135158293) (lf 64327135158293)) (lf 1117027414004498644)) (node (node (lf 14429642899) (lf 963877534855512118) (lf 14429642899) (lf 14429642899)) (node (lf 64325524299797) (lf 963862685005807656) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369941) (lf 1044909887320358920) (lf 8389369941) (lf 8389369941)) (lf 1139548161054572732)) (node (node (lf 1564827) (lf 1116985074618007568) (lf 1564827) (lf 1564827)) (node (lf 68723570810909) (lf 1008901980485484590) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 990882084149395492) (lf 7852597349) (lf 7852597349)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 7046832169) (lf 1116985074618007576) (lf 7046832169) (lf 7046832169)) (node (lf 5436465225) (lf 1008926169741606984) (lf 5436465225) (lf 5436465225)) (node (lf 62129454063665) (lf 8560136024794692288562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854089) (lf 10939170840) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 8264898035527627112476) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856248573974) (lf 12617244732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8121131113)) (node (node (lf 10537361555) (lf 123158389325896) (lf 10537361555) (lf 10537361555)) (node (lf 3691421737) (lf 8855392010868080934952) (lf 3691421737) (lf 3691421737)) (node (lf 1008927827197329564) (lf 6567779561946705330196) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2056431)) (node (node (lf 15033704604) (lf 95662343831568) (lf 15033704604) (lf 15033704604)) (node (lf 1441222253529661472) (lf 1080963973643681844) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15638257863) (lf 115459727441956) (lf 15638257863) (lf 15638257863)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 58827831894059) (lf 100059182432280) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 9298167932724164952142) (lf 62128917192777) (lf 62128917192777)) (node (lf 7718199347) (lf 134153036005436) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 107213658423336) (lf 10134659219) (lf 10134659219)) (node (lf 32439284441139) (lf 1134992876326256668) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644833494) (lf 15570821224) (lf 16644833494) (lf 16644833494)) (lf 16980599019)) (node (node (lf 85837127663781805736280084) (lf 85763786211344) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064422427) (lf 819749693805723692) (lf 33539064422427) (lf 33539064422427)) (node (lf 12987084341976450695200) (lf 1098959680723877908) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056865)) (node (node (lf 88255274414894044026257412) (lf 136347495333904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127007486173319) (lf 138546787188788) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404841) (lf 846770192460939306) (lf 132506789404841) (lf 132506789404841)) (lf 3350935))) (node (node (node (lf 11275411590) (lf 3473789) (lf 11275411590) (lf 11275411590)) (node (lf 1417261) (lf 1135007169977434136) (lf 1417261) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 9298240000213807661152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867061) (lf 120960238452816) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83417800140907063963435012) (lf 10939334708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187605) (lf 9298239962830412316700) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675162) (lf 90169080578056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658419804)) (node (node (lf 14832607389) (lf 756690501989793808) (lf 14832607389) (lf 14832607389)) (node (lf 9224227824150619963546) (lf 927836086473392172) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 134150351650836) (lf 1925349) (lf 1925349)) (lf 3440913)) (node (node (lf 88859811084653856798556166) (lf 1080980466318344208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 1117012562409111604) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943819) (lf 11945787440) (lf 16040943819) (lf 16040943819)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 954848888546885656) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967751) (lf 9298239979323086733370) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 936859778536783920) (lf 16175194319) (lf 16175194319))) (node (node (lf 94568470102148) (lf 113260637044752) (lf 94568470102148) (lf 94568470102148)) (node (lf 61026049810471) (lf 1008923970718318616) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832804051) (lf 12819185706) (lf 14832804051) (lf 14832804051)) (lf 8121147479)) (node (node (lf 963870385950048390) (lf 1080963977066709046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691405335) (lf 1134999473396023336) (lf 3691405335) (lf 3691405335)) (node (lf 105181121531399715726983196) (lf 103363220307976) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1056863)) (node (node (lf 8191210140627507527822) (lf 819749693805658128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 6863008546213539004462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 6936777502612443775012) (lf 7852564517) (lf 7852564517)) (lf 3178789))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 819749693805658136) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 1135030259721961544) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419314385) (lf 115460666966066) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10035389081661512728584) (lf 13086818328) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3288719377) (lf 783712100559470620) (lf 3288719377) (lf 3288719377)) (node (lf 16577650887) (lf 13289119814) (lf 16577650887) (lf 16577650887)) (lf 16712130793)) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 450585) (lf 9150593959243499175976) (lf 450585) (lf 450585)) (node (lf 1826911) (lf 738671709997269012) (lf 1826911) (lf 1826911)) (lf 1958111)) (node (node (lf 352291) (lf 1008901980485435408) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 954865381221548084) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 936838889694953508) (lf 16577781959) (lf 16577781959)) (lf 3408175))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 116553870114840) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901350691461298454544) (lf 9150566961834990714964) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443662515) (lf 1044938474891575356) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 927827290380369948) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 1826924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846315707)) (node (node (lf 10537361557) (lf 3489857552) (lf 10537361557) (lf 10537361557)) (node (lf 11585104750433446281242) (lf 954857684640104492) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 17248821469) (lf 9002812830075578630164) (lf 17248821469) (lf 17248821469)) (lf 17249018097)) (node (node (lf 125905692565637) (lf 954865381221548048) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035945575395639430) (lf 1080977167783411764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 93465736511530) (lf 136904835899561) (lf 136904835899561)) (lf 3473729))) (node (node (node (lf 5033517067) (lf 3383707) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898341) (lf 116553870278680) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361361107) (lf 115461539487826) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434528969722038816768052) (lf 120960372670546) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371656237060) (lf 117660831105076) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64325524299827) (lf 8855211866882985787432) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555817045) (lf 747672308155727880) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792886373586534460)) (node (node (lf 778273) (lf 954848888546885648) (lf 778273) (lf 778273)) (node (lf 4094124077) (lf 8855392013067104190508) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 747687701318516772) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 127005338443943) (lf 1080981565829988368) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 1135030259721961524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 12616958000) (lf 15772246187) (lf 15772246187)) (lf 3457357)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 774711497837576216) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 963886874261880904) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 1098992666072973360) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 136350381572112) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 1117024657037197336) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 778288) (lf 121510330785941) (lf 121510330785941)) (lf 16712130743)) (node (node (lf 2214797321) (lf 1008908582051905594) (lf 2214797321) (lf 2214797321)) (node (lf 135801968418983) (lf 837761894499958824) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766869) (lf 114358336749576) (lf 139103053766869) (lf 139103053766869)) (lf 974959)) (node (node (lf 6509830173) (lf 954857684640038928) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198940) (lf 8855401021365870575662) (lf 138551150198940) (lf 138551150198940)) (node (lf 134155989721252) (lf 103365099356196) (lf 134155989721252) (lf 134155989721252)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580068) (lf 1116987273641295896) (lf 127554691580068) (lf 127554691580068)) (node (lf 53331750412305) (lf 8043744299713359953998) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 9002947954557074407474) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10035389090458612408328) (lf 131952334995480) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 3288702993) (lf 837755296490618908) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 14966931530) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018089)) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 14698373275) (lf 14698373275)) (node (lf 434201) (lf 783720896652492844) (lf 434201) (lf 434201)) (node (lf 778319) (lf 765693307761541140) (lf 778319) (lf 778319)) (lf 8658067577)) (node (node (lf 1400995) (lf 100059182432272) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 1116994970222805044) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 846767993437683750) (lf 1908841) (lf 1908841)) (lf 3195187))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 136347495333912) (lf 129205167038635) (lf 129205167038635)) (node (lf 16107839694) (lf 8855419057754612645974) (lf 16107839694) (lf 16107839694)) (node (lf 16846315699) (lf 120959567364166) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 837764099630121004) (lf 14161436819) (lf 14161436819)) (node (lf 133603213598867) (lf 7822347314543632957468) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 666607514862911496) (lf 138003542139083) (lf 138003542139083)) (lf 9298289549712696230074)) (node (node (lf 10805813397) (lf 113254932348944) (lf 10805813397) (lf 10805813397)) (node (lf 138001394393259) (lf 1116987273641361452) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101206689) (lf 9002857866071852417044) (lf 15101206689) (lf 15101206689)) (lf 3187075)) (node (node (lf 1026913085091496068) (lf 123151745351696) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259986953) (lf 1080980466318344244) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461608) (lf 114360618450986) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162439))) (node (node (node (lf 1663115) (lf 13086425104) (lf 1663115) (lf 1663115)) (node (lf 59927477755949) (lf 131948912115736) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056162730178) (lf 891817738707189768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 134155183489116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848892909928580) (lf 131954482479156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074917) (lf 783718698971414568) (lf 4094074917) (lf 4094074917)) (node (lf 51133398294557) (lf 93467615510536) (lf 51133398294557) (lf 51133398294557)) (lf 141304224719069)) (node (node (lf 188431) (lf 774711497837576208) (lf 188431) (lf 188431)) (node (lf 68723570860085) (lf 9298239971626505338924) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 765702099828031524) (lf 1990891) (lf 1990891)) (lf 3408153)) (node (node (lf 100617059360903) (lf 1080983764853276688) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495254456089575498) (lf 981884780365283382) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 8389533805) (lf 990895278289027120) (lf 8389533805) (lf 8389533805)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p26264 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14e42a5454d8a7215327b5c3a51ed5041e2a181069eb308d47ac4f578e5e3d5a7adc1bf1eb53d3e1d28f4e9e5306ec79441d98376076278fc1a91e3d3cce2f68f329e130ee47844f0b87723c2a787c6611e1d3bde1dc8ef6820306ec0804f0187723c020edc3a903b53aa62918ea8854f0ea415342ad87520ab20efc1bb03bd10ae2a3842a84cb06fc1324269837e09a2133c1bf04cd13ae2a184ea87ef0ee41fb43f187720fc21f7c3b907dd1a4e0e08692884b151c21244238a8e108a214c54708510c961d3832486530e9c194432b874e0caa23fc3bb08fd0dc61d2837086d70e941b54369874a0da2104c1bd041108160de8204841706f4105426b837e09aa170c1c105c10b960e082e4890f0eec243448187761202101c1bd04050f5e1db83d6897f151425f4323874e0c8a193c3a7064d0ba60e082e885c7070417142e783820b9a136c1bf04d90f661db83d887ab0edc1ea43d1876e0f421e9c3b707a50fce1dc83f287eb0ee41fa448587761212279c54309e513be2a184ee89db150c27644f18a8613c2751c3b91d4515862a085609ee30edc7b84f5587763d527a0c1bf1e813c4e2ce8f129dcf07047734ecb874e3b2a3c0c8610f010aa610182090b6a0aa27c1c0d502091e3e3c781809f0315e43454f7f84962efa40ec83910393df602681969ef7186431d4f7984ae0da27bbc4a300e13dd63bd885a9ee701347a582068b7316e42d886c085471cec15181969ee301542dd83d89e97029c051802696333d2c513833716313d2e1a38f4a89070eec2414f6f833a0de4093814e9edb123c73b478b8fba1e2a7aec1ab1eb93dae369836a9ed336bc699848d1b61154e29c85529ecf16c42f04f658c2a184c2c44f63825e009a7b0c34906960ce45124b1d8e4e1cb438344838cc2120a536cb1d14d93d7e3a987088907037c2414f5d8a721d3c2a78ef1075d3d6e1dc85f70b110db61d2836c9eb300d40248066963b0d1c19b8b1c94db29b419a8a2e9eaf1ca43864f558a86151423f4f538b7216d439d4f5184ae0daa16ac1b905a93d3e369836c9dd71d4c7754f4d8776120a7a5c33514c51da641687689e9300cc0364f47876e16bc1ea47ed837a16c410247b58c661fb43da4f45813a0a721b7c3a506dd3d0e1d286d306dd3d062fb808904d53cfe294846485570ea415541e1837616740f04f3d854e3cee310861d0b113ce65b48f39066e0d2c5d84f3996d2297c19c8a4e9e6f00ec07e4f35874a194c32b836a9e6706dc03b82549e6306ec1458f289e5f16743454f2d819200bc188848f1d8e3cae76180f28ef720b43bd41d980720762794c03903c13c9e38284a10d191df63e7877c9d4b16ec7524f2588aa06a404e8771906a21443b880ba9e47183415d809d05353c861c583ae9e3f14e43a584550aa13c760458711009a009a76dc593005a3b6a78dc28b1bed3c662cd8db28eef1ef43bb4f1783ba1d4439d4f1580ee094a3dec8650f793c4e0dd803b03bd3c4678885970b2a3a12788cdb30b2636d2787c0df090d02662cd80989e1b0edc02780ab07b10b760138eab05ba0c9a785c07f07e13c2609a813107e13c1e43b87b49e0b14e42a8814d1e0720c43c2c86b0f09077636786cd0b1102660dd81dc812b02540078098840f06f41034f0180fe0fca752c1bd1d493bfe2f983f307de008436a85889dfb05ec05d4efb8da2148c3864ef98252135a15ac60d056a18ca213c5470156109a77bc07f07e93bd62918ef387321c3a778c7d9106f20e441b4eef8d9604b41ab4eed874a1b6c775c6130e753ba62a183a50dba1cea773c66101be0b92772c6510b121a6c3474ee38b220732770c1cb1dbf018c3b3c79910ce1d9a76ec6190c7d3b6e0d9830d0502073a76cc6d30e753b5e3a987069dab08ac0e54ed38dce124433c484990be2122768c163011d3b3e1868ecd8dd219e2765c6a9022a0c9a764c48f019203d2763c5970622073a762c0f51d871e743bcc84b0ef13b0635986b90e753afe30b863e83b7186415541078da213ba080c59b03b501c60838011020101be038800d00dd3af62ed8ebb8d6e3ae635f873a9d270ee47494643901e03f231ec63d0e52190a749c5f701120fca407c0d1019e065a3d1c5cb101e1e8a213c623084d21361d482a8908b151c311842a8e23055c0af808b032e033c422470f8e1e1c943884845837a0244013815702be3a4a3f3ce0f07f638223d5c547084d1d963b287aa8f531ea441687e68fdb21dc42647df90ca1fb23afc75f0fbd203e43288428fef21443fb47ad90ca1eb23b1c763101d1f862d183c48ec31d8442247c18ec61f023dfc7610fc11e963d288670f7d3ade43387a4854b0ea41524eb590ca1e8a759c1bb03c13ac641a8eaf90a21dc2756c10f0226009a755c111021a009a754c6d1026a13ba753c09d056e02f2202c60508093a9602a82088d27034c172468d8d2615c43464b6b86820cb419e8b1c96d30d04196833f14d913de1c1837516d22dac27b8b669d4704c409a83f4839706cc0e54e9f9d463a7c6d382ed1c653a8e18182eb05fe3672750c30305fe365274fc2f1060e365a74ec0d3004e161417349ad85720b2c4d64e9b9d2e27a474ccc35089627824f4c443088e10bc4f448c3867e0d044614e97888a11242198c1a9d2b0134749c051032d3a4601b81049d1f09ec13f82811afd) (q (ReplayFast.packedGroup 6 0xa160d38fdb0f0e11645ec809f0ff20a1438a874517fa0e645af82bf01761dac3fd840d10470f941f38bef0da23f02142c3731fb611645ec809f1ff62d7c7c38bcd1206240441182b71726186479c81f31ffe0a9c35386a3050a096c2c485d5047d208e0d38823075d3fee0d382bf1f513f9635481f30655208e3ec8773013e069c7f280bc8ff33f6c22c8bd9034e1e1c1b984f50a5214745fe8bef0e8a0f9c3fc83af057e2d7c1c98bbf025a135c41187f708011fe61f387d90ff210027d3c9cf17ea3e9c15f8b5f1fb60adc5c986191f0e240c4808f3903e63ffc15387270d4e1a8c12d8ffb1ef5400e76e90018e4e3ce47ffc1f30652064c0ed4fa786e63e9a7edcbf91f76273c5fc82cb14be3f6c0d3837317f23eac3ec8773017d3ff602d80bc9ff717542c448738da621ca7f6c2a5055618741354873881a0f941f38bef0a3621ca3c3c78701293f6602d80bf1e3b3ac42a94f039e0e1daa3c3c9cf1e3a3fb43a98fc31e062fd42a08f1d1fda1d4c566819d072a2efc7c38373120624047fd82b717260ea430c8edd1ef617542e781dd0e761e1c27a85110a061c1c5f08bef0ca2162412d884d054e06340f9810708ea1aaa3c3c12702a21e1c7578fd914bd135e36583e709ad3fee7f68f1d0ea63c0c5fa8ffb159a0e545df8127033a0dcc7d480bb0e2e1dac3b6875d0f0a052c08c8a5e9ff7027c04e8bd91726116476e4f0388963c741ca8bbf159a142c7814ff984b617e2781c74f159a049c0ce83731e0615427fbcf3903e60a9415582590e663fd675583289fe71f647f8c78902a13fbe050840e9fdb2fe41b989cf1fda114c5e64fed959a0b2c7d787d90ee6067452f8fdb017d3e3e1658faf0fb21dcc0ce8f8f179a3f9602d8a5e9e3b3c741d14fc58dba13ca78ecfc517f22b345fe8f1d17ea1d0c0cf8f8706e6273c1cf844b1fd23f92286c1270a1a067c7814fc5959a2ff478e8fc517e93f9e22a82cb1f413f162868743033e0dcc22485ff0aa220c441a884110961bcc38d86310596273a7cfc60b1f3d3c761d18f1d0eb62b345fe8fc506e60e7c3a2819d139e3f9c7f48feb9dba2e4a7f4c2b7013a3ea27f3cacd1f0e273c0ce874506e611645ec809f1f520adc7f2cb930c323f8e12b8fe1854e3f7e0f98f389fbb00dc0484fa9875e3ea405d42df8dae04dc16f83709fb7016c5e64fd988b22f345ec805b013e02da7ebc25710993c765fc8bfd0bfe1d0456685151f8a0dcc4e782cb1f5e3f5c3e9871b1e393f5e7d787db0c6121ce09f84f08f171e2c4394fd5888e2f327e2cfbb1f8a2fe27e9c12d0d960d627a8cf5101753f462218bcc9f9f0b144e74fcd8092081a79ecf3d0aa13bf677e81509f9716c41034fc99f520eba7e3c1ad0a5215827e2c75b1f8710b45e6842f1d7e2f627e0c13509e13efe2dd83d69f7b1b1426b4fbb888a2f327dcc60b17b13ede09f86dd09e13ed6074814e9f6709244264fb1833e15427d7c19d1f553eb67d287d9106e154a7d5c74d075d3ea63b987d89f4f2f340d5874f075e1f6441b84430aa53e963a783ae9f4700d40ef4f039e0605427d0c74f075e3bc42a84f9f813e10327cec5990bc13e6e42586329f3301fc04b48558c160efc20747db8fb621527cbc0351e093e561f38e089f273bfc0354f9188d213527c7c42d017d3e3641b88529f171dd405e4f898ff61daa7c3cb15068e297a7c2c61910993de6311884c9ee70a2c0ec4f61817a1dd43194f519d5e1e1a79ec6f3108220c2796ceb101793c7642086f29e2b00ec782c59b03bd3bfe0228047032d3be60c087229dd702ec31887758eea2152771c01700cd3b4e30b86408a9f1d0c286854e9da318641534ecf81be19841734ec7801a00640824ea7806e3c72151c3a905450b761d382dc855306f41544e9d87523cf2536c19f1e0921e60de8f7290ef164c76948758b2e3b3a435c1c11d3921a61d28f7890cf1b3c775486587523d42430cf6114d9217e0d98f2c90b317b478a48518a763be23f0c3b10fc1213e0178ec6907306cc771482d80623b42412c3b91dfd0b4e0dc82d2838f06cc0e34251836e094212ac1b704a9094e0db825287d30ecc1f447dd834e3a9a2a8c5390aa10f061d883c0878f0ec41e341f1836a07c20f6c1b503d907be0da81ee839b06cc0e641c9836607220e7c1b3039d0b5e0dc82d688df0ed423743c387620f0a1e2c3b107890f261d883c888d70ed42354473876a11ca236c3b508d9135e29d84d6881b14fc206478d8fba1e323edc7dd0fb51dd63ee8774830320e40c04819907220623c4c8390f111fe641c87f8900320e440047cf907220923b9c8390ee51e863e787a08f8b1f3c3e24829905a20a2408c82d1021212e428884e8f7321443dc481590c220523f5c8610fd521064358868904321ac41047f590d61fd23e4c86b0f911ece43587b2907b21dc41e475d90ee1d7240fc877103d206e43b881a8ff721dc3fd47c790ee1f1a41fc84b10b11f3642587cc900f217c40347ef90be1fba402c867100920ee432883a80172194005480990ca2022391c8790e4520f643a87228ad720f42b5483b907615aa3cac8410ad51e4e41f856a83031e4c0c047918f2206023c6c79503011d763c6818080171d7400544d58a761352256c53d095912be29e84ae881714fc205440f8a7e103a238c3b508e1153e29c854e8a97) (ReplayFast.packedGroup 6 0x2efa5e6c1f305562efe0c98328976304ac1ab4b9381563de24e7c05703c616fc122416d939e2fe45c98bf50eb63f0c0b64b939fa205b25afc7310e191e1e0d68786962b203c0814a5f80663bfc01349cf9f7605b2481c1ab1f412406069810290e715bc2bf868e8e2b097438a486b9fe60eba434c09f01752106305809f1dd505b64e788411f9e0b2c15b8b1517f22e4c0b69002862f17fc18b484182da382a411c7551f8d20863a98edc8ffb1cbc7eb47d383fe1c5616c8026826304bc09880268e233abc3c8465b90421ff22e1c5c300ba3d82205c1331e850ad609780f902e10a0e393872d0e1905b615a89cf02da240c4808283081615040d682c505960afc15b8b1517f22d7c5c98555011a022c420865b031a064c0538f4b02e221ac07c8f391fca133232dc08b011a0ea40ed871103ea3d8c0b8440b856a273c14182bf16be0b1458a82b717260234481890108ba02ac7fb4405a0023dea141c9cf034e0ad432d854110d22d7c141875b08b22f345ec809f01761dac3b68f070ff61fd420287d317fa21cc5c983a90c32208c205840d077e1c545f48ffb06ee3ce45df86a91db121ce3088feb10e63dfa3e9c74507163fea202c4f50a3a14a45f78bfd07ce1012141c86916be05b432d82b5035a273c0d38bf91faa1d34650860114be2ec45fe875505060ddc5df81331e9e1b4c0b880d30e1600dc3d9c4a502050a0e0d383af1f521f4c04f87b317b20a0c3118fb299471d546514ca197f22d7c0b6852917fa18045d8c38b1c0521a60b6865b056a06b44e781a7120624045d8875b08b22f345ec809f011a02ec3b587fb19423ee45c98841177e21a45fe8f8f1df62c545f78f0b00ba0f9c0378d0890d31d141bd8fa8908304cc434884102e2034c7a54fb9835a05b43089009081a2fbc1f2813509da05c47cac0d50936040a650cbd90a3a2fbc7858f949763196c15a81ad0a82273c0d38bf91faa32845fe87550a52273c6508bfd034e05b43868efb0e5e2fbc5d8809b015602ec5ec876b0c160f9c3fd840c9763022c04683a902da240c48082ab0e2205c4097802703ea07fc58a8335176132863a681a702da17fc52f8841177e0dec7014a5f813602ac7dc8eea8cb70ad40b68bf508ca297c5af865b19422ff43a9900d09f23bec5f7500d8ea605b46ff8377177e328e369870c994314241c58dfe8cb7273c5af816d0e9e069c27a815d0aa23e8441a837707163abc5df8bfd01763c941d286d31e9e1d4c7a1809b013e2e4c03e81db17b2186404985470e76004418f865b05c9297e5fa82b508ca1d3c4e781a712060234045900d202232846518551106a3abc05d80bf1e4a026c5c981db0e22352c08e8a5ea02305b428484f917fa2fbc807c7531df540363a78903120213d40ae81650aa220d475780bb1e4a026c04f8b9317b20ea42a381971d563ce2805c6a10e7540261f390078c221032802c65b0e753fae308829a9fc700ec7594fdb8ec21e62420c13310813f564e78b93013a2fe43a68fd516be02ec18b8fe90ed609ec7838f229fab2fe40b68b9308ca1d3415a860d139e0274481890101760c5c3b587731e0e214c7918f450c6609240f185bf043a0a3458a808d03a609142ff8bfd0eaa14a4386872d0e5e07742de8fa7809601a27c3c5f504d93c9e36d836e959b1b4428d870c862f02743068eea856b0ad456689cf02da240c4808f2717f211645ec8f87058a0adc58a8b931f1e2ff428a83169f1f18641d4875b0a823dec2ea85cf03ba1c347af873b0a4a19443474317939e2b3415a8f2717f211645ec8f87056e2e4c30c82bf16be0b1458a809f0a7e066c18b8fe3177d0c5e1c681270d8e3e3c3c187c70eba0d5c1ac831704922ec40f982a69f0f273c04f816d159a066c05d876b0eda3abc3fd87850fae3e1c5df83791f1e0ebc38a840d07f6380a7c3c19b02da027c05d8eaf0fae3e1c5fe876b0ff621cc38a86090c223ea45c9838916be095c7eb818d1e853e3e093837902a13e1e1c68745075d3c9e7c78f27172605b4165819b07120de41c68b5f177e2ff412b8f43031a3f5c304862317b2027c4398f8901753c9e0b682cb0e9a066c3068fe91e4a0e241bc838d0ed61dcc5af8bbf17fa3c1c42986d30eaa3c8c7a286330e1a1c24124821d0a4a3cd41468b1503a61a3a15acacd17ea142c4e7819b1f0e2c5415a82c50e9e3c9c2a88619106a2e4c7578f248a1b0e0428642b59f0e2c545668bf50a16273c0cd8bf908c20b243a58f1f056a2e4c3118f269f0f2b345fa850b139e066c0b68903120211943a78551106a3abc7928b930752186479382bf16be3e1c5fe87531ef617542e781dd08ba3d7c2a380ab0e762134328825b0b113e1e5af88310f0a066c0b6838d0a1a05445df81230252095c5f786dd06dd3c9e0cd874f0aa220d47578f2517263e8405d838906f2026c5af8fd7177d3c9604e82b701750ad641a884b1d5e20bc78382c9013a183415a8f45043e02f25f0c2bb1e49210612b8fd70ff31cbc1b747878eb6158226ac1ab0e9e154a0b6c9cf1faa05b2142c7450ff105b64e78fdb0f0e0dcc7d3875b035a069c14285611f8e13d428e816d0a4e3c9c5fe8bef17c21d1436284d516be0afc30287f9875e1bcc42087d289ab1b143a281a71fb61e1c1b98393177e04b426a82b71fd513566a383af1c3e123c3ec87cf09a9))) (q (q (ReplayFast.packedGroup 6 0x1ef442482510dc21c2430381470c561af4667425180c606d41d4869119b21924374879505aa07ac5ca4147805e0bcc63a8595050232043cb879d0f361eb43de87cd1092051c64b90890bce15dc64e86070c56189c2ed8cce828f031c031834d0bd6094412a82d707220b4c3038297052a01d4325864d0e9a051c18c8ef89907002416b4c8180c607340e7820f04de09dc82f8c94920f0b5c41dc7c50f291f2e3de87ca907307b42b382d48ceb20e464683a5074e419c17185710cea3cc465a83ab194d19d61d283a705c615c4798908b20ce32941d383a505c615c42bf83a905c2007c1368c810c8a40dc398872b0e12325c18485eb0cea1ba4656467580c606d41d383a9172a2ecc48381eb067220ec42b86749903018c398872b075232047988709190a320c18186e905222e52652c3a5074e0b8c2b88f3119660eac6525037a11a164c6694839859a40dc2cb8838a127005c049508f806241ca833c3a5074e415a81bd08b20ce0b346638c87211e40dc8465091841e327281bc647091e00bc0648063042207343cf879d0ef620fc81b508f862220e2766c48f0c8e3b32846c2cd1071422e1d283a71ef142261d283a90fc1421e00c9085806201a27d3c0311f4d420e008801f0121420664b907f8522327283bc0491f4140d632a8f4c998303240794c918c7e176a5dac337132d018e6488bb500c5300619b834b18012ed65da8cc0a05f1af42ed4cc199b20e9c35e8f38976b0e9c1d485b10416005c00687ed041a08e411b8bb5191a31ec6438597060e00b408e81cd0f3e1dec049809104de050c42f80ef198e031c8338ca8976b0e9c1d485b10416327400b800d012205a41d58cac80c732445da8062996f12647a64bb5a06a333c8179077196e31ec1ef8cc119520a2c1438cad176a325a81ad03520b716747945051932a411e15b8b3ea06b1cac1d387350d823ce25dac2eb176940be11a902e80c7018c66785911919018e0318c9095e30adc5784fdb89561332583d035160d2ed61d2834d176917262bf868a8b8f003400c810280c7018c2e38cc1191a0bec65445c780c641dc65b8ccf191a334c2d185c718f60f7c115802d0b9207322e3d077196e168c817820d193a09f431586af03923f6c2e3406380c620e22e4c7990ec217243158c9c99830e941d383a918ff0b8c17085790032082a41cc3a5074e336482b8ca8903b09b4146406380c6333a3f0c07d04d91da60b7828c878f15542324063874e0ea40318c8d078e336463d8cd3205e01241068c9d041609f431582ed0ada15e40e487970f321ef43b085c70d5a1a3c2448499094a331c643864f019a00bc823833b05a90f1e83b83a7075216842d1820b009231fa031c06304563232031d077196e32342d183df00820ec483b8739032a00b463a8cd3103a0f1c3cb879f0f32325c3af87690ec21c8c3f080630b9210ac313844108be330240ec3a51072072c17c82f304de321c82d8cac8e470e941d485ca8d2f18ac2e445cb80fe41421e3c5a3008206e42f5827903961e5c3cf87990ebe20ec3b487610fc20f1c327864d0c9601942e485cb0c161a5c3a3881d0e4541f62bb83f2a0f71d9c0e5507986722562823c0c705f2411a7ebc8110f3d27a67eb89e9183610d44ef5077874e0ea483ac5bb00aa082a839c06920e3005c04843c18b460f02837c4d91ded41b602583d6a0d71e7441f8674a0d319543445067874a0e9c832c0df0cc20ba2831c8490c0d418626c8532a0bf0e941d49048a0bb0cdc5b2505b82d20e6a82cc2b71721415e32b82e2a0ab0de45e05053803e040a828c5f704d9413e2cc868ea09b00cc81e504b82d63a42567cabf06f62b3a824c07d04c9411e0798ec3107141161ef85a300820f1a821c02f01e63b0c0e65041896240fe2d783d6a07b03540814ba7974e0cdc529503b839e19dc81cc83f0f3940de079834b0ced40467589010a06b0cd419b8a22a0671abc0b650318b3a077a817c3a7075201241014fb98c1a3ee2816c6c7107940ae1c3837b17693ea63a681a705963ea223ec57907aa11f2814c1bf037a0a9a23ec47d097d409e3ab85d90c75401632f90048de71b1c3794bd9804e3d2c5ec5025805e071a811c19b02a1408633f86871e75407e42682ab04b607dc2c4501d8c1a114c15d8632a00f0284803501b8e4e1ccc31d50198ece073280bc13f0dba13ba80ac74f2021404e0d4843f10d140460d484510aa51a5e0858697095936461138d9081bb045425f40d981ba03640cb447588ea133a806c5090a16141c5745003874a04cc0cb50018a3a15827fbc13306dd3fce392863e9fcb188c05584289fa70ddc1258fd288170e5c2054fa583563e927ebc4310896110c4ed46cb82663d3a2f2c6570d1d0d6636583588bc7178c2b685e49dfb066c3b987891df921063a581a910813f5605381ff05551c4638880ba811f00c4047403f807e07c27e8c45f17df188c5f74fcf9726117a7e3c2a503260caa7e1c5f504d53eee36286f29f730aec3184fb385f6344a7d0c03300d13e3e08683229eff3bfc0344f7981a60b827b1c48709513cf63a18f3c9db33d2c1554d0987760ee42764bef81560aaa1acc24b1e462fbc1ac4ca1803203f25fec139032d2fe67c480bc97eb13c40c687aa97df1f243db478b8f161bc25f4c037011d2f6612c884c977f07cc15382a50e66) (ReplayFast.packedGroup 6 0x43ee0b48070a1ef0b2c4ca50a987be398a6f5c5250e0d0e8e263846285471cbc39481f305420a8c383816f07360e8c04b4da58c4611826c0cd8105960d044ca4d81859626921d1c01f00f642a2151c2a10e5e1cdc3948733073a0e8c09981631b020a8a6d1c169028e03f26c0d0fb06e135e615c82cb13252e060b78094934f0b2c4d34afb81b2121a0eac1d51b4a2bec13f8b811b460b046bc85d7220535e613f82751b0215bc03e8269054235e410a90f697031ca4399859d0b361b04160910295f707546d2910b15f60eac6d18b8115ee175c6f54b81867a2d7257dc3ab0e521cbc6d185990e1217fc57d85d71701442e394872f0e6616742cd87090d82442c6f5cdeb16f9442e2ce87330e52166c36085ff17032e041a08b60a213128426851079b620fec6d5510580963d1a57dc2c715f540ce16582c712fd36960ea83ab1cae166c6d241d58ade16fc0ea862b206609fc13a91050b3a360403e822f04d20a8411f90f6a20b07542df87330e521b043159103a2020d0419f8a9ea20305b41a58a5ca06718ac7aacb5d067e28f2718c2b7169137ae1a08b5c83ab07542ce910283ab440488187290e5e1c247aa81d49abb37ac181903283ab16fc39987290d8215cc2b8872f1cb61abc117910503aa05b417883091c62357406990a105ca3984013813b06de098c16082af174544161608b3aa2034404881c3ab1b49440639485bf0e66167436083ab220143e687c8b6d870e0dd45b651019cb61abc0b6833f147d43fe03e8092a1fb005c03450fb81ae0b9287ccb6106f62d4287bcaf704fe367a877c0310125104e2098f009eab0b047aa501f80960f5216bc649018e0b5a7aac38b07062fea753c1bd1d4d241e1da890684a3193c1284cb79eaa32da5ecd02917b13fce79d901e9fb31cbc7f947d383821f4a766c1a11fb10b762c282dc8d2f0c3c766458d8b1a1a5a420c44110813fa60d38fe88ee306a43b850c589f64312859c591216542f601790bca013028480444d7825a135a792c1a71e49215621c88549fcf06a47f35001847243ba730c1111cc1037635480dc9dab00b476a403f843e00fa754c1ad200121660db8858909f06cc4274099806a02622a1c5431d513dd62478f74a1eb08841178cf0a1e713641fa4105901e0412878c033020543be2cc86bd1ecd43b62d585ad0e7543ae11e859b048943a603e90e780f22132872c01f00220594048409984760262871c13509dd11f602983d2821f0064087847ca1c316cc1ea50df809e065a86ec443088e11145014e6183f20ca26c8c22d0466364268dcd1b21ba0f7c73050dd9a36347c1ed8d249a37346c73083e11cb939867308e70a1b7031c7624e6187c20f747304f9784763e5a86cd00505cd435e0de83b70b76077206ec49901b943560ce81a70346253a869ce4907f6390a632c5390a7a3192868c37506f22b22867c5f70112148c1fa4f1f8c3616223b8c2bb013a11543b88f1ea19b027c220860b081d432e03e826aa1931ca4397870697fb150c5fe50c582524312863c19f029d43160cf81509eeb00bc1888f74a187192416a50c182d201f41448be8a17f195c3454ec5805e3b140e650bd860a073285dcec32161151e2a0854708b942e60b48be8a16f0c2481950b5806201f404850b38456073281cd039039942c601780f2a15f091c10450ad82d203f2855c07d04d142a617283709eab12647aa4907819a193c48350a7803e0412852c0d301f93b562c88ed483d7193c0f550a38cae428606982e69eeb191c7ba8ec8a137050c84d509f8516416a84ec65705cd426e3708530a1331284384509781e63dd67ba86789fd702847f5509580760782848c5430a8e3c2a846c3990e193e367c686329f373e6c3eb41ef852207ba845c0d31e6d3d5632a8f549e1f0eec787508986220732840c04b07a541fe36e813f06dd40de0de81bb047d3efe02a8fbe996f036465b469784621a5a676c04303dd338680b84ef026a0e7a66ecce105f60bf466e4ce199c20c4467647c390221f0a7edcec5039d333e2fb83f488b7155422d4cb58c4e1192659c4d1190a329e3ab873a8a5b14b409a8534994b14b429a8c95826a13ca642c4d10d3a132a1e2c5a307be01041e24c818cee1ab432380c91fb611ba01fc5a5007d2ace0d9881310121e8442b884f0c0a19e2435c6ad09991e9635480dc8ac7005c1f9449d84ba04ec1b44251819a0bcc16b8565039d07b601b8105028f007c04b40f5828e323433a80631952321c18a80632122031c17c802f0f4a33640f68cad01ea09440e340f5818e12243cb879f0f7a1dec16a80f50c9e0524663849d199507b601782f9018e018c43581ec828f323433a8063028e32a464382d3005e0be40638c971566158c83f81ec9073007c04947a58b2e19240e682d50acb1ef43cb4563a122018a0f6c8390f2e07342b2856305aa1e940f648399d6a1ef441c4ab38cea32a418a806290d70b4c840464d8b32195435e868e8c97067443542d38512417a0f5c31505a907a6066864f08e1051e0a38cac836b018c0da83a5075207ac0f487950016179c039826c852b2d441bc8ab2828f3234643814704a309bc13b905f192d051e33a8ca905e6018c1d283a9028e325c1a6907f1709051e063802f05e61cc43958723211232ec66985e70ade15fc64e83b30b2a32043cb879b0f42)) (q (ReplayFast.packedGroup 6 0x27dc4da49b7949226da501c2b7140529261658a4894070b2c5cf49b7936e280a4fbc2b913ed2e8615b8a4a94930adc5d04065a0f601924aaca4905960ae44aa4a4992d20adc52449b7857226da8b0c01300420242838c00d20e1457e84182e694771cbc3948a3aa28f1cbc399914694eb29d453e842f1511423639787290a5242328aec08522a5456e08a84ce9c7f38fc1798db89c5b368471682fb1ca9456624c84eea2af1a3c3834f3d8bfe3cf2770c65705c916362d1858c9dbf00b477041c7805a3b7c0e3515580a23fba8a9c5f104d945462cc8882a29f16cc1e84a9f82da0cfc54f82b91495450652e82b914852ad63978729156944d67308f38a267398416e48c3918605b41a588b095ab0dd41c2838715a944961a5834114a544760e9859e95df1a1c8644abb95de0ae41c2838715752bbe1c2838715dd3fbe39c872f0e6e1ca47f751178bde0fca797c6571e5d340603d8079032d10c62258431130d013e02783d499e7340467950518be209a27f7cf5304151ffe0ab8096855f0d5489c87ff1fde0d5415790478682290a7f7c2af14953f1e50d80ed14b53dfe2f78f009e3f06341b84d3f857e44ca69bc2af057e26ea695cd2b04ea34da133c5f104cd28ce0748b0c8fff28cc30c83550ffe3fb2519c61906aa0d2c88e87ff85820d52138c27d04e234fa23bc52108ed1fae0df81bd03823f1a1f1c05b07c50d561aa8a33067e41421f1c3bf1fde1ffc3f583e29d0f06f40dd823c8c4b15e42bf86249b032d541f38b5899bb44e48238a3e8f971f2c1c84ab58cfe1c2214ac295070a0dd455a4b4b864e0c940888206968f04ec1344af7a08e2d2a519ca3312a5241e0dc8906947719fc38349a1806e03f24cec1bd03820c924cdc5f12155266639787290e11220e2d585da905f187c78f435586aa18647aa46218e721cdc082435586aa3604311899d0c32188488b899b08be13141e89141226911de23b90e286ab0d5451d833f16b50d568868623059644941478b4703563dfc399862115ee1864231808f0c3a220c41787c70ff60d5419b8cdc86ab26740f9914f064a2efc1e889a1059a195c16d8249077e2154743899921ee05ec1818354a29f07cc5b7514d83e6091289ac2cb1341220e1658882a0bb0d2c82e48a983820eec3308588914f229c454858895ef186457b4885806201b2441c8851106162287ac22d21e92d2e4d282b7169536de6db9134a2431ca43979120a29704d42425149815a065a32dc7a51e71135e26b865b2011451e279818b097d45160758aaa9b6f09f46db514381d603a455b5141877e39726f3c67302d936de6f382711b6d29d6218844314e944e61a59110a227125c27950478696444a047d141011e18648239139055e0cfc4d44d0184e234028a0d047011e186489c833f1329411e15f9046880f143c2035047811e1864519833f208d44fe0248068a27b1a1c6f5513992a644ce157895482a703a40a95047811e18648234af18c2e2bc2897c5231f8128ce15b8a32a0c7271421889caa067185c22e4af188ba18f24c9c01f003202b24bfcaf112fe0af4158899292ff2bc44bf82af13012bc616282bf15e1406608a832a95cf40645738acaa033039c0748bde95cf03ac5734cf583e608fa0aac15519e93fb615f8968895b11a42564b7182162f9a5a3c449168e2dc4311843916e53dfe3a585529af3146c27849a3a25635e44d14e31a03201821b0c361032d345606d8196969f0cfc19b8b4e88eb11d4268408f8aea023a676c5a90791339609f81370909268e71889a296df0454194499d859626725b2c9cd08762f5a4cdcce516de11044cd4b49872e1c320ead0630f35023e0ea808f169209f4895862308be44ac311912f226639ca5a4c2c1011f44a45b28ced13460adc0478b4899db2d94894808f1af12df62d48cec811f00c42b8872f0e663dfc03490fd003201140fa8e61011e3fb409982e506d92d9689481d503862d944d182b71692091c11e85d703e62df45b1833b14792d966bc912903aa070c123823d0bae07cc5b290f699cb114c21c899c99bb0b2c4cb417381b212120aac1c319ba339417c8d1482a7054c0b981549ee300bc0e54af7a0662bdc16289a29e1b3dc478682a4a25b0f5405382a4a24744dc02a862321c141e625584ce854713442678497097d07560ea8f7f054527564ea907906760d144df49d593aa05b4198896a9e3326344c38ba3887a262a151d12303aa44a487582a30b363c64150913885471ccc39482470b3a1b0401c90eb0ae20a8c160912d055e0d045d1512b858244aa894d129224544e689c8db2a25f0b04897513b80fe024a88ec2bf140d3dfe87e8031223a43f439c8737006220b47bf5129858244a278cc56f21563c6489cc2751b05441e8838db2a26f0154103510f8146443a674c27519d133d666e8cf4a26b36dc13a8d84a2670afc21789ea9bd71cbc3948deaa263014c25c83d6a25f0afc4f0512d855e2e42895c2bf055e26e2894c2bf057a2632893c62b1ce5448e8918f54834b06942a94b6586820cb45b2512596a628e619f8a38a24743dc19f910c9b4700dc6d151218aaa1c1a88fc07b223b056c04b511b835e065a88cc4c107a1445e165899aa1fb003c87e5115867228da889c3411469444619f816ca21f01f415244af877e12ba886c2cb12a5442e0b6834b1469) (ReplayFast.packedGroup 6 0xfe465e906f199201fc908880910ae482c2df859f00720242660d20b242e0244247921e8b1715bc2c5807f20de33249058091012a00a40188cc104de072c02c8c7ca447155c31c522187fa333290fc03719114876666921b87fa3352888c1692221486684180fe97d305ac5f44c218a76308290bc53b0a7a191c2354f779eee33441ed8cb907c23e9c63e52158062484e03f80909eef15bc66a83fd07f2333465e906f1992484440488571eee482e0b5816f19121a5c6574f778ade41bc664921110261e8466a859b191e482c7bb5189862246227bbc84f1eee3222660c029006e3224247831119814846323853b0a7a11cc23580c1019212248258c88a41f05ac7bb520d80fe009a905c27d193d482603e8026a40f18b464f504d89364132902c07900fe1eaa1e0c53f0a7a0f02901c53b0a7a0324236520181aa009a1e1c0410785201e22b88070f3504ae3d6807504aa04ac0054fcd8c9e0b522a8c74b0aa13b0e37485930c0d02860508ec29f473e8c2b68fcca3ff19ec340882ea3fb0e9c34f873a9e430afc7904ccf8112333a8f9c05523e547ee2e985cd0b1147e634e86c0a3df1d6c30b8561030e10a241cc01110713a5600980210125378674a820a9bbb47bc18882fb1aa533fe6ee8de107be33fa8fbc98300b6288a8faca5300b2270a8f9c5bb07a947c602f805d12ad0d7e1af8fc2a3df34cc17e8d9884d718640ed826b054d47b62bb856f0bc140ee2cb903aa3d7005c051820903b5379e3368de6a3d30a2404a46598cba196439d51e7891636ba135c0a304d547967a385af009e01540ed51e38ca6194439d51e18d16131c34846ef8b3a1a42362c6d306e117de77b86db0bee0dba27ec6c509fa1bba790c1a71e41477e3ab8edc8d331a6c34c85888eeb114c3a687dd0eea40727b0c1a7013e1d3430584411ec147760c98428a3b7116430b875b0c81475e3a591d6a3b31d4438351d7835211542a9517380420fd2582c7530c7d26064c08b05056e26325cecb9d22e547561e8914f23a716dc39d51d1a1da176a8abc56f0afe455a8e7d1c30bc51d1e815874693ef280c4fb498185960ae44c051cd9f7e0aac311914ea2af1b3c8ab51cb859623fa8e4d029004e3d2c02482aa9677263c1658b3aa38f06f41564b6596ca471c4e184391389471e229844117852d965b28bcaa35b23f447f8f3aa1ef069c3184c0f834e0eba3a3c375181d17063a385c09d87184480391ad053903be01781cd1d8603ba7e4d0f716b902d60d38fc90169471632a847ea38708f42d885da96ef15e42ed499f933e0b2c15f8b76a38347045ab837516cd47061c18377176d267e4f782c1133d46fe2bc804e99e333c470751bd80d6011402584289f5311047d451bb809601aa8dcc52b0e1d46de39787250c7546d63978725235618ea8d9c7e1051946c62e985cd03b946be7f59007235b20043dd51ab8b9e17540ee51a98bb203de3ab864081e30324821400581ee001407851a78b5e177a8d2c17b081938de06480c71c6d3dd62cb8f748d2f164c34b449f82d6127a6bcc6d11af1043e350810ea16700b485944778daa11da897c6d1225d2dbe3548b6ea26f16ec89b44138bde104a365c3970d95170e22985c2862f113418b51238b6a448a870c41721c1468e2f783eea3432c8c2248b20a33f004c00d806ca33b1114221842f189535f60248f8299f746746a24cf19a8a124470a462189461882592c5b504092be6592834b144d1f6e50f834b15f118c67d587db0c61339e0df81bb0519071e11181c68453089c67b421d9afa08a4678821d19cd08a6114821119f535f6119821b044e35f27c1c5b5040d127e01b849f1f05343e687822919d5467670a848f1c19051e0088146a337191c33c51999b5e34cc2478db4a32f382c68383dd1c0d465670e82791ba5464e7058e1107c2341a8c8cd071c220f7c703518f888611144a4518d9a2e392c1f08e44a0a30a84828516d8cc245b28c5c02f19c546262ca81cca22b364c88a518787f23822747cdd104f2362a6ebce0b230e38426c9ce8f1bae09dc6c951159b9e380c13c8d889f371d347cd8faea0bb417488a8a3ea01310cc804473781b212022e0c5c10c6505ce39c873702e518c63a68630a30f0f6c7035185834604827d6c1ab1e9f1d3c7d64ef19de23e925a3cf6b168e3d3a8c1c257072a0a32331c0d50cc52e1e15b8b86a3030e6477d515d8e721cdc2f8826d22ba02040cb4ba585962e928bfc51f0e0d45f603482409f6b3b3c3d241f1808607c2524c5131f6926ae52489aaa2f714747e0513d8062024251dc525227a28ec7b25179861635ca8bbc07d051945d6292870c973b0b2c5ce4ba5856e2e925cec2b7173945ce4f782b9136545c60d58552a2ab1cbc394828b0e1129261658a489efb1ce439b91551efa082a8b7c247047e44fe018913ea223034c4d05047a10626824b8c2b912e12e868b48ba106960adc8234ba1a2222e8283dd07b153d45b606f8484a2d7146c3835169a2ce0cfc4b5c34112d5459e0b6834b12ad41ee83d8a02a2cb36b41838e74a2c72a7c83dc34512a933b602784be93a7010c67649ab9356274a4bec97d070e0e344b9497d92fa0e144e85059830615825cfc2b711cd2e6615c889c94930adc5cc49ab857226aa4fbc9f71351280e165905893ef0ae44e649bd937a0ae450449b59406)))) (q (q (ReplayFast.packedGroup 6 0xd161a28bc687b3187c1e5842881ff163c21683c108520f2c07f43c181ca185c20d915106670f0466840ff891207ac2c780e5066603fc8278cd081ff10b421484b70a6e0e9c39d85f3079a1f141f08cc918fa27741ec80fe866710b421483cd0f8a163c49683e1199231f419989dd8ab23334034848d00663222199c42d085212dc29b8c750e7617cc2df81eb01ca14ec2b080ff0df218e466a86df0c520d941998c6c925b10b421484b703d6039429b8c7519a21cec2f983b90b3224b23e2c48909a2163e072853b0a7210b426286bd153230bc3e286390b1d1f1620d87a518160cc45f541eb81ca14ec29c86570d4207ac2628beb1d962a641988c0a83d714e429d80e513ba14dc3e289ed03d6478a4f6c53b0c2e111463647c58a76039432a86570a6e07ac8f1841b0f4a0cce199833b068a2eaa0f5c6550cae191429d853d074e018c63b8c71019a11cc40987c516d207aa199cecb14ce0ccc52c49dd8cae30bc2628a7b18660cec7658bfe92f318a466841398272009a4a3c18d083a13ca496d1730b1121ae2238a00902321ac4088c3090d7111c22289fe900f14ec4038445102311344ee48078a7630c422389fe900b064c25f47e5827e3f123c9cc750e751df6496844711351d8e21686d90a7a30b422389fa8db31d5428d90591af1039607286a08dab108c3d584b10796063431084f28d4332f41fc8cd48ccf451c21146218daa1b642c446038c2e1eaa072d21b01c917162cb848b0dd60c348cd40e581ca33321f6c4890a7614f421684cd0eb215840d685c5184e2b6c1f685111fba322a2e2c53d088e25e42888ccc8373122443540f7898214ec62b834b15190396072853b0a7a06e407b8c27088e27ca0dcc53d0a7230a422389f481ef138426c80f701ca336c29f85370a7a14642ac851b0372171461d8c19188e11143368c4318ea32e46648c4507ba123c2ec8c7d19123bfc7a445c581ca03dc26c85190372336c26f85570a3614742ac853d0b8a185c20f8603183e111462946039992123c64480370c41171629b853d085a10a40ca873b0d6e115c2e28447185a19b461545c593f619b44fc4457983e111c4f640f781ca0ee429f853d0a72171426f860301ee3104614841b18ea115c2228c6288af14f429c893f08ae14dc2678699194d03de27084df01ca03dc29b85590aae199c20e841b0d4244c463a81968d4314dc2d785b718f21cea333c53707a247542d78c788c0715dc1f583d08b8b039429f853b0a7a14e42168c3f18ba309c20d8557088a18fc62f458f888a31a21ecc08707e903fe25c841d032d039607f80e51ded073662c8445184503fe26f84d901ca0ee407b845719b614dc0e6848919a231d4664848f19120f642ab84c50a3a47442c583f30c2e1cec2d18013004603fa2c5c00f214d0f661ec858b07b2336c22b80f709b20734664848f191231d466884df01ca14dc29c83ed0b8a00dc2c745c5a31e24b22c7c3b90b463ab425f85af08363ae42ed458b8a7e14e474b8c4a87b3073424484df01ca3c0463a85370c2e32ca0e6c0e51e02137c0e683d90a3e14e42c58c370b1e30d42ff8cd48b1f115c1dc80e501ee137c27081cd07b2334429c858b125a168c63a8521098614dc21686170b1e12e420e911a8b4716b435085888b17336c26c84df039a0f6466492171022191c1da80f719a2147c26184570a72111c222858b0bb6251c63785a119aa180c2fd87928b17336c26c84df039a0f6466492171012215c40987a10946322463a80f719a2148426180e50772115c21686170b161c9c66a8697195e163c2d792150bc231f4106802b23123cc4647458fa3ba0a8a2c5c6170a6e14e4876873b0d42226c2c443d981ee14fc29b8539187a134434e8c2319a231d422286bf0e76185c62c41cd89be039407b84570a6e155c2628cd118ea47442168ebf1e01039607b8457085a15dc2f985ef07b213641f58cd50b1e162c66d859301ee14fc29c8c3d0946130c290851f19a233246448a7515c2313c8f6921701ca039c3748605041a204c6578b730f420a2c0e68c8e8b1f03dc22b853f0a6e14e421684890b1e306c8ce8c751965163e2bb858b8aae13146488cd087b314ec29c856b037217bc2bb8457085a155c2628c908373334407bccdb0a7614dc29c842d0b7e335431481b9243a31d41fc8cbd01ee12dc1ec85f30bde1cec2ab89e907d615ae61783db888e27f21ecc4b900fe31d429b8f011dee1074270819702ca0254048921504de00e463e8c8f07c2162c64f40f7997a01fc1ed8cc90a7a14e41ec8f011dee106c07b85190c7a318a07bc53d0a7215ac6288c6301ee18e4336875318cd15ae29e85570a3a01c431c8c89091e314a1ecc53f0a7a14e42bb85ef0ad60fac1ec8c410a3a41c22b5c53b0a7a14e462e922318bd0f6e258849709b243cc2bf847e8373335491081b907830f6c65c41b99972335431483f919b6163c1d885a307821f943af87bf107e1d8c42185c50372332465e807f198106e62c78497197a1364837916d1842179c6558667037215aa2f6c53f0a7601dc2f683e881ef14fc29e85391882319430b80f68b1714fc29c80b3100e3b5222bc56f19b614fc29c8f77243a33541fc8cbd20de33249088813101620243be87a1100a215c9058cd10b36323c2c5920708ad487e76d8caea417336c90e8cd50ade) (q (ReplayFast.packedGroup 6 0x1c467840bf8066480205cc0b902ea02fa282c7450252141432546f1813e3ea236cc1a70596027c5fc90cc8dab0bf46ca46b18c1a1d2c8eb84551f191a8626d847e8d0b15dc2bf82e71695199e8b687a48ccb03347e64565819a15947e645dd8bb218f22c7c5d10bae16222b5c1c31bba38ec17c8d6e8a6f15f42ba85dc893f06fc8e343b387521d6c30c873a85a70e9c0868d1504a31a7c193420f9eca18ea0dac063074a0e9c1d48c9d0ad606d464b85370cea32a4107828b195a0d3418a8b96841f32340da86751952327429b8063074e0ea418a82ed170506d666983a9074a172c65d83b30ad609bc64e806305a60a1c33a8cad191a03d4654820f0b2a0bcc0e487970f421ef412883fb199605ac85a8c7b005a127c663864f036909462b58287191a0b4c656867519520bcc1378cd30b2a03d41d483a50b9632ec1fd8ccb02d642d463d802d093e331c1288379156d15ae82f8cd3193a0e941d383a9192e14dc13a8b43168215ac59f8f79059e32a22b5c56b195a0e9c1d48b41074a2d0c643858f19520b3c59f458f8e620e9439583a7075241948338cc719b20e741cd848f0e0e14ac5a2456b87520e945a187310e560dcc1bd834d169a32a483387088aa3007c00780fc836b03340da8fcc8a6f018c1488c968a3f1af47ce45138346069c4b344bd8952132a23bc3311355119e03e90ee88af165c81c919a87b711242a843d98192123c3238470871f44dc05591f2868b04d40d6851d02e10cce365813302e207ae01b890081ef027438840e58d0a19f42c440dd8a7a14ec29f80f701ba039461f84c5150e0d2c624413d8b5e0f42072d21d01ba03dc072853f0a7a04f426286bd18320ccc8408344827b037428d851903d5041e28d8106827304f409c433b806248320e6c6bd09a1037606e80f70a7214fc8f9853d18822dbc5448c0306622f5206ec53901ee14fc29e8c4101ca2a240e68c4d09a2037419d8c02839b14e407b853f1836039435e833281ef03dc90e417d8eb21d5434640f781ca128407b41778846251c3d540f781ee039435d855709a103fe402842881ef039490e84a101ca05dc07b80ff0a7205f430b81cc8313039c5ee417d8cae14dc29c91e3074e018c6388315180905de90e817701ee03fc0728539085a05f40c484a112760e3c41786d507d61624352851307b10e3e29c80f701fe039490e84a1085a166476981cc83130eec1dc83b70ccd05f690e80f701fe039429d8539094231520bbc0f701fe039429d85370a7a14e42168c5d128224fc628817702fa319c33f86d10d0e20bc5fa83eb0b12062421485b70f25062629c853d01ee03fc62880e502fa319c29d8c5d02ee1b440c6915882fb03dc29c853d02fa318c29c853d07b505f60bb80ff01ee14e429e8c510a763174072842d02fa2bac4a0893f0c2e119c23b813503121b8434585cd0c810626310858907d613c20bec6e102ee03dc29c853d028605f40c4839f0a2a32c20dcd025005e031c79541898a7214f407280f70a763174370861702860624216846702ee24fc4a08fb71dd20fac34c868a82ef03fc07b85390a7a314429d8c5d0a3e14846338aeb02ee05f61c78be482ef039407b80ff0a7214f4628853b18ba147c2908aeb18ce13d4332871d02fa05dc38b86f11fe221c20c4c53d0a722bac633853b18ba14dc32891e317ca3ba41c7839f18e503de072921d094214f407f8457243a039425080ff0312131407b4189898a487425e80e481ff062407f81b8878304fc3f2848307810fb609f83c18dba0db20c4c18901fe14f429c83c1152d0f6e2228c288783062407f853d0a720cfc5f2418981fe10b41ed8ea9078203fc0728489085a14dc26686b50d7a0ccc1a2906d0ada15e430f86910da2146c39d81890ac10f0607286650e3a05f40bb87170a7a2b6c53c80e907821d8c616851b07d90f061c683c0883716bc83643db81fe14ec29e8c61184e14ec07f853d085a039435e8ed3088a317a07fc53b083603fc1ed84c510d630ca1edc53b0a7215aa07fc5390a76106c07f8c2f083603fc1ed44678b3218e21edc53b0a720f6a07fc58f085a03fc0c3856109ea1ab40ca819301ca199439087170d4216fc35888631032166433285370926119c25f872d1d7e4742350c42d08363b4c403458f81fe061c21685610d5a106c0ca848901ca14ec29b8421096e478c39d86f90d12166431c8810868b0d14668441b81fe061c24480e5085a106c2628561097b146c346441b883610b407f8513097a108c1f583b90d4a065429b80e523c6039429c842d0efa16242cc83330c72277c2268c34897b1cb425e89468a2706540c98537085a1cec289841d0d41144e25f84e50845106e07f841f0d410d161f08c7c81ff0d1407f80e50d42144c35a86bd083614dc90d8c750e76137c666441b8a72185c20d8333186a25e466a4513891213441a2c4c5091203941a2868c8783144c3c58a48868b0d1407f84c5085a146c36c85610306041c258842923de0f042c7844d069629fa2c7c34b12b90d1607f84c5085a163c1a2851b0ac2060c08384b1085247bc1e08c39089a278a1a2c4c50689163e262842d0db20d1624481eb8d1a039207fc6a1077207ac216848901ca14ec29c80ff090a12c40118429105e16641998c2f098a0d1207fc53b0b1e03fc1a2cc33068a29ea3e2c5990d11) (ReplayFast.packedGroup 6 0xeee08a86a905450ede50082cb058e26221afca7b150d0a6e226843312bd02de68b83df1c9500963ab8f7a803b0a241af4015804a0a6c461801d002a0edc21280b70bb201a48c840b7803a0054034802505360edc8cb88c307c61af42df80b7118222e43a68025085a18cc1dd88530ae620dc8b888bc8ae7009405b88c3098e155445d851d9c1e122c70a4425816e229419e88b087c7009414d83b723210eee01283bb1c1900962128025016e0b14452402587c602dc01282bf10fd009605b85850ae616042bd8025114d109605b887e87c702dc45680b7056e21fa1dcc7570bb23dea012c0b71186161401288b1065a22cc0f98c2118550a6e05b88b684531d5c2ec86c0842347e4265411f842208a205bc0b7068e0cfc46740b78536230c2c28025023e0cdc19f80b7084a30ea05bc01d002a01a41db83bb016e22641dc87a511d50ee660d88c3121e24d434f8fff12860b2c7b085bf229902de1f18c1b118602dc4488909123a1a7c7ff843b077e1b6449140b787c6068c60d851d121a223c04f843b077202da28ec8c30b0a0094212c1f308490f8e0d18c1b11860edc1dd89191216225449387a50d3e3ffc29f809f12521474498810b0eba0b2c22083e2823f047c00e801500d2184468382b70b851f963ee8f031e891ed677890148c230cfc472411f823e221c02d88e6823f047c02d85c3867e222a08fc5c303c6046c08f83b7077631343d2829b12322254494809d0a7a1844498851d03021eec5cf88c3053a1824813451d825a049c49588c917fe14742654611813a0aec306829d0f7620dc0c091d7025a049c497892b0a3a23222e1c8c3189a0a6c2c28025084b0b9c61543e38ed602f21dcc1a311861dac7578835202a2454262890f0a7a042c3ae812d024e244428e88c685370cdc625833f1116237419f834705360ee420488c30d3e0edc1dd87a5003a005447b88cf1ffe23fc8e58c410e9a11041f188530c6616fc034914c87c7200442a88f087730a6c19f83b707761e9447288f70c2223c421d83e28537237419f834718a2233c1dd83b90fca0edc3d2893d0346239447b88f302160a6c091818d0eba10943b58c048537230c14d81931892078c15b801d002a170c3dd8773180a1ed447f806911e2113402d8d1e980b10b462945c39186007400a83b7053a183447f85d900d2170a14dc2b7076e0ee4602842b11fe1824397874d18aa1eec3ec829b181e09241b9836e98ab0ee41db8425085a1dcc629c7dd00b623c2628cc1b11e5237646e8c4d866e312e19f88ea91bb230c34f83b707761e941a3833f1896306c2c2857311ee233c4798bbf179a3ffc12b91ad11ba0b0447883bf1c0d312e445809d11c9312634f8328988f1d743c1814a988b1b4c1ca8f5e98871cb43854c4191fe182c4794c3fa1a6393261ec75522e930ee485805b111d30e63a9863a986b278c31d4c338a5612a245cc60d0c1622b460d88b88b87464447842c98592170a5ffc52117fd1f3e40087cf08660f9c8d28fbc98631dac05b493d8a7a14ec49e4899876e0eec44c4c2d8e9a0ae4319464b857e192a0c8c1910e7530ae34f8324984f04cc1b447178a7a14ec239436d86da1c5a610c2e704ae2efa0f8c5a903e1307e3608c038e5a1c223dac3b70772300a3c9c7b50f25226644787a51131147628e8bfe9837188c1db83b9015610aa60cc18b030a05c2605c2c519f530161db83b90c2e10aa601c61708452ffe09a8d08908b02ac4224bf98ea218f4890863a97eb15b42bc85cd041d2ebe34f83250b722d2a5d5c65d08fd2e5e7528bee95ab1d6c7bd47178e2e2b5482a4b839b720bfc72a4b73945a0cfc5894b69a1ba46825a2cb45061a1e4a5a2cb451a720bdc6974b4585ea0c3c6ce4b438e7613945a0c65909092bfe15b8afe967712c425446f386f61bca59ac7510d821a0c2654b2f8a12141c5984b2b80962212575c43717e5234e469850711a915ae6ee856a95c3427419548cb91020adc4654adb9a024522567c983056e2bf255cc995058a2bca533cab914cd29ee1638a7a94cf299c4e64ab9858e0b2c4c149a5858a28224c7c98f057a26921b0c31d06c12a665738a1d01da2972543ca8714592a5e1fc8daa94d72fbc88b8a6a8b9315bc2e44a8d965610fc59a4a8992f60adc55c4a6b9d260a9a134c269066e29aa543c2c512d129ee4a882cb145929e632a848494eb19ec34085888c5f2fcc22589cc8c5b18b431791268c5b39c43168e8094d70cb452e4a67858a2c4a524cb3b058e0b145034a0193de0b1459749ff97de3a4a1b6c38d0e2d09a65d7833f14d5099613482650bea0db24fdc1bf00960edc018920888ef11dc4aa49f98d3e0caa4d9c2b1058a26ca435c57f10d526e616382b1058a26e24fac435165127ce3a9864093db022c2c549e38c322e824eec34d190609524bcc069006a08fa4a0c44d1f7124fe1aa863a92771aa480c492d9bea0be46a7456b8ad636d2435c25b1d39218e2aa84ce89bf17cc26f83f49033333c5c983f08107020c20a83f0902315e42b885da900f08243f6804d109901b6024823900d9201620883d48f6b0bec18683111aa11e4e3c982f9061638ca3c9cd5f05e6355a3c5c1f305551df6306844d0f6a3c8a3b1cfb51d951c865ef82cb138d1c7616382cb13211c5e56a8ace8a8b151480547118af215c42f041758912))) (q (q (ReplayFast.packedGroup 6 0xdcc38f8fac90ab006c00988549083112c420488d8e8217fc4a047138e26047c37b81c1004606ec009888d1b2a361c17e90ad1a59223644690ad1259223617d8311215a3502120c1c10376249208fc88d113e223408f831904820ac4440488d823e14de15b8318823f15ac37b83730632047c29b8617111a090444988b908b2226c4a587491fd122e608f89b8911b0cf42b58537023e2204446894311b1227618c86f706e63fa2446c6170dee0dcc380863b1d7e116446a88b512061a0c4694537823e1bdc1b983190a6e223446b8881112f1d347f4488d8a6e15d42be85df117121560348e868a6f09042ba857d0bb640da197c1a90175090600d81bb037a004c35e917c823f10b42b58587003606ec2ba81bd0afa004c08f832f0a6e1a3c26083d70bb601a48c8821d0482234229bc01b037606f42be84c50d7a21541eb821d206e375c4684423884613141eb432f8c2e1d6c44986bd0c81047e216856b023e0cbc30b91a911250cbe197889d08962522197c44d0892226a08fc1c1037a047c44b88b90a6e1acc192832f122e223422a8912912f235c440845511a9047e216856b037606f40098617237a225c08f888108a2234244bc33d11a9224e2c38575160a1a2a2b5c56b112e224a492cceb1f66340a44bc435088e2492449c8970ad610bc44949378a161dc248fc3190576183437b8373120a17fc87b48e1828645823dbcd4f1a820bec696456ba2c2257c2b586f706e61edc7d6889a8f6f1bdc18c89431372253449b83970732247c470824b235e3fac1f287b7225e1f247e9894493731bdc4c0c3731f59257e18c82b706a72224196888d06a6227e1a0889e8ad715ac8b0471f86320a3c15988ca8ad71bdc74a83990e3e257c4448169038206ec2b5495f8632160c01083f30dee0e6438f81c103760adc4a1890502de05a488383071259250e18c86f706e61d147f4493d8b321a42029c05321bd24e63a58fb0926b0ddc7d6493387ea17cc38649319b4e0bf46cb492f8152009a495c389120524a615f8984924f023404588bc924744dc21391f2924311045d140018002001c079491d819211c248dc6d10e111ffe03d87fe8f9f245431d460b8a02182c3e749198e8217fc7dd49158e661ca436047a985fe07222e0c58910ce176a1dfc09f0216016c1df8c308b67068402d8f8b0b810a462d991d2808716a4021829107921ea45be4015802a29d2488c01517e9243e00a8ed890d7005443540bf802a02fa2c7c0150b1d039600a80e48677005419d4621802a18822d1c0150b45083e00a820e8273005409c490d802a4722485c015236904c600a8130921300548d548ff802a46c234cc0150d3123de00a8ff491e700548ff48f1802a47ea475c01514751c5600a8714905f005441748e7802a4082472c01517b1238e00a8ff291bf005479d47d3802a1f4a46ec01514bd21e600a8878919f00547b248c9802a3a72463c0151d4d230e00a8f169183005477241dd802a077245fc0151d5522f600a8eac804f00540134589802a162245dce931032468c87346d58daa361a45cc1bb037a0874106919e916f1cbc3204191831e064245ac5750afa1782459c1c1037a27e218bc741062d1bce3a286f29163183461648ad86e62d12282c38d0a0922ae368917e914b161c45242dd8b0e0b72350c65d0d411e2e30c878a8a2706ac2894541846a3e8a1d9c5410765007603e801c81bb037466148a7802a0a3c18c8f4a862f0aec18b48a58d4644ca450c655196d22662288ecc85bb1a8c16e48958b6a3df2448cb931e19047e08f8d77043633aa43fd1951b192106284890284271bdc1cc81c10d96084c19e87eb863223b412588da8427083400d81bb037a06fc0098d7f1b7601ae109806b19f90d668698e02825b04b41ac471386320adc5cc83188def339c74a457b88b2208a24fc44d0c023baa1b8c75515990d4e0e081bd18550c6e449805911690c6618c857b0e261bdc4478460863315ec18c831b10fe0d4c21f888f11390c6e2bd831b20521ccc3f5888d065a222218dc319035215ec1b882cb1e9e15ec18d8371059607040df8df1069a374a1b8c88f20521ccc3f58917066e22fa18dc57b06320c6c0e081bd037e40a476882a50e5e3c7c49043538e2606f40df8ed112710c6e0d482cb1e9e1c4c0dd81bf06e6127c48d831b051a237a18dc1bb037e210413d82811b090c6637b857b0e2624dc44789490c1614fc0e081bd037e40a4152889b10fe1ccc397809b031a1fac1b88913123e07040de81bf05961d340d38df11ba6370c1a8835306320c6c77c488f837a06fc768488b8e8a3c8243fc6f70af61c4c445887f1135222e37b857b0e2611542208936910f366c1778d3490ff10f444b487d80ba017c43e449f838206fc1b4836b031a1cbc24f471f8b0e15d48f047138156188c24f46f78af606f45f781bf1da240a4152818722c21ca422f81bb037e15843b48e948deb07040df8393184d15ee455833f11c512be09f857a881f1bdc38986f4877f0efc3fd881b081e1c7c25748558026006c03448018c46445a36cc4b11f7d1a6e35a86bb0e7518ce0b5861180fe3f722dec69b0b79170e468833d11dd161600a86d70db647ea2c0c8d911420174499457b838206fc36e83708ae726e44c0442589e613b4368853487c70f8c1c3838515d10f8e5f1838d1589) (ReplayFast.packedGroup 6 0xc64759808f0582243c00c8069129529ee265875123f11c0e06c8f4c87431c0c1df416782ce15640d7435d86ba056c1d04a759ad6338c1ef8d6094bf1a9c351858888cf119c153427184e234aa51dc5f3077d289e160823e944b15147ad4a018892272a4fcc0e1114d23be25d84ce84e723bc137827303b127767228d1707ba39024a5c245058307cc160427391de09bc794905b0ade166c04789dd215627e4139894b1a6e1abc72d82751bb509fe76584ce84e709cc13f8d5d1bd127e681389a293bb09bc4778f29011e00e4874809293732f2c19f8a7e935f24243864979810202b24afc72b0e7218ea4acc165035a133c59d84d0929b3a048548d26816f02dc720494b9bb209d472b426580fa09924a4c915204d25168138f3892871a7c360493b8ea618ec04782af119e19ec48a42c1858209a2498c2c11fd924b629885350c42444a212c4250a5d24a63a88708921b0064486492589863efa48fc18d122f061c0b849138e5a1c94360490782ca05740cb4905919634d2036c03100d90af615e892891f70ea415085b111f5227e44f8e5491fb029c84248fb8bb623e634c853691eb160403448ef8756367c13e8e4c91db0c246d348e98d2a024a470c0d3004d230e37386ed1c091b5646186d491bb2374470895701da253a470c0e901d625ca46ec961138e039c4bb48dba13a0b8c08688c691b31d4446bc1dd0e0d235685d902491a722f425f44eb8c4213aa466c013117e0ca446688d18e4e1ccc31f48cd918e011c03448cb860a0c246dc48c798920ca42d685da918b1bb43758e8c91870c4449648b9898612fc393872d0e661cd431f86f4916b165c01790889167405c2e548af8eb618fa43fcdb710fd228e4d782b11309227e1888d5a886f2d4c5ad843716a910f62e182e4887310f444f843915d5227e21e8bd7089e2f5244ec36704d9226e1d28585077d224e7678fb71e1d222618282ed1aa9220617f82ed1bd910f65e58bc3087a2f2209dc13b10fb04dc01347f99c16461c70947938f2624c4698426384c604ec3fc884c90f70144026819690cf06347848ea30c3610a242ac10502ae065a420cd691ace20ee2458d6e901f02140cb465387e60fc42f984ee8ca31a2440786510ca618d431b83be901f2ddc344424f8b2a0722029c24f00a5016612780588523093c14845c1849e170234dc24f0d351fae1278ada8e93093c5a1473f849e2d021b0c24f06c11cee1278b148e6f093c75d42d3849e0b4a38fc24f0e6d1c4e12790d88deb093c8e84695849e340232cc24f0cb119ae12791e28c87093c6f04641849e47f2082c24f0209183e12790ec8b87093c8024587849e400a06cc24f01b1160e12788dc8b03093c77f4575849e219a2b5c24f1ea5151e12788c68a6f093c4614505849e3b02257c24f1dd9129e1278ebc8847093c40743bf849e1cea0cbc24f032d0d4e6c890f51a1d0d46127865915f50c6e12781570c850ace127805307a90a5e22a8b2884f315e42b885de849f424465f8cd70a8e0fe4662424d850e42ac2b78f28849715e4347424192aa03ac5ce4213801a328201dc03b094e24020f3c32d12b107961968a24838b00e40ef41b18b363ca20c0c31505da19920aac33d067e289a08fc5b10bbd042641a8eaf065d032e006909280d706841df406791be243a02cc0311f25008e4bc806e804319242c986e90bd619e442b87ad0f7a277200dc5090a022faa009c1bf037a06ec18c811f00420d4c159806b11b6004c47481e51b7635dc13c8dc6802707040de893b023e01ac46d802106320d4c159820d0b0e0704011801b037606f40df801300ce22bc02c8d0319d633f467b81c50fd6092c12681e7120e12bc2438d0a80d7047c0aa890500420c641a982b30dee0dcc0d38745181e1f643e8821311da0cd408f8155120a008418c83530566027410681c1003606f400988e9127623d429e80cb00d60a5c8168695065604240c08067115e0d4402c8d0280d7008418c83530566083400d81bb037e004c0358d7e819706f40e088e9127623d429e8f07120a21ec18c809d0b0e15d40d881bf1b7636f47a2824f06a2183c3ae8109019622cc0b6868b1b921924861866b1075084e25786f511f214144624155823e222401083190566238408f82131189008608f888902aa047c2b585370482241437b801b0042160c2be831b0e9a1d243a788fd02da23ec30b857b08b20e6c21184af07e90c6e46d8319013a1bdc1b981c1037e303c3ec87d10f123c1c18d88c507363fec25786c5085a23e40918183218a192c47d84f50eaa158218dc8db0632027437b8373072e1fac79188fd0af623ec2258ffa8483047c0aa89050dee0e648b0415592be047c4448155023e090422388ee848315ac08f831b0482185c8d4816d0e7e2272120c241089a23f218dc56b085a0d4c18d8459023e1bdc1b9884111f50c6e08f824191fa1b8408f891e82ab233408fc56b037606f4389861710aa047c0aa88b5233e19020aac11f10aa07040de8727064a2daa08fc855233e047c0e080230376004c2c0831b02aa0904081871f098e226a18dc5c310fa0c6a2e1c88111a2016c451458190aa467c08f86f7038206ec01080131d2a02440b4839902aa1604449887d0b85224e37b837306320a3c44088cb1081190610e8641085a116446a8855037606f410e88810dee)) (q (ReplayFast.packedGroup 6 0xde46084747a0561d1c5e74cd7984a0e3456c4cd3861a45e244fc89f1b412486490838d06f2304a665c433089a279a456c25b14bd0bee73a82fb1c691e4e4568792827304e42794cc78df6183a662cdfd1c3e37c46e980211c39330e0b1815b032d33063998b1498f715b47c04c659a86381417e8dec8ceb19d406bc0d718f50c5e0d383169883131c498484198ca21042488c40997f0cfc51443ef8bde0fba65dca35068e2bca65bc38d1f5932ce2f783f499630c2c17c8dec995b1d443604ca994ae0d1c5864a3b94ee2f140738ad88bdf17bc51d4b1393062c4c22a8b10991b445c6464ca7867e287a650c2f7061a366a64ec64115d51ede34085368dab1b543db42858e360a1264bc41120fa407a385c7510e15324653583ec991b20941df4b97972e3f92636c5071cdd314e5c98f4110892be62bb856f0bbd2a360998c6c87db333c1f685ca92432b441bd8ae8852f3c645468f1912420a5a4a4cc5315f124fe52f88f6912344dc2dd889091371d5c44d49358bb2252221ec3891ff5008617b802080d710ec03541c7803a071a14ac295070610f248cc01d126914062808918921f40a4487490b803a24fa435c56f10d5223e447890a991700746c94a27803a4452471c01311c5232600988c88ad70a1c513454f833e153a131c0a304c5127e2208f9e8587078c2b541b78586127a095c1b702550cce1cb833298e70adc3f2464b8712192a1b0c3a706c12a662448a988efb0aec3be471583821c525ffc49920d10d5600e835495db31cc2878aec8fb740346398ae486930d243ed4b0380262ffa4d9c9b316052eb670a8d8b06223512581c989056e2c0a451c2c511451f0e3e1833f067a28aa3e1ca5b068e2c420aacbad02aa0d1c52941e983d21f0c3324c87864e267445f4099813206f41914c4b80723c12620c48d1cf524c66208c4b067e24c2641c3ab23212cde59b834b14552eb60aa8b0a91ef267447b4ba786820cfc5494a81867e2a02534cba714b60cb45344ba7866e0cfc5d64a63974e0cb419f8a6298f7036c0cb4c79987e0bfc8834c778cae1bba5ddc7570d812b4e56990d1070a2eea569d0d115a531d64f187f898e7144428a8c5a821f0b8408782e289c724b40c884e30a6131c61438f350ddd2ffe4678bfe98db02141364c659cfe3db4420495f92120efa488c5d9206e1d4c4af901b122225242ba80148a8b15141df4c638eae244236ac0e30da9318630c8b2498bf21ec1034c5d87f2347262cc66b209d315e47f86bd1ebd168e39685a2947f0f746d4434986920d1c51f456b80c615aa62ac2910809314e1a383491501314609c84ec955b13e42858aac9897288c55fc34b02d91b762848c4a887b0ddc1c48abe826f0dbc09b843d06d513c636e84f0989b142c2838aaa96672ccc2818aae8d1319ac3444c4b8a2a2aba620c33d069205b2278c4f109e6125c7a64c3b8c3235f2618c6f7002a1c22082c037020930b60168e3098430eec26742af803a0aba602c2811c3930061d3858914be170c5a54b6b8bea0efa543c5f5219525fe00b82029263288c1a08a2e855f0abc70949058b5a1aaa465cecb1e711b6e2ea8f2888cf3004540833914c50d7630a8a86858318fc30982bf9e021fe2157c01d1d1d09f6468832684e7241446583071ae5087634a90b88133297c193408f80623b8c10e401d81320ea400e8013011e09cc13791290c320afc2e985cd0eae1adc29b8b6a84e325bc02d8aa8843b20b410e409984de25fc00ecc21013209bc139808f055e0ea41ae823d180a24c400e86db04e242e40b4858b098e118c74d827c855f026413782af18423014160846704790266137808f013209cc11b8b76984330148954c1b8bb23ce2566c66b1599301604785d9057d2ffe2fc858897eb190c11e4bd9a28628340768a429747166437d86f48d171664335868a973f01fc2154b998b363f8a5bbd0eb1e6208f2321c5b10c852dae486839c8fff00dc3ff401d803a01f482887368db70ea45c98623003a1cda0f6c16903d90af62cd8f3084e30af408e82708daf1b5c36d858e921b0e941df84af895e243213ece7304fa36b22d1c5f90b452d1603f8325162b1cb458a408f84de2d0c047435d8062447c87e835d21092d0e01890fd01252d061098fa09677133c594cb6f1e712c562fc8a5e86bb20b42c0421d8062447c02c408f86ba09cc1378b15043a1d5c31d808f1e61087610e8d37069634fa15fc2bf22d12c5610e826f048e25fa57dc4c300e12b9e7658fbe8f9f1d5c3e748b78e4a22da4c7cae715322a42442cfe30ae24282202c05307ad0e8643d820286bb087489542bd99e609f467442758dfa0e8210ec405043a2bec30c835d110908762028afb057a0874768821d172647cc13a435b8e5a0d6c19346a5809a08221aec0170d490876137827315f63dec3a9835d00fa1d5c20290ef162a3dcc8f48163165208744c74b2995f63dec3ad875707520a7c8ad8196962b2bec2028f7b0eae218257dc26f080a44a20a3c1471341263e13782bf12a20d2c4c74aeb8ad6082256dcdb1092236d2486c6d70b111a96006890c8a8b15143528588937f38e417c8d6c9297255c19b89be84230844268440592960ee4202894a959b1964254494d8072024a13accff04ea2532543c0151229289e01c90fe9297289c543803512952a1e1378a27051e) (ReplayFast.packedGroup 6 0x141c5ee850f17ed141e283850917c525e614f897897771a645dd4a85950a2a442208960831f30c482d4183831e060a4d9c9b31b592c5635e8b14804309ec0104b6d87062db2470c57d18c521ae009886a8383070447048db8cae236a47dc1bd11f5168e39985a298630a2c6384ba38dee315a42ac7011745194601b885486371664328418383060c6a2d9c4530b6524ce03f893289e31d44618413f827e13c24d3c9a716fd364e47690a51d3d03ee07d80f9004d36460b8812f026a121a6c3c355054e268a06dc2e505c6036c7a14d7f803a3f226afc1f316dd1a8e2bc86a3169534e67ea81ff0e6623da2a3c1e300c6151a698cd7f02d923b66af8d3911da34c269cc303060234e239ac7270e69361654e844b22d12e0e5c18303060e36826afc30505fe0c1c6af4d4f9b0a353c1808e049b0b0c0c1848d429aff0d2c5214b3d9eea38624efd0e9109a247c04842039d4a211410149a5a1ba277a38ec71d134a2cf26a5ce211a96123c71348e583ea23926bec16102b21602504d15d085527ae222842f088e27aa38fc71f0892112c5044429814a10a217dc2fb1b5935e612c8d5c9aef41ac0e44d7398860db2030c02d00c12e965999074861b0c344fb4a05940a39d24decba513792cce5c98b3287a7473405380ab07a50b7e46482df1ab92cce59991f30ada44b248bc4c11ec5219e2148867122d27fe4ff85ca9abb229c15249df9d32113422489de8a972ccc89b41098212152a591c55510812aee55d89f68a3b147470649e196460b1416389e09ab72e4c66788449aaf383c2468e0c854306fc0fb82a111f135561658bf29aa3022c0468026964726141658b229a7f2f2c16589c298df0bd46588d86988700dc4d090a501a20da2553c375154d2cce5c991f3119246fc1524b2587c60db41b588408657422c79b80cf065527e6152818d032627e2331c2a711920a94399872f114e034c3314a73914e2132502cd2907c23a0a497c375070e29ca101d13704062c94026842a8e3f28142268c6e814b029449746a1955a2cca26ec72718850656350819518aa137438f4a01940238b269bcbcb089a270a69ac00f20a526362228447131934be4bb837913ad248683f89209a570d2c52b4d1d9ef21a4c1b2c65f1fed035e0cb836501ad3396562850317b52eae3688baa9827304c6d84cd38a22143c5584c13a3ce36d2528c38706ea304a32eca5106f629821b5d07f22da0dac1b4865d19c9328600d8bf69403328471f47358e5a1ccc39a8544913f334c44f462f940218ba669ccd31b720c3c69a4d178be63c02687c15f11d1331e58483791549246648c8b10980f18842794bb58bb23c1219cc33906820cb46034b4587f2390a0cac18d032a315252fc3eb14bd0ce60b6833917512c56252904e856710641594a93998e147a53ac1dd0e1128fe3a989ae901f020440749b3947e33ba36dc0d30e25158e549834114ad079e0f3894a87a30f441e985770ac5085636d82450429101626283d2842b101458a8459168a1b6c3ad8555203618ec7bd8413176a46444858931122a0d7426284c703ca26cc6158c49021a33fc44986571d2208543778a751ed20c145674bb5a29e11f42628860968b1b6c1228154962b18f436dc6db0d6e2d1431a8b14968b101436d85d9098a1d6c8ef863f1d7e453c0aa91971677085419a833f159d2c562ec81e5074e30ac624810d1a291b6e36d8af195e23ce24d7c013135d2bc65b784cc921b242476b474989661d2236dc6db15e218d420284590eb6004c49885d50b9e08f414581d10ad63ce44868b3b0a4e022c67f88bf162a0c8c7848ecf0ca52cee1d38013210602443898b448db724c436d823c95e310143ad863f1d7e3b742608ba1229e465c5404405880a2cec3ab88a395e218ea36fc6fb0d350d76009861306b9069602d81a91e5a0692218cbb512a50d8e1b186de880b2cec2ec85cd1a1e0e9c6158c490d3e2dbc35e818b030a064c086840503b6345430b86351a2e228c68e8215159e10c47b991649a3b18d41d589dc9a2f2cec68783a718561a7c624810d1a2a18d42e6818503162dbc20285d9232e055268ac7570026226c3894d0f967617640f24d0b9c0a380c3738dfe9a1317bc77b4c918962453a57fc4c3159a3d8a486c0131a1224343968afe95034494540816c973f01e45cf4089811232425b5c16b1fb9262e82f8b6b2195110e223844313152a76685833f15390e6e369839a9a1705b41a58a5a953b0d0454e4a259f5a2bd2391c72314493426009890d0e5a3fda680c67f0d0e1622580c54d1d620cbc809809d160133fe046808b11ed2c1e34a809093eb30ac0f24335866a2542451c8a313e911fe32c847e95ff297c510c261012108565108215045a33e2510cd07043637024facaff13090cd615b8a2084c301fc13085f883cb0cd40f28b06886310c44fa898a83ab07540e546df8bea1b7a23ed1f308f932ee2d784048a9f3a8465d8e048a1b14342a740a9885202a47e545b78c1e162223ecb6f07a211f42db832899e7188c6794cf7930a112c5904cf381560ab2403c5b1100d0c9652f8324949f2d2c3f641e5867e079219ac33d068e0cd45274ce990f63f2a342cfcb00321a1249ec6b90d6614dc335893c99cf0bc46c34cbb860e362206bc0d705cd329e65d833d194d28062268a0099b3128429a4c1195ca))))) (q (q (q (ReplayFast.packedGroup 6 0x33041df86fb03ba30640fd876682e3045c343801311d61d5403782151ece18ea042c823022e04b4199855f0eaa14a41cc908d02e21c341418085236e26bc2cc812f838a0a32096c1170026208c199855f0eaa14a40968399011a3dec0b8870f135e166428f87110b6204bc033412d8a52208c1998117107218643aa83a9025a19ac2bd83670026189c37082ad20b609ac106888f079e0ecc31d90e9031a229c2d685d5209e00a42c484990bce194c2d9801d0d6b1f9c70945b3a20e075488589bf220d07562ca81d484d704b408b861906ce1d5431d859923da3d9c13543cf876618641d4866b0f1618ec6e184c112090d9e3aa85290da62d22096c7550a521c3c38383970d9a04b4156c83905cd04b6294870f072e045c1d48b1d0aea37cc30c8823025a0ab40c688cb042904b6294870f072e045c1d48b1d0aea37cc3aa8707111e1864426863b03260c9c4034117904632c400983330abe1d54294812d04ee045c8c08399211a02340b8870d1266063409886cf08560f3c1e680151a02133213bc5290d6a09da08bccb110460ccc2af87550a52045c1a28c1902e20a0c7ab893311d206341b380390856215426084c70eee16ca42ac529022e3d5c658833310461d542af817105060d9c5c988390666045c1a285290eaa1c34366848512660ccc411855f0a5205c409988548b67369c61f910703920c2c2d94855934635141ac8d572381045e4118cb1025a004c0ad8d051196215408b8355082e196e8c88a80822f208c658812d0026341442a815b119620e41cb909d213e1bec065855f0eaa0efc4cf865b18aa126434385431a06020c6618117064208fc4fa4d03802621144d19049232233045314c55825a1bec3aa83bf0cb632c40098d050999196e3aa88230abe32c40ad812d0df6267c0098d050966196a4cfc4b718a904b6658882306661d54294870f21922c74383837307320e5c35a815b13161b4436688391a12245c389873f1082267c6818419198644c42b68f310259340e4cf80130856340c01c812c9beb1c3c386824b0b3a07726f9c399219537a62bb856f10e6235a6d3cd6d1ad20fec6b14bf199e22fc20e4c1c9220d32c622f88229197157c01888f490c31c1c6f286cf0d9a163a35ac3330eaa14a439880f5213e1c1a096c6d517262d5c4e38b8b17b62f7c0968bb689bb369c0cb433386661d54294816906e224ca199c8231196022c0ab803706660e6437b855f0eaa14a484682770e1e1c3414184a50496316433586d303ba42842ce8c870d6a137443d90ae8d6b232c1cc85290e1e12942ded08721e113761218860880b32c426643a1847e01ba199c5290eaa232c1cc870d0d6a1a0426e82770dee423429b88230abe131c19986bd1a6a171c20290d70742409c0fb81fb210a36ec8c88a628743428c01b8157190e080c1d08f7b08bd101626385c70abe16f420284190846040a35ac5291de6232a26ec6b509b9232e46584c716b137964898706919705a43aa85290e1e1c347ab8277094a1b4c36d88cb099911f623e87a49bc3083403783528b6705b451a8b5d16a62cfc2d989948d1316641df89090d11377601a823b2375376e22c8ebe9bb304a47c847b783c6018c0de87b6820b05ac0824dd587ce1dac3fd849e9ba708e45f74dc98d3e2f322d9c09d0c1a0aec2d942558bd609524fac9f5126135de2cb8d7691a71a744694dc79ce6399c1fd8e6e9b8718d46e0c50518b136f63ab835d0c7525464c1833f12a120162d788049b7711dc4fb4db9846e08ec10a4065805a019218dc55508b90bf635e831a85af0bf416b40ad808a02b2522ca45056e2572650c18d1a0525fe6ad897f07e91d2675282030e9212fa0a6c19b029928066508a01003517ce48b84cc89cb17cc2728ef696ff13048b64b4d969a0ae45bf4db78aaa33c2449c4a90962224a6d3c4b50e05368637588c31c51367671286e91c4d0d8e2e18363077d297e52f8cc089d31af42744d9b979e17fc5e5489d8da61d54384429185220f5a274c811209d0646215808709d20642042c085032217d444e4d979366364618382ed1c75199e3338eca97eb2fd41234c83990602da1b3c3670321344e37f86f903210d9e1b3898a9a2306f402a802687371c1c1cd870e9a1f1af42f144e989d20fd2125c56d0495341647986de99e73d745f94cb18e6a12fa570c3d31ab51d9e3b38ae10e1d2d7e17e8e588ecf1c9c396909905051cae6588d1084ef1cac5af41c984ee0a046f1406183921d9c03047779f7e0ab4679914e8ccb1ddc3324d038326038405240219bfe389c7128df300423752662ce1d1bfa374c13d8cc496a3097c1464acf82d2411a4d4cacf135110de21b8b5099fb0d444c9848681ef068407b44e789ce0fc2580c1a91601317662e8d26996333f46828d130042340a650ce511d163a2471e80211bc90bce1798d4098e307cc5f74bf18daa2fc25acc83902052d566a18cb11b112d465aa8b3f16b2135c5a84c63812a00dc6874bf19b16351486d8dee89db194c2764b3980f202b2444cd910951221e44488868cdb2e744de866d153d006e00d8ca095db2c4c7d64ab18c323e0a081c037020513e6161820a8037006c27c8bf08dbb1b7459c8ab090fb0da424e887c8fb71f6c8068aec9673142c59c4c5781f2151a567c2c5159d26a64c182b1135130c615b8b948a0f) (q (ReplayFast.packedGroup 6 0x2e5407bc44d112d02de05b81d3050e0a2c009803703d603dc06980b7006e3de417388a501161542010c03700422404010828b01f246e484540f981a602dc01b80f91ef20b9c1b6808b114903e605b81d3050e0a2c009803701ef422c0ab808b1a3a315c793893e80430a1c1458021184e310a010c28b050e02dc211847701a2059400981b501f21224141836d02d6055c0af808b18ae0ad40108583048a1cac2df80f70dda1bac71440f7978227445fd8b9514c20eb43be844d02360d341a78c9b01ed0a0e8dc904681f30a2c23b80f9176e0dec1bc8be3158a08be0b5870e81f3108c01b80f906da05ac81e851c81f30a2c387816b0fcd0346145828701a216dc82340d1850e2e4c1478423016e074c106828b04de00dc117866310d623246ae910f0caa15e406884f307ee03e46e78dfb1b7e21643d78eb716fa2ccc6fc40f9845e0a1c05b81d3006e23242bc866305be0a2c1ac828306da0cac07c4359806e198c153910f0d1a2dac7ab422f816e0a1c5c984230516004c01b8237046a2404038903d13da08bc0b58157025e194c1ac8b3323221d1a141c013036a077414184f10c660e9e30e83a689e7004c31084f30c6613ba211c28702ca108c5c9828b006e411c0b58157011616dc81e8653075630fa2dbc15f02d600dc62b82b51ab903e61228d5d01f21af4346432b816e06d47ac81830476008a05bc1e512623c54789869f195a16dc05b8cff065516de01b890113da321a05bcf1500de0594143828b18ae35cc2618891016e27846fb447785d60c0c71d422f90fa029c117416582ca11dc01b90470116406c6438f39208e022c0af815708ee00dc3ab85b720361f3c012863b190e225425285bd042916de01b8bb488ef004c06981b51e6e055c0af808b0a8e160c10a44238846034c4fb828705163cdc68e85470b6e458a141c2831eae14da211c013036a00dc823815702be022c23b8423032e009c0888dba88ef064c4fb847704a2458a3fac7270e5a1ccc1ed47e7a106412a3e2c16905191e8e0b486108d933edc7c38fc0843f087c3d1803e85a31b241688bb0874342141c5c04907410dde5b6838b16c20ddc5e0438b8dc20e2c87c4369826634741b447b782763d0a3c5c78b228a2a923c5c0e7146502662fa91310a6e18841b18098845f1ff4432422d845e08b468c47798b9e091a08fc237023d1dde00e82231dbd1d9e2cc902e8e7303243bc811d01e5185600e80b30c291b2e0f984668d671a7c656461587ba3b7a2f9cfbf1d962e920c1c213008a00340c1815f0b010ace0b182b3198517463768e7e8aa71d4c894410f9d9e1e9408744018b321af425080ad0f890f6e1df869b10e62302097c0ab073204bc79c8751183e0e640978f390ba21b3c3a8870d03ca154c042891109ea09a453485131b760f6c22488310fea16cc1f284008ba304bc0f28f390aa61d448c08911010a3bdc6dd85b388ca1fe22a9c67b0d02238c05183990dee237c3a89181015620641d3858903ee23f412243a78d9e3fe2097c3990dee02141d3812f0a5646e434382830d0624c454e8cff03f634040ee85750e1a1cf42898d850aa620d475781f322d2080404e907b017508066988341067e292a097c08509a202ac1cc86f70ea21a7c36086810b661b4c36781dd0b6e07ec100812e8b6f1a7c67f412f87321f8409745b381561d4434f86c10cf61a048c083a707321bdc04283bf105e2cd43338c9108f9158e2b18ba7157d15ee32b86ca8667266461c40ab87320ccc055857b0b1f1bdc3a885d10bae29d22bdc399015646e4294c08509a10f3e28980ba876709044fb40ab8d7a02ac2cc85db0b6216b467f8f3886cf19ec2c7436190ce3c02199c0ab1a1e0cca19cc72718050cce1cc899901560ccc19c828d0ae6166c08f82a686733bd4055808515f2119477b87f886670e64387816b1dea02ac0428287199e11944d2889f14ce1fe2056c6ff0df219ac2db40ab8ea6460404280ab08ba02b42ec8b05234631d2056c333042a3e5c0564333810a02ac22e88211f96003478280ac855b3f647af40ab815605962cd8db9038903d677b842a81570ab4199852b0c2e1d4c1cc80f5015637047af40ab855a0ccc07a816502ba022c30b83990dee1b4c36784df0156065c2158927197502ae055881c8667185c3a9918107321bdc387870d0b32077449985af123e10aa156c0ad1b723c52125c59904961782056c399055a1ce430c8f570c2a02b40b2815d18be016410a40ad87321bdc4cc86130c2a00547ab852b0c2e1864146917704da05940ae86cb0cae413c123823f015a0d8444a42ad8ea60e6437b82ad160a18ec4d7890902d603d42958dc31ebd0ab61cc86f7010a30e4156852b066609ac47f85cd00de24a410a86b30f6d0cce2e984d0855b30e43a983990dee1c3c386859911fe09ae7b3811780de0852042c755022e004c042826b0d7a1a0413bc67b041d09ae08b85290eaa1c1c04281c9802604b647f91b6810b14a4411855f0666045c042870f07321d5438386cd107215ec39886d1219204b4065815b0fd6245c39f8841067204542f94171839230fa042c117010a032c8428171099a14a441c812d002615ec3aa824b1bd20f54780912f14f21e94105821482e305c40428839025a0d9c82482771e72045c2bd83330a5212642a18f0b0d0e004c47583670eaa) (ReplayFast.packedGroup 6 0x26be0da8cfc933f06d45834195836a06524bcc1b51a291b6e0da86da8dbf06d436f447f836a11fa4afc1b518b10e960da83a4920f06d44834959836a33a2331c1b50cc525160da8cb28e0706d4381493d836a330a49ac1b5191917be0da85ee87df06d41f74933836a32722a2c1b50a8909d60da8274925f06d45664643836a190a493c1b515d523e60da88f890f706d443d45c1836a170234dc1b50d351fae0da87ea8e7f06d439f473b836a1cea389c1b50e251bd60da86f48d2b06d434a4659836a1962335c1b50cd5243e0da8bfc8c1f06d430748a1836a22822e1c1b50b8503660da80d88b0306d42c04575836a15d229bc1b50a6d14160da8504877f06d41df4197836a065a480c2cb08aa3eb226ec1b509b923f60da80131dae15d468041719e0a00340b84625836a189432c48f581da23ae3388d6e91d30bb41828d5291cb0c1c6b7437d86fa3562471c19319d9232e0d08ffc81b7036c7b542f785ea0bdc6b74737836a1cda257c72d095d003e00788ca91b731c422e48cb803e35e2464d1f3023e346a461c8e5121d221e1399057110d23065c9845c913f130c333489da036225e0da875312be18ea44ac01105b2321a448c6d31315172e53b833f17890f4620883d08437172c5044219841a01bc10d82190462085c6e642198436349410c8cf88437341c119821b1b8922060c68415180d21f61d58e448153185c7f280a890e7175c79c486783e6251413448658b3a0712178c1b505e10b7e12b82de82fb05f42b047cb8c8e123c640425d84be097449f4731872a22722d2c9f10bfe27ba10fc5a5043d14b60fa8d5c88ef45dc89e40b788ee02da278ce1b1c3e42dc6a344258c32369220bd03308c90d4650580ed144508462aa8210826b063409a83508797155425084cb0636105c2118555094212c425b83cb0a5a442435e84250d3646dc2324425894244242128731194a1c1409784f120be17e2296cd130a591a8e2d88a4e8d1706f446786190d4631822d4c4b120690b5e31b86350d1509ee374827b05ad0d3603f8411012211741a283f085af0d3416b41ef808216a410b81ee85af1f2c16b48558dd635d21f0cd6b1aca0f8467148518a9e362444083052146350a411c60d05391df62aa816f0ef920760ee870c812f01f40b78289012d1ff6182822720851f9e04891770129001e82180071859031e0638649212d1ede295852322d9156e2ad86ff0a691df63828cd88ef31de429a852f09a232143a8827512351de62508cd90dfe1be464283be80030004030474783063e8239ac3110b26191c2478ab307b119460da86508e371bdc3db4183836a060a27fc4ff1bb1035e39880d68b6f1d542db44e78eb6376a043c08709cd1bb602689788d4b0dcc592468594420252331c5991279197e34287ec8cbb057c4ac43a98b32236a150c3a905410e963808a92826f0e9409b40d78cbe035a30ec37318dd08760da821c8c07113421a8c1c8b7b1a0c8ec45b78da245aa056c5d5074a0e5462289af16a202b22cfc59f067e29122cfcb871385160e3a988a2887f2f245e1843f1385103604f812907ce05343c187fb103e103438d88508aa346dc00987530e0e19fc107451d806e05a45834105a332041460944f396fe3c3a26ccf5d1791129e8e18246856b1cd415a443b94fa257422a8a7e835306a478e83ce865f1144808832e8047008c1224083a0de13642bf8083090a439406c442388220c6a08fc59b023d0fde0ee84a687af131c2f143ad841a01ba1b4c03122750d663ad8c3486470dec191432b98622742191cb85056e270218bc92f0cb90bc6842908f008a011c483406383c6018c838804d00a2241a15ac699099d0aa63418afe8507217c73641eba0c610ec2288bd4831f176426841658d7a1a2a029c193064e1a9200dc095006e024c87e807f0946004c24d80cb18a206d4631819321fe05a402984a5091200848dc801b0f0e180c4f48a011a3a0c7410a401b82d200dc049807f21fe128c010801b098e059200dc4a502d246e401b809300fe128c009849b019631440298021134a2e0c00d8e6e82e33f2c10a40539b46014a07dcf8505521de4105405381f601f401b913b00a6128c010816582e2337207dc0370125014e26184c700a606d463180cb08ca11740c9903f0c6a10aa029c4a31b46051c0af82b5094a008400980370b3e014c48a891321fe05942fc80a501f5014e0a3815f02ae130c26381b500a60f5c470846482cb004c48a8913085617e407dcbbb074503e66858da11b3903460888322804315ac010909517323f8c2b880d101f2076487581652142004c01b8f9501f624d448a809301a205a401090951a6a43a424484c7134611944d28cc482cb06d40ab815f10f605a401b8c2706d23fdc0e0831d00f2035a07dc1b502ae057c43d816b02d21c3c79c8cdd003a14742b180fb00fe1a5418e8c3f184e0dda07cc0d102be055c0da803711e903460108094816f37b41788e04804302dc01b9219094a008205bc18f016e022c01080d102ca004c01b812f01f2428c0f58b85177a270418b8bc083d70dec530834b066e05b45d988bf04a103e605b8021050e0a2c07c418f804202dc21184a5006e24041758dee81f3309c07c818e816f108c78d402181a2108c0b2828b0042380c70280b71bda0bc4823816b0e1e37fc46189d117f6))) (q (q (ReplayFast.packedGroup 6 0x1e4c5ab899518162bca1e1c1d90672266451389310ea22244494436994f61342199cd8d1a8e2cf470f42b39aae3512117c169045d09de3db8cfa848710640cb422b887a05ec32541f18eae1a040098276839f126481a413d80362d62081c6212262241c29840dd920e41c2052c5990cd6162204bc15b0565020e31b88050822005c09e84b70795000e04180970b32000c2d786bd01ba176c1b486370c6a335466680130cd616241fd8cbd0bde12dc1e84003800632e204bc003197203740528057012e020c29e836919a2323c666822b0206332424c84b10b521b64241824319263e3c65583151635040e66880a5012e323c1158591037e322408180d319560bb41e18fd72165040e0418c89094a040a0dfc305023a03242469042814b000c63e8fa71971025e041909f195e0eac64f4093806e03547ee85470125000e0528cbd01ba000c66a8083012e126417e86bd0b3206fc1fd8ccc837f020c24c86550aaa1df418d86f90dfe132437b83f28007335406e80a5197a0f143f487e30f421fbc00140a5812e02940df8a750106126432641bf80fe43bc04b80830a7e14f41d68c9f227e324c53589d300861fa464c8765051207c41f6831301be3b8204bc0971991029604b80a51991000e041853f0a7617a41fd85ed07d2333464c80030efa483c2b58caf1912323c185848b039d029606e80a518fa0ccc3f187ef19aa1d7c42180830932195429e8539193e1634668859905fa0f2465e83fb0bda333464c855506361be437f81bf18520fce41783f287931394041849901ba029463e833308261d7c4218cd5193e163466886550d36413a052c0dd21fa00c404184990caa0244052855f210a421c8a58580814b0f2401890fd0122004c04184990a7614f429c8c23186e30a422e8c2f0a1e12d423d8ccd014a241a1e4c03121fa0244877853b0a720e640428c2f201e119204bc08307923224252809687930f24064920310161efc4e98c93078a020c2cc86bd20023d9c63e8cd5046e047464785950ff90f164e98c930a7e33441e28c7d1eb20e821e4c0dd010614e424480971912123466685550efa32bc18082f118fa047452d41cf8792073a245c59519a90f2604180dd0efa32bc1408cd4812f122c1e1880b101a1efc3f789d3012e324c1e4907718f90f264e98c93037a03749078037010614fc29e8041208a0f2466885a10a3e166435e82fd0bb613442668a3f0abe22f428e448b81c632ac0698103820632221f9c4b3077d0f660428070879717bc1f943c38c9e033438b43698796020a199c53f0a7a0f0a041c0dd19b6020c1b48333091233546668491091632246648021191e0f643cb8edb21f632ba1ecc75f07b20fec65e43d981aa00dc89d861114ca151c65c89d319250cce0418cdb0a7614e466a8ccd0dce0fec65e807f06661e5c4138517028618440488095191200e413788468667336c66a8083199a0fec65e807f0dce14ec29c83330a2e050c3088091012a32241ec803904de217464787a1109d0cce66d8cd5010633341fd8cbd06d220ac41487a110b60f64010861102d20cca1ecccdb1012485c664875f01ba33540418ccd07f632f41b48c8907b2299465c43d98a7e14f402083c90ace0c2443b43698026020c06e8cdb0a7614e466a8ccd18fa1b9c1ec83fb197a01fc1b48c97242a09bc65c8143091e145c644882710561d7c3d089d3109e324c7ac8c8e891f14ec29c814302ae057c28b8581104e1f7c4048097242e02fc66443d998fa020c6668cdb0922122c644904d19910cce90f8c8e812f01fc03e8a768107336c66a808302de32bc37486f701ba483c64485550a7e14ec29e8539193e007404b808b011a0ccc6278c6b18ce148445e8c5b120e123c052847b19910cce29d85390a4602ac4fe8333059631a204bc53b0a722de42918b7a810703749078c890aaa336c66a85930a76025c018803918fa323c39a85350dc21de43cb879b101221241ec8cc9010632f42f48c9f003a29f23bcccdb116a088c64f4735a41e322466d8039191e335429d84970e6a332204bd20f1912335466d853b0ef2125c66483d91026203440487a10fde215c34b8caf012e32642f68cbd1f3209bc1458847909e323a3bcc0dd0aaa14d43708cdb19aa164c29f853b0ef232f42f4809100e60fa43ef8847012a09bc53eccb50c0d1de606e855508261de24e9c53f0a7a274a53bcc990bda32f253accd107be31f2532c4b107a1294600e82230395035e39680d7064d293e01c899e94970d1c541461580821852523ca51176e0dec5f148458e5e104c8bd421b908a086a522c75b0c7528ce4f1863e925700744954a218b7e0862504ca91067e2f7a0c4ca8f03122b92500ca29067e2c324f8c9f114ca0cb452b49f1867e0cdc5d4495f948e0cfc5c542f98ea6257a0dcc2f9037120ee6a589f1107635221abceef06ae049c57149f19a9612342488e22836b046c08e8c46826b06d409a4083836a020a082c1b502091de60da877885af06d416b451d836a147204cc1b501311fd60da87f482cb06d40b242a9836a0aa207dc1b501f50fde0da83f693df06d46be42b3836a0aca407c1b5101d0f6e0da83da80b306d402c4401836a1002344c1b50d11023e0da808e85fb06d417e4291836a0a423a4c1b50e9127b60da8dc286c706d41b149e1836a2fd24dfc1b518bd) (ReplayFast.packedGroup 6 0x17542e7801303e604fc1df862109e63b2c4d7413f83e617540098cc109660c8403e86ed135e243c45086c9027e24348f481e986da30fa043c57f0bce11742af820d00fe209474989351e1607a425980870d5621ec0f983210fd507a6269807f0c4e13bc871818d012a41c404880fb051a00a418986a9063e133424483491c720bb40f48e78869307543708ce0859b1b2c2cf426b8a2a07520f5c2370bb208e413581eb006e006c26884cd09ce47cc1a491970c6a0b321a4c75b006e278c51982cd8abe0a543ff883921fe29cc4f041eb846e1764823816918ae022c0f5828c852b00dc0fc81151d961a540e0426b8bb22a020f5c0370026134426684e7117a1bb47ee81ad0ca107360f5843e82fb2d0c0e6824b02fa128451f823b094a126435e8599051a45dc89e8c19210e27ec16b87871172133a125d0fd059a44f20e6c5990d7a09aa0bec6bd04960ccc14a81cd09ce441400985990fea1d6c2e780130d7a16642e085750d12195431a817d030a101214ac1cd0eb608ec00986bd0b32155431f8a331dba184c46783330cae00ec3828477168e0a546fb424f85da159412743338bb21a3217cc2f90d190cbe1658970863327dc12b8d7e85e7331c1c28aa68587039c1c28d5884db007c16c826c852f36e4107428180760a041ca80948503195c01d915e84cf0b0c10341a9813a06a20b1c013119d023e147831911bd00ee0b1809f025e023c009808500760e5c179832f04ce118c49888f30dbd099e140832f00de0d4c498837300261a0433d86df11e6237c14b826710fe2892197cc3906ba24c2179c08f013e0e9401d4281802644a41d2893a8077023c04f812f002600ec894893b17461664135403b813e24c4047812f00261d4434186810cf600ec369840b07b6237c4cd403b813e01bc04781630d7a0d4c33d875100261a04107812f010a00ec5798b091626246201dc09f00de023c0b186bd06a619ec3a880130d02083c77d8683025e021442884f705021be45b483db11e6118401d428185fe363a0dacd2d1a9a0a046ac4003800606d2175c0030f1d09de001879083bb000c3ae417380061e32089c0031079027e13b81dd02e6023c08986830e9e3ce48b48a8108a222641978fad013a027c1c1820118e2295213bc08f02261a0c0428a9c83fb1c0437d83be83bb023c0898683025e33720b9c12f003a023c089868319b9044e2948163011e044c00986cf06ce1a040ee823f048e07f48424113811e044c34d4163825e416c047411382c60b8c2d5808f0b321cbc394873302261a0c47e86f48227023c0b1811305c61cbc394808502e604bc1aa822e82e727b423041638226023c1718599025e0d543948733010a13d4291870507de416c0b5883902c6102c513909d04ee1fe4212843682c704bc0478013133617c4865857b11bd044e199857105d6044c0b482f282270bac0b1815b0026023c097905b0c3e186c6808623069224f40b980d90e0644bc08a8113067627821a4c08f0026187c30d8d01025e107c897883914f10bce009808f025e187c30d8d0111e60d54175816f05e50cce009808f025e187c30d8d0111e60d54417865505d605bc0b482f38566158a175c013011e04bc82d8623133623cc5138cdc85c704bc047905b22dd0b360ad81630b02421213fcd8b005e351213bcb550c3a0bcc69642658042247a117ce130203382c1fe8e0e80770bfc17583011b1a37c401d8d46811f04bc080816b020205bc1a4822f134602146a783390c5e09fc042808f06920404295822f13460b346a785bf0b1e05b41718a2702ba099413b8d2a85c72d6c59f89950d622d72166c22f010a0d244d18d4f0c5e0ce4794859b04ff32b423284f0845f023c48881010a5614a2080c08f0026021438783c3072e04041178ecf04fd08be58e808f07e608bc1a4801321921c3c16689a3175a021437081430c5e119419941018692004c04790c90e1e2c74166839707860fcc0808c7f05c6204411f410187e608bc1a48013011e43243878b1d059a268c106810087e7023c00983f307863ce21f9c22f0692023c009870f163a43241e18397059a268c6788f290ae200e41f98ecb064e321c2b1810d00fe12a4897848687e73b3c619856287db070464343d1809609121e5c23f20ee091a1a4c34921920f2c1a4808f163a2f321e5cf390692023c1e4c01307871d444304349869220841a483c3084e04bc0b78523010a3a6c1e48039107215ac453899910990f265c18d7f1c2e37f46c68c051b010f0e29190cf172622ea1a4c16f011e3cfc4478f5e859b09d44868c3884ef09dc678410182863c445f8408f845e023c08087530ea2178a080c12f07860b3404783490e0e0f243678101003a2eb41cb8085219618bc232887e8793004c0968930869305bc1e1408f811e1d44498408f878604bc1a481d9011e0d4a1a4c2cd003a04bc0ec8085078605bc5d683731622432431d8aec859b04bc16691290aa6242c09782cd22520d540098349078b04b439b42cd87860f141668f730da90b361e183971d9e33ec042812f07860dcc1cb8ecf078a0f243e887c718660b321e4cfa5067a2bd2166c39716ce0dcc1668ecf1dde150c5ba43c587860dcc0978085132a2d6c7d287d9106e02145ad844b09a90f0e3878523237204bc0ec883907860d244cc875112521cfc36686d305ce)) (q (ReplayFast.packedGroup 6 0x36bc6cc8e37023a219c17784f901e60c4c332408380e617640008db90666122404185951b620ff416b8dac8107176416b85d50bb22ffc00580011b7203f4106808307fa36c46918e77060a04740784083800236e47378dad0016083401e8f710f3e1dec01785d50bb22ffc4f180fd0b9e004c31383fd010639b4690863705fa047418280a5091200142f3826a81070ff400580fd0bb208340df82d71a3d01ce01e800b000236e407e85d50bb208343138e0f1b16384c683859500e6020c5ff81bf1c19020e00580e31b7209fc7098d8b007a000410686270dc200ec51f81d523d217ac6e840739b161654071827f03961e7441f8e15175a010e37388770ad2075201ec00b01c600046dc80fd0baa1764106826f003a02547078d8b1c26341c0a1809f0b2a0c1408e90bd037e1e7c706877b17fe33c4002400b9b7200f4005826f003a0abc6a2803721fd00f66dc80431a65002e07e800b007901860ea8ec30ba1013e749828d227500f601e84e70eb6000407e85d9041a35146718d6d146600b42ca8da70106072c7498d610f2e34f475a81ef010e34ea01ec0431ada03f40218ce3005a00046b4803d0bb2278c2ea85cf041a004c31383fd1aca18dc0278589014a24bc48680fb0a0d013e2f381d50dc21b9c0b28d6e808703f4005403d81fa3514005c1eb0429000600580ad0946010c2508d6f1ada125c6b38647091203f4671802d041a36e478880010206072c3ce883f10ea35643cb8eb51a8a1554313845d0c6a18dc2ea85cf002600f45c0828902de358469e8b9320e217ac0f781d51a761b8410585310c42297c1df400b841a03f40568489092e128400080430aaa002c137801d1702384c70a8d0702ee3b6c6fb400b808600bc00085550c4e08346dc80ad0912125c250845d0c6a3c442ea85cf002601847428e7b0192002c735803d0bd210ac0ea88810dc214c40a1816f1d8a0c2c727400b815a125c25080611cf603241da8e85041a122400085550086189c2ec80fd1b72128c0178f1103961e5c404813508ba06cc31a86370baa173c0098423082a3994020800b00e6137c1df804f09a60fac07f847080c300042aa8627041a17646dc80ad0912125c250804308ba00bc78881cb0f3e1dec3cb880900c206d420a8e790c6a18dc2ea801301b906d605684971cf212840008555008608346dc8f1103961e6c424862708ba18d42ea85cf002639a42f481d51d861b84723803d02de10ac0c6892c82ef1e7c3bd8797101200bc70a80611c19037603f84df077e0374027410384de00745c081b481ff19142c4404f80fe08341fa85e703aa1b8429888ef120d00f6000855508ba10642e786350c6e1754009804f007901861888647123a115c76484d32135010e6dc8d8b000218d431b8db90baa17642e7804300c103761f582b48087108c2aa845d082a0834267807f09be0efc6d4840909560eec39184bb1b062e4c483804320e213e46bd4061803a00042aa86350c6e36e405684a11e22125c25184890baa17642e780130c4e34cc6d78db51b6636ac32380c90bd2218c255846f101a21243038ec30dc2367c5c0828902de168c271403d8aaa00f422e404f896e0efc44b8102807b44c420c80dd207d00066dc80011b6636b454b804f015a173c07f91310bb228cc3ad875313c63f640bb4001815a128c07e8001005a462a000c5cf01fe44c42ec804f14661d6c3a9801d1b7202b42508f11092e128c244820d03961e5c40480011cea3a146b78e7b0192133c255846d09a60fe40ed8e6a8003176407e80ad0912128c24b84a1009e0074519875b041a36e478881cb0f2e202409a85cf01fe44c43a980011aca359c6b683070c8e02cc00e81cb0f2e20241fc903b1ac607e4255834b207e00f403041f988d6134c0ed4001803a08340e5879f0ef61e7418887391cda02cc08e8000826b338c69081351a5105de24b81db0a4241c40bb8f4683b701fc29881f907e1063e73a8e6507ba34a207fcdb901fa063c4d9804f0bb228cc3ad89e311a202b424b84cf18420a8c07f818b030a064c4f0808703b5063e07e82150bb20b34027c8d1015a125c2ec804f0ff2063c30b84e701fe133a0c7c8d1031e27a4705418f8eb614641f7404f91a202b4250804f0ea622ac75f83ef0ff1013e2e780ad009e44c40c787f903f31074483418f892e3f64898818f0c2e14c40bbc52102ee251c0d784e1032d013e2e791311e8e013c06e418f89ce4462056c18f0aaa17643ad84e7015904d6064864720f211ba07ec135047217542ec90fd0062233479c403380663e844f780fc828312fc20c88e2827f011449e41358c6a18dc0be85d900620bc48428047030604fc26784cd0abe12a44cf81350b0104fe11c85d9165103ee18288e4815b28cc1604087803a36e42ea85d90b9e08e48f9808711a228cc3ad84d1099e27a405688b908fa238c02880fb20ba119c1d5828913b902b6268849708ea3c2c6e340878bb2278c00e82151b7217542e780130c6e0c6c0568659027e021c2c440ad8bb2175410a81eb003a278c31b831b0b9e36e422e855f0026306c0f981f908fa133449784a90b12021c2758af704c2420c056814112120592056c013015a0592130c1f3011a022c130413f8c7e11742af8659027d098600981f9117e04c43f54141877e098419081410fd504fe2ec89e31e72) (ReplayFast.packedGroup 6 0xec05980c5012e33741ce8377003a381470090b70d5e35640b680b7110a153a04bc0c90162018480d8e61004607ec0f18097016603240308cdd003a45a4058901b1ffe0804065842d048e015c06386090fc9025e05980c900c2337400e80b120363ffc065854101ba2a048c89131012d03760648061236e02c480d8fff049a3fda065c0610c7903260598f38818b416c0598f39018a02c4030823f048e33d40f18201018f45a404e805719ba007431e863b148a10b439e8513017a1dac7578f070fae0a641248c8b075d031630c80b3040245a405889e30c12018482d809d047e091c0f18057053a1eec3b9863d085a02e2061c32d146d02ce03080ac8163018449880ad800e18f2039ce890dd23a2a030c0011262000403782150b62004c03086b7018601842e9800100de085403980b10d1501ce00086b70ba61d5c03782150b62004c44d807300c202c400080610d6e004c44d87570c8201bc10a85b100a62a1c4264061818a031c03085d3000201bc10a85b10c32184c7c189bf001a2a340ef815b051901862e980ad000201bc10a85b1002606140d680b3018a094406386190c263e0c89188cf1152003400b865705b601848a981df0ed1031e3ab8641000e3f62062c00103c902ce000806f042a16c400986b70166030e1028c61100e47ac39b889b1f8502ce0c2825101630004037821501623efc0aa8ca7003a001c8cb40b18eae000405885c305b6185c891810e8163174c3ab85b10002004c46788f10c8218842fa854b113d02b60568001126102b6056800103ca171c69a869f006e0fb2056c00100de085462b801a813f042c2564099800230e45778550810f000431e408381d203b4529405181d203ac560404d84420c14812403d84ea0f0a003c04d1686001c000901b0079013600390270106000430b8f7f0e5e013422e90850636157c4888051048e15ac527818b06de07a2028c00100a1020e009804d1aa2001c0008083210e091a041c00700260134045808d0eae074c14b902700020ee416e8fef004501360038001003241c481386171efe0b8c04c804d005e011c0c1804508ba0bc4263855f013e161c61f8a4707560aca026c0070002032c04c90270c2e004c1dc875700a2020c0e98297010e0134122409f898e2114240404da0e21cbc2b58ff700420b8c7bf804d00c62454450867d187e369c523830105660c8c1954087a0e206b420b4083800e0166000824680a30a2c123402fa0e2011c09f402b9e12194a003c007004a1d5c216801311c2406c31d86130c2e3dfc360835d01ca01bc10a8c611f0601345a5801900c641c40288657213a24f437785871bc206b44a887c318f22cbc4d48b00800f00ac003809e8057312c31a85d30b9a00ac13787570026198c78887370d6e001c09685851a2e188422e831b00de157c262821508fe020c02c828d100e0e7c56781ff0286354459191071b4e030407d802f1fb5016600982890dda079416981ff1aa207a2015cb430196085455887570c762d0c41c8757002617342e986350e6e1adc10a8585010e25e404180531f09001e0158635173e174c470875700261cdc35b8621000e356c215818d030e01644ac8214813f131c22e40998eae1314451408780261cb4257898a81070814039c65f1801018646984bc809b013459c403d800208a482d8246805700ac3a3803d02be055c10a8fbf23e612e4121403da08e00ae01584c70986105c7df9027022d00ae01e801921063e9c87090270eae006401583bf0026004409888e1007618ec89885d32082188410a80e106c6152a01ec03d0eae004c870802b077e3e9c03080010b9a174c7a3903f226208543a480990a9501863ab803d21c218ea01ec04b00aa0852015c72d0d3a0a42014c00107a2008a005c86b127d001e1df86211289001614090be800300f400580011b7203f41068073005236cc73e8d2700563c447428f7109220c443cb879f0f3a1eb43bd883f00c2410c00380050186031405980b1015e050c28a814903ba0bac04a86791c9a1fcc3e4828908060b447998de280c3002c01480fd023a349a015c0fd0052349c6dc8db30bb201cc4f1803d00160834182811d00560be2021c03b012900ae244849911aa032473c402980260004014890d001636e401580431b622b6c6da86e706122f8a021c02900e617644f1803d0016038c000802f060a010c030850f1bce39fa030c0011082004c48685d50b9e083431381d50bce162432c86370eb62fdc4e8844b18d9010e0058627041a03f4000803d00520c146dc8f111ee21e7441f8043023a1e7c3bd802b0026243403985d50b9e018485880c91cee39ec3738a94808700bc021402b9b7200a478880fd042a01cc2ec89e3007a002c07180010baa173c1068627091212a4015802f1ee20c143ce883f00c2010e69480431a4501867b8879b10921e7441f879f0ef60c14017811d216206e400380050186049405880af03ba1e0c04185fb0a2a01840a8408383aa15a42f38679115238ea015c00101c612a42448db91e2203f42ea85d90b9e36c467791071b6a0ff4015811d0dce0c246d680c70c6e366449788a90bde12cc18f8904805303f410a85d900e6278c01e800b000236e42ea85cf041a004c31380830dc21d4c484803b147e07f405290710d0a0a042f380290fea0754244849919de)))) (q (q (q (ReplayFast.packedGroup 6 0x1b84356858f0bae1adc01e808f0c8a0c1c6bb4111802a003c00a85e30ea202ac0888fbf1d4a0e3c02a91231266131408a81af01ad044600a811f031e26cc0889196822f063c18389b282230c1c5334015822e00042d88053002a0afc41081970e221fb47e5811100323114173827c832f000408b80530b6200544108fcb0026174c03188d8802b004c00a81970c26097215fc001012e045c02987530c7e000461d9123232d09de62e8d1e82fb05f410a425d802623fc2824015802a065a029c053022f000408b4053807602542d880b3188a000401d86350ea641c484182091f961c4c765805323d2246c3878ae10635014e4268b9300a60c6c58e425580260f1210fc5790afe15c447c871083ef016c5e241918b3a06420eec1f717dd06de4d28e0a828b03ec6da83091a6501d63a8858f183d00fe3a682cb066e01d43eb8c0f0216069c04e8277069e00fa03ac09d0e9a0b2c2268eaf0f72212c46587dd1046250445885fd043d00fe01f876f00e900fe3a682cb0f0201d475787730fae214c01f8c0e80eb1134792403f834e0274085833f04ba077403a82cb1e0e208c19b844d0e9a18340db8941111a22c412a87b10f5e1f3475b8391007e0514090425d889a1dac792424b9e021ad210dc21b00be01744b0421b9312016c51441e1814a1ae40cb41bb8206167a099c59d037631dc0c881e10fea3b8484e8e6104ba1c6a078c001001d032631782ec805f106c064400f801e00c40368b4321fa02440d6806f05e242142c0823b008e012c022802f02660a344ff821b08be15846e387270eb20b0447b89d480fb117c15f400f80622694232807d0b361664705806f047203c43a3824b20e609cc705800f177e27da125c74704e6382c4fb8bef065501f60368465134a382c01880f100fa3e5c125828c801f0a3470587691b8e003c1c9888713ed01f60188465134a382c078807d051244f41a481490e8e03cc44185af05e20d846e3434980fa00c423289a51c1603c40ff82f11b8e003c6dd43418d3e1332081c1031bad0cbe1978a88866726b45cd82b713b1040e1a083331a360114024856b054a18f40178019006243f40488573020603446dd4341a10a346a199c38b1a350cae1788e931b8d03662ab8559077e136c06c4323979a22b45df40a9800244dc0544321864211442298a9a864325a422789668067421c019431f8c560c4600e8f5480172efc12c800a83f31e2c1a8415182a2084a06cc0d903f10c2e5ec895e85fb00044f1889c853339145a28e4c84e309c401d82710532143c17e80270e390bf65188991164e01bc17e42998532280217ec05b1a0d0a66620829914620cfc58b42998a121f0a138c29904e2334c555851516610a6613886dd05fa0a6450542fd84e21b7428a8299146109c618582710a220bf43508b2d027e2cda17ec2710a2231045004299898e0bf2138c29900e2282c3c5806f04e2338a14cc31105320d2c50543118616131c557430b89ea142c5568c4d0da2282c2de82fd86960a6204fc4ff0e32027a17cc6bd016631ec2d685ab03f90bde4598cce85bb0e1c16e40dd81ba3952176c9f71c150bae76e8fca85cb0c3c6a042e385ee3192170c2e11c5e0c3c71d42e185ea2d7a16ec37b17790b66013809485af003469c42d387be1632054c00101510b4639284ae859b003429642a3886a0a8a160c4470c0504fe341813e809b007402642b5805a2942157c01f11290aa60dd8df48547140c206429d8ea23792033c01300cd058611186148207040c0b08e60850b0a14318429b8a123cf214cd139145d04d609a91f5161502360468c5702be1cea14bc4530fae212c3e88f070fb21dcc3a6860d1e8a40744e787dc852344e4551834114c109fe1d58e0a84d70cdc5d9426195ce30aa128cd9119ce3652126c7591285090e4fb833f12a9090634f85d70a6d08a600e8b4c84431cb41ad86db064d08163ab91db1145080e7e58f830c7107fe34f88f683f3189424240d9932603620f5c017001a20b488f858083d31d4415441bf837e265a0edc01d221a28f2065c6bf01961adc4c541d598f6065a0dfc2cb16c506e60008358836b00744d341978b3203ca0c8c65705021a420c6c215234d06162cd81838b5e03ca0bcc555082d05de333892316dd01460288a3a823305e408c90c682cb2f848eb41618e4e1cb43998ff70e25056e46e82cb131d0566047884c82a305640b08196829315dc2b780f280d7297455f89cd14ba357c5f3869f179a188c5eb806b1795050615b8c0e827f1d444554135a3e247da092c01302723254838410f973a2a7c4fb824111d5040e170836505c903fe02d8ac081fb110c67b40f38bc200042ed40f1a1fe361a072c29b151610d44b440e19ab21ba442a40dd9ca61b9c72840cb8dae1cda064cfbf0479031e52e85ff14c1031651885ff145902f604e80bd1f12401a05bc5af0165003e0078a6a81671d9c000851e816319cc6b740978162007404b40b1803a0b141a38952812f287c19f8ab8810706340c8405180a2020c509402992fe080a013c097011600ec03080b1016e091c0598029012e3ce47658f2f048a07ec80d8e61022a07440658013004e0b6406f87630282197433a40b780c2406c05980c5016100a605980b100c200a405b901b06b2196c062d135210902de05984ce80533efc014409780c2) (ReplayFast.packedGroup 6 0x27d2020c29d163a26745b783c3015500b60418188802f24948c8400d918a01ca004c03b00e1000e006804d00062ccc12c83d3002e002405b84b11cda01045cb8bef079a0c4c0168dad0b36047c8ef8182805b39d47058003002e2cac68f801d038600b4111859703961e5c3de806501023594086885e810300dc0e040659cea191c71a82fb019a0b52020c003001a0f4c2588e6d009a2ccc12b82591c16005c5958d1f001216bc00e91f323ca0f546e585df04f2006416b82171ce6166c1748dad1c6a0c541274017800600240208237005e003402680651726096412d84270c46000c00480171a3e382c02082371b5a029c15a8797101216bc00984ab03c239d40578d110182020406980d51c6a39b4324847309a62062040c041001a01340328b930006002411b8dad0b5e004c311825b03c239d400b8e0b003a0202057c003001216bc009800d00ca188c0268b9304b6078473a8041046e36b400b8e0b003a00dc040cd65021a217c36c8e6c80cb000c004800d0102010602680030012003400b823d050e2cca00bcdd3220900360068dad0012005c1838064802f382c0048003002e00044fb4017965644dc59d400d800600246ee859b001a44dc0c6400d80120104004800105d9002631e8e0b0c5a00240018e7107a600346af8268801b000c7058b2b16e608c468f40098486382a001ce0b000600240068e710c7a18b45b98231044a288468f85411b5900367058003001215cc004806f042a00240018fcb002e0034051c027012100260018e0b001200040dd40098006382c0dd800f0146000400480031c1627dc020c0671cea0c240108d64801308347398dad0b2a382c00e8d1f005a072c3ce883f0f2e3ad43d687a10366028c0008e5d0082000c02680af06e60a246ef85eb03de372c0338e75060e02fc37086e30dce1b940048e6f052605bc06580ef065e03d43348b9c81eb1ab41d886770f2a169c089878302a62552077c6e10cd9032e25184971aca043414140bf9cea0c1c0268e0b1a3e000450181c701922742057cdad1c16028c00080031c8a019c1868e748147000c0dd8e0a80cb019c73a4003809a028c07a820d1b5a3f941478e5d009a382c00e8003074200c484380a7047235746e5828916fa391475a87970f51000e1d88d1f008239cc6d6824700ce39d47058d1f017e1e5c3d6823d014e0164106828f009a000c064887d00130c1c0268e0b003a0a246ef85eb10b2094c73380090f463594086885f208603bc73684890922050c8308e6e80071eb46d68d1f005a0134705801d00ca1ddc08681a1023602bc0658373051205a46ef85eb02562164001817315ae2b74401849e81eb36b40378d1f1c1639747398595056a1e643b082d31ce2019c73a83070269032e13f8e448147382c145887c809b065c0218e0b1ce6007404b80011eaa17fc1148e0b012e013411b8dad0472347c05f81bd06aa07cc05180cb1e7102fe15a80a78b2a39ca051ce0b06aa21340518193030e013404b8239046e36b4000879d107e019c73a81db021a00dc53980d51cda2fa410e8e450b8a39ba040c1f51e8d0136705809706aa065c0d881af054e0aac0c38193014e02045f7828f002636b46e5820d1c1608f48828e5d16fa1e9c75a87c10f2e01346b2803701ea02fc71a81811cd906be7058097032e00044d141979ce6382c738863d063d05f621a886882cf0db416f8aba822f28c41c38a2281d703ac058410799520cf465f40f581a607044078d5c81672eb4888825080fb42fc2e4807c81073f1c07480eb159101f61928f3880cf0be40598579162a05f405985ab0afa1af40a48579080202dc08b8083115e16ac2d8857d0af205242cc800f0bc6019c01c823c80cf420c0488067085201fc03e8dc713d6167a041c11702fa02cc2d586bd029216b405b855d02ce117c0418095001e1af42cc91cf0bc602cc2d5857d029215e420085b1016e07442748c7b0932041c65183a9194203d208bc11702ce119208bc17d016616ac2be86bd029215e420085b1016e16640b389a51b8e0254841811717de10a401c828d05ee022424c85e482fb02cc35e803b18f5059e05985b102f9045e74d8f011b8d04467858298821b347c08e8d6481e716c402980f2815716c42ef805380a603240aa85d71501014e0cb805303e6175c000859b0ae215bc05585bf078e045c58e8ecb064e1334267810d0b6e268448b405382ce0a2402980071f9e0442029c0530bc5065e0298167051216c4055907108be2e4c105416782ce166c2b781970bae0a347ef87e0832f065c3878155002a0f1a0cbc0c902a9059e2cd918302ce1cc4622859f031f11940db41678e62311423280c8822f045c1ca83c70e1d045e21682e71d9e4284136828d06e60f1c42084a9173a257c5048bad0c1a3e6c56241118ae21d442eb8fcb0fda2ebc00c82e70da60e5438441058d3e1fb2064c111019207cc00a81171666096c43988fa8193045c8f98fbf022216c400a811f037a02ac83a8ecb031e0e54767819704820f0c2628afb098610840648167175a2e7407d8104832f0e547658ecf002a20448508ba1175a33ec06484c10ac5063e7df90751d96015408f8075051a05243f087310e2a00dc47680c8822f04440c78239232e005408f811713ed063e0888fdf0222005408f8239031e26cc10681bd04de)) (q (ReplayFast.packedGroup 6 0x4dc27a86810cf6029c3a8870d06e6058c504808f01ee257a09bc1d7026e1a0c33d8681011e058c5ce8a0912be034401d819d1f5e1f643e887891e0e079c4f38feb049201c446e8d59029e3dbc14081230d8a275a0f3c1d7026e1a0c33d868102c628240478b9d1f5e1f6406881131dfa0cfc54241d7826e1a0c33d868102c62824068803b12ee1bc456f41378d06044c01d8137067e285a09bc3850227029c341867b0d0200ec3a88ac5138e075c1b9838906f22d5c5db811301a2058c5e88a090e421c3427a81e706e22f6c6ea817c822719041df813704be044a0f3cbdd138e034404781630872257c5048be11271078633d86810027058c12e801283af1a0c0eb804712221c820ebc68300762b140eb81d994123ebc3ec877314ae271c22681f70171075e053867b0d02058c34d40a78d0600ec36986d103ae2b144e38bb700862824390874d014e1f643c48ce506f2049c81141d783b21f1c3e886d30df61a0c01d804300e2435450481d70e9a35640ad83ae83b31b4436986fb0d861a0c01d807103ae35640ec82ef06ad076653880e715a1075e1ba838515a1029e56280a7176d00f60fe803c833735544e5417d833605f20dec7250379006600c82cc83a3011c52441cb85720a5a0e3c02509b100a67528028837f112414d41bd8e5e08820ddc29516dd06de187827a836728141f0830f231906c62bf85c9111106be0f9800b047906a60ad8d58832f282422989c683272a6422988dc82df27ac0b789b8831b00d41234189898e171a00fc45f020500463538011003e077c0fd88f682f729b40bd8108830f188c7f7418392960cfc0f34181847e0014122402d91ba00b4185874f056e06a20acc7d305b6075c0ac4177808e178a054c9a901520b14054804702ee0d0c4dd4177856202a2057cf97015d05260238930819f033c5b94047808e0d7c19f8a66819f0b2c4b74047800e1d5c0018edd1d7e009402382b1058a10bc4d840478006011c01240a9867e0cd2030c00100de000c10a80cf0d7e01840a48edd098e02a44f4414980023b1c17540cf8292000403782150b6200dc00d8c571342429410980cf04fa08220a4c00100de08542d88149099a13443ad8d3500e2171c754820907ea05da0b9c06707c105c60768d5882df0b0421989da821b04344fb4153888e11144e640fd804a2e9422f8d1a808f03f44c6842f088e139c4c340138026011a082c0130209002e009800a82a3004c191403d802600f209dc0131aa1029600980a48273004c40e4133802604ea098c01307ed04b600988d68257004c09c411f8026151208dc0130261044e009869881af004c47940d1802620ba03ec01311cd01a600988be8097004c2c440499b16089c68340478eae083a022c005074100d6018800500de01a40248067047d001608f804b022602dc01a8069210e3d6408d818f0b3a011402380130abe131c79c807d01ae03440028c3c823701bc089803500d204ac843811f0f663d6409980d102360acc4f8411b9eb200d4034811f210e01bc09980d1039e046c2628f38823f047c089806f0476384208fc113006a01bc87e8f59023e07fc095823b1226385470780231bee1c2c18186eb04d62982095c04b022602dc2aa818e823f044c01a8069008e011470a86af02da42dc1818d4502a237da08dc113016e063a025c06f047600d4034804b02062a04037823b006a01a4025810321fa3d640ff8a62822700d4034804b00de08ec0128103016e3d647e880b7006a01a47ac8dbb13ee011c6249162821b0cbc5ce833301da0df2082c91105f903d6011870f0046353c07c8be281df106c7df823e81ab03544dc4099820a1a8a021c04300ce03ba021c099008603d422c831a81eb03bc000803b20e201bc3a9882104060852021c0ef0002312c0778043007603d41568477000e03cc10a40f580761d4c8f480f511823b7207ac0ef002a03d43a98099007603bc37e907100023f2c8f4810d0c1e2c0c05f80010026185c10f410da0e2420c009833b042903d600085d3129103be31e85830132476c18d409981321c3c7ab80671871026607a800101de1d4c04c8c3922ae185c4f1824a81eb01bc01d9071012a08543a9810d0df603d4133410d80263b5c8db812d01e503d60338f7a81df001c0f888b723b1037600088a281ab0354540405180e201446ac40d5800202b2066c28b0129032e89d86b480470a2c06581eb03b208d415e802281970a2c04a828b05b20764065816f019a01fc35a40cd85162532065cb77003a268c6bf81db03e60cc40df4005800a312477040c192ea115456e40bf93d2117400140b7804e423a006c00d01b902be0008170815703c403740a7833a0de41d7408380020912040c321087501ce7ac88c8804b01cc012894900e6167c3ab8f7b0b3e01cc0418619004a004c2e685d30e6e0f141688081004e02bc05380aa815f26141a3895c81570b1459040a780e600941628aa90a1a2c7a041c073004a167c30c80130eb6020c26284c70b962b542e685d300ce1cdc35b83c50c4211fc30c8027163214cc7ea8841006e162c1f6408380e600944a4408180e6009459382c513c9014e033805280e734fc19f8072801707440e981f3001500962cf8001004a18f40dc88db0b3e0004012846680e729fc165895c80cb0e7c1b68d58809b07943998b4b0b6a) (ReplayFast.packedGroup 6 0x10e05680268083009c26284c70002011c0038757042a3efc0208edd04063b1c02180670132120c67d91970b95010e01380070002040c0aa4041804e001c3ab80010f0e018c8ef8202805701fc049861100561054046402792620006013800100820a2c16c40018002016401887e68003001401c82d9050e021c0258007008600048db8091009a01ec0dc836f0fb614d41b68e488097012c01080590e8e012e05b804b004e013602c82d9051600e41438043000246dc048807b06de0db46fb404b810e013400389e30372010c00091b70106016416c856b0072074c5c98075082241d42dd85f3007a012c79788a9114a224c092808b0a6101d602c8039173e028a026c087000e06e405f4041816e016201ec61b0bf1007e0a98445088e19c4503401580fe2062009c617175a0732007c01f0076002403a8447002a004c02685bf0d6e003c0478555008205d4223803b00220dcc50b8a091f36182401e821b1a0d01362238075002a004c0268555011f111c001404d8ea200246f2401580121d4400a800304220a72020c0090792011a009c075003e00441b980090026132c64283690b7e010427a82750c12013454d82cb1f35013600f801106e6240c7f38955009a09a2020c03b00121d441e4839b0082079203ac4c7005a00ec0088009088e014423280150f9d014682380cd04e5007e028801f0346028404780a7085a131c02d803b00220dcc19b80750faa1f643c0877311961f740bf833f230a2b1455e8ab7068e07e4638845e80eb3eac03a40a78142023c26384c500a2007c0d1801106e60cfc05380e903b1029e02d80a70ede3abc3c087d7230a3eac5b840a7885a016c05c40a1867e00b2047c01f088e382a028c0151b79007e0048047003e00542ee820517f2117200fc01f05960c4200fc08f00a2016c0d1801106e60e5400f89f7066626dc0738127098a26d408581210efe1e140a5401f80a2016c05e801f1d360284534401f814e13141e9801e817b011c0048bef1726096c15085d72239029e00485b7008e117c07888bb04ed023e01d80471222023a050c047001231c41e4809f88b6000a047c2cb00eb0cfc565405180a211444c0801080a315240098549005a011c228805b0346039c008837300120f2427a854d106620c43c0878502320482026c009008e0f246e481790005004e026802d007600441b9800900ea01447d68f5d085a114406084f52192004a028c03b00220dcc028804680eb00ec19f894e80a3240419f81051439013601d802d067e286a016c01106e61d4401d802d003a013403a80511f5a2b22028c751009a01d4004826f00760e6c27a801d00220dcc0288cf3002a24ac3598a6880a324ac4e5874d045500b601680510f8501d6216862f039a005476940518022013401d804706e6002403a805123b213d47ae40518da2014427d8f5c80eb0dcc3da897280a31ed44e4404d807600441b980090ea2071c5608bc909ea13ec38386d1178d00b60088373005a013406a89c312022f22026c0090792014402680110dfa09d439b869d03023efc232810280a300240268465122a004400480f101922dda026c75101b900b6008837316a62d6c4ca84511f5a35fc1aa9026802300440048074802709544f94011802200243878555055a004401d84c700e2011c00485551c16353c03780711a6e04d40cb819319bd00460238009125207240c7400980ce004401a8247002619ec340875100121c3434d8281011e0132004c011006a091c1a98009014e1a0c01d86fb0da60bcc0fc8d588023427c00987510e1a1cbc3a886d30d02427c009867b027200ec34180a7006a078401c81df1d660024368802d0022298c12290d7190500b64618485021a0aca004c6830011004e33d8681002600b437c845f01ae1a6a016c6f90d36027c38280a70cf61a04341803b01a2023c03880511ab2064c016851b022100b601d86830059027e050833f013d028604f803b01420e144a740a1813e19ec34080f702c6034405e851b01ca0e1433d868102c6023c06887330e0a13d401d8a1d141a285450c82bb09ae0f9c50891af014209240f180db1e86062c19440bd8cf61a0407b8163011e13d401d80bd143628743b88a0c817b0e1404fc67b0d0203dc0b1808f01a213d401d809f141e255c8a08a5d1486295405e877114b502f64ab851b14b205f47c49008813f19ec34080f702c6023c068803b013e25cc5658ab71586068415d844102262b2428d8ac707ce03fc05e4113807605944b9409f80761a0c038867b0d0203dc0b180d1014e03a404f8113087211846b24113938a146c8d189c916ca0f9c2aa8d70813f066405380e90cf61a0407b8163011e034427a809f0a36044c04e81370576048c5e9812916ca3d440a641238d0219ec07b80d1011e029c074851b0226058c09b86f90e0a13d415d82a302fa1dac3b68f070f0a3c8c0a682490246049c1b78bb8826f2f5c1518bec813f066433d868101ee058c04780d109ea10e404f8bf31722153404e88351d5e27dc1e7409f8d0219ec07b80d102c6029c01d8683011e1c1421c80e909ea27dc09b8bd5171e2b4c04f876b02f9027e78387fb1036207c79190cd04920ef483f836b01b62fac3d2809f17c904de3a5817a82272e341518b8881ef1be434d40a7814e1a6c341811301ee0cfc4b040f78d06))) (q (q (ReplayFast.packedGroup 6 0x440a050c0012201027e0008d9a8137000406240978002056a035c00100d5024e000831881230004098408f80022042046c0011afd022e0009162811300040cd4087800218ba041c001118d01fe000826880fb00041af407b800227da03cc00112d101de0008aca80eb00045c8407380022732031c00114b901860008bfa80b3000422f404180022a82011cbad0046353a013c041004e006c4988047001202ca020c041001224c2020c027159e009c498839921060104292802c808304fc86481e8807b006c1464039803646ca013c0111261006e14580390036002c02680590a4a002c1458039009a40c4143803b20e21c6c841802700820004838908300420714625856d0ae2081c1738219007a2dcc5528983162224dc57e4059a0621c3a026c041001600ec00d80392426013429286b4809b000414580390036002c02081d30076484c04880790086382c74d87ab156a0342020c001001600ec14380390516008484190710e36009c4aa89f7065e0ccc073837c804f002c00d8287007229cc03e915480170004020800b0486000402c802700360a1c01c828b17260064026921307460a62026c001003600e4145808b098e04ec08d8461009a0442005c041004e3ce40058ba080b30eac020404f85962742026c52108f213b2021c00108c9010601c804324261ad401585550081010e00d828b000200840c78527098e06b41a286b51dee13040d840418002384c00d828700720a2c70587f9242604041fe8f1b0a4e14840ae871f0c5e17dc2ff837f0081009e01380a910ca006c14380390516008402181c51896012c2b6804d0952008400280a91726009418d81b2809b037c7678ee71aba21e4131815880870004021802710ca0a2c0108c4b14ce000471d8d6f05c20bd472d862b16e601bc1164043804e010c025c00114cd010e000802703a219bc38e4027804235144328e150072009c78d828b050e006c021804b011601fc021804d0a6215543fc404d8002374470480771c2617ac269851920fe1fe4230840907d21fc441f86971d9e3832025c0010122149c0c74043800a010c7078d071c2208cc138404380020f5c015402790ca0a2c0108027007b319417182e51c75009e432828b003612241438005026a1caa00dc28700720a2c0108027003600f40459031000200ec63b8c270dde19544528043172601344fc4043800226f419989f713560dfc1678e2a807b000400d8027050e00e41458091210600f4021801100962e845c98d5d03e6013611a823701f9012e4328026808731dc24e836c807b00e490980270b3a0a1c1458299187e155401e401b8002006c0c740418002305460b89d908961d0c70581090826026c04e884d173500f600085350a5e156c37c8461210641c4095803d206a1954068811e8037009c033804105160a1c01c8021000a37dc00d9193232215541a686b48037010c606801b18ee309c66b404386f60de4612803b15b1006e008859d00350106020828b004e00841598043098a47140e783452105010e013828b0b3a2ffc01d8f570eaa0dc4841873e808300140008555004e019c8c989b900ce382c70986291c2100ae000818e804f0004013818f0056050c0138e13050e0a2c0108345008237dc67d84f31c2a37446a281b71bdd0106000802b0076009c7098a090b4a11340208e0a805700ac1458287004e010c02580f9152a2ba401082c317c5012e1458287004e00ac0218533124237da021c0390e1e2664841921320e229cc38d87f91bee257c2aa800109ea282460887711a5d00ae0008027050e00e4145802100561c3c4cc8339210602449098a730b66000467d8db7240a0362015c021004e0a2c6fb828706da0dac83f85331075009e000828700720a2c01080270056074c026804f0086056c0258d5900ca00640b38133046e244c1b7404f800200841458287005626640088fe1021d013602680110ac50136000815b07c63562015c027004200040e883b714ce19c46b780ed0056000416382c512f500ae00080ce804f000401d8021004e2e741d989bd016227da013c0010056009c1438b93013d010e013800309a201062aa802a804f0004020828b0042009c01d8011008627dc19788f5153d012e00089f7157605c41974027800201041438021004e2e4c4de89f701d62552021c28700720a2c01d8999210629ca020c00114120a1c5ce8b93199500ae010802b19e203d2015c28b0e1e0a1c010802b00020094145828700720084045826500820ecc0008b93054a117c039404180021c3c6d38d6f01c226f440089de8057000435281a880373cd4347400d8002076c19f8d7e800f00341178007001b010c00680250042019c00d8289241e00ac11e91110be500ae78889b3000600ac1fe80408037006c021c00102ed006e010800d22ee00dc00d804302be055c11e887b0c86315c0e081bb0682321a021c021006e1f9a00dc021001a08f41468037053e02343f3400d8002009400e802100ce025c188801b03da051c11e803b02d606d44d1800d03e6114c21840419a4e0584731402b9a46058472f4027800205ba009c037241e032c11786b500fe18440158a6b02d2057c0ab87c5009e022417b84150936198426e40078c661fe2000c00100de009c00387570c7e010401380070086018403380030002011c30c80af0025) (ReplayFast.packedGroup 6 0x84770828121fa0eb40018031008a01a40ea806d0bae020a010c033003303ec007401585fe0052009c219000700a4498800306e60044009400380fa02bc001801914561154138890280330004009c07d022e000c0d38a31015e026c138844d0509001e09e8021006e00bc007801300ce001c3a3823d21823a7c6c980d30a8d004e01083ca800f008400387c500e1001e00380350025001e01080070f8a2d02009c00f0026022c0478013004a019c007802f004200645df8b3317263e8434980591b2d00d62638042805f0524009402d830e19aa009c021002500a619f800e804f17fc01a401f80ba017c0014015860a3562001c0150102000a00ac00f002a2584263896a802b00044b68015098a45a200ac0150ce6003a00ac95d0a1e122403c84450e8217fc00a8817102a1fdc43683ff081e13f437983e506e625941e0895a802b258c28780790bfe124c24a846901c6259400a87f710de103c1b9838d068a253a00ac95d00f211142ff8406801f007c01480010076003c0b68015172a00b401c8b170596009c7098e0b005e31c402c4015802a00b200fc03b005a0b2c00f400f869600b401d82cb001d00ee0508039015e00ec035807e807700a40008061007601dc1c6802d0172018c02d874500ea01ec04e80b4807700b405c806300b600a400080610e8a00e405780c100fe01ac34f80751cc21f7475787d71116050405380bd015100e61a3802d058a003a016c957005a0d1c4c1402d8052459c4ab81a300e6009c00089d10bfe00b44b9897d0a2a0a142638038805b01cc014800113a217fc7098029000227448b3808d00f600f44e4802d007500f63ac8ea900b231c40c1403b805201ec039800113a2140443881830c1631c44e24039805201ec000809700e200fc032402d86e60dec01e8257138100a601480408007010c0014029809200b44e8807b007625cc0258028805b01240169168805301244e88039005225cc0cf89c10d8e0e040df404b809200e40138029196e012c03d803f81262efc0c1403b809200ec02789c0807700ec01f404f809200a401f81ab025e274401c837b0d8e06fa024c039059600aa020c039004e010c705403f8052007451a8039132a0b2c3a5889916a500ee1c98257007900e6043806300520d1c057874f00e601fc035807500f602740d280b8805302240154027889a03044e14015802a0684356809d0576183401580011c261d3404f805b08a6232c1648c730eea1dac0f185bf1e0e13140c08f23007e2c3a00ac2bb001f00ac00080b71c2500060008555009e009c651800f0eaa1c343678038801f009c1b88027002224c4013800f0eaa005400882a8802b013c00a83a7004e00043aa805903ba188c38780a50319009e020800f0eaa00a400484c50792009c08340298052003c5784029805200ec1e48755010a0124079839a809300a401d80510ada0f2404280450091010600783d8807700ec0048f38805300ec01486fb0eaa249c042907080531d5438386cf0b6e00ec01480408077003c00087550076045418e84cd1f7e00248ec829d079216e404c90c90da602440298c5300b101463aa8085025a44741cd403b80760c9c14087550e0e06f400785b722da014419382811082041a028c03b064e0a041e4875503f604b4042805101e60252028c085223a025201dc69f0d521334007c04f000201640078067001224c4343867f01a23ce40a8820122d2028c15d809d010a435421680bb0ed63c1c01d404f810a0252007c5250e1e2b3c0429083001d010602c8000804f1c1c5d58840800301040428001098e02548418027208e003c3438049812a006c056400f8a4a1d542db8deb0952196448b40018002003c54040018092003c0208085000601c400080bf02e635ba024c563001f021400480110092025400d800f004a02cc5e2400f81620044004800f088a01444e34049810a01c400485b7098a01040088009012a420c00d848119f6011c0128b770192091a020c085211d00be05b85ff04d500761378095003a384c302801d005d00ee01d8822805f00bc015403b83c60602017c03b052200ec017803595060cfc5e7402f8092384c01a8057005e00ec027804114c20cb453780ab0d3e398401d896d034e010402481af149a072c7d58317017b0abc09d40ab8c022902027c03b00b60cfc4e840358092013c683802f098e012401d80bd006a031419b8c090156093205ec005098a02ac0778102809f013c84380350179031601a8db703123e8205ec049007601044b684531c16131c54a90f11b6d013e0248d06805f00ec027802f067a29840278347005f01bc024802f007628c44c8805b0aaa09c4686404f8076292c59340498076013c19f8048809f0104165896c8093013c030402fa326001c0339197005e061435f8049091233ec67884b1005615640ca4049a32e00bc0c2800700ce008c0628e0b010e131c024402f805e08ba024c0b108a62582017d197005600bc0338f11000e362c01185570ab201246a28e15116a1e5c3ce8809107e031a017c4c1005e02f2063c7cb1c1a12c40ca40c5800e341c08e8d44803f17fc70940018002007a060c00102a502fe0008192817b00041eb40b9800226e2040c001010102de00080c68163000450440af80022dca056c001094d02a600082dc814f00047aa40a38002)) (q (ReplayFast.packedGroup 3 0x28e40018009002e008c8c8819104c1000e0008b4f018500060008931000e000a004cdf706023512001c04d22de019c0a2800e8003000400880670022002c0238003000a464400480128007011c0014011800e003c005804700362eb2001c00300de0062004c6bb00123efc02a91f3124a31dc3778ecb0059002e012801100160082012c28b0043003c010800700ce0512010c02122de00440054021851645ba00fc0670045004e0c08012802b00546c54019802a33aa001c01f00050056003801900ce00540e1824706a6000a000c025017200ac7098001004d00560038021002a003a010c033004223a40074021a10e) (ReplayFast.packedGroup 1 0x3003a00046534003800200340078003000e007a001c001003a33740038181001e00540008005003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26264 : (runProg 6 (evenMask 217) (s26264,get4 s26264 0) p26264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h34 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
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
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s26264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R Z4896 u72 72),Z961,Z961⟩,⟨(R u38 (R (R Z1946 u6 6) u34 34) 38),(R Z5615 u100 100),(R u38 (R (R Z1946 u6 6) u34 34) 38),(R u38 (R (R Z1946 u6 6) u34 34) 38)⟩,⟨(R u38 Z2769 38),(R Z7519 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1094,(R (R Z5019 u76 76) u100 100),Z1094,Z1094⟩,⟨Z2131,Z6110,Z2131,Z2131⟩,⟨Z3002,(R (R (R Z7766 u34 34) u98 98) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4414 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u28 Z1300 28),Z5214,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u38 Z2356 38),(R Z6791 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3216⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4769 u72 72),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1510,Z5417,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z7191,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z981 28),(R Z4922 u76 76),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2022,(R Z5769 u100 100),Z2022,Z2022⟩,⟨(R u127 Z2850 127),(R Z7553 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4046 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R Z5055 u76 76),Z1168,Z1168⟩,⟨(R u108 Z2174 108),(R Z6386 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z587 u44 44),Z4502,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1387,(R Z5273 u100 100),Z1387,Z1387⟩,⟨Z2381,(R (R Z6842 u34 34) u98 98),Z2381,Z2381⟩,(R u63 Z3242 63)⟩,⟨⟨(R u15 Z763 15),(R Z4793 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1550 u96 96),Z5503,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2594,Z7241,Z2594,Z2594⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1019 u88 88),(R Z4951 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2040,Z5824,Z2040,Z2040⟩,⟨(R Z2910 u88 88),(R (R Z7688 u34 34) u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z406,(R Z4112 u76 76),Z406,Z406⟩,⟨(R u32 Z1197 32),(R (R Z5105 u90 90) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2269 108),(R (R Z6542 u34 34) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3119 u92 92)⟩,⟨⟨Z669,Z4680,Z669,Z669⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5314,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7082 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4814 u72 72) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,(R Z5531 u90 90),Z1786,Z1786⟩,⟨Z2664,(R (R (R Z7310 u34 34) u88 88) u98 98),Z2664,Z2664⟩,Z3559⟩⟩,⟨⟨⟨Z162,Z3861,Z162,Z162⟩,⟨Z1059,(R (R Z4978 u76 76) u90 90),Z1059,Z1059⟩,⟨(R (R Z2080 u72 72) u102 102),Z5855,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z7738 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4298,Z455,Z455⟩,⟨(R Z1282 u90 90),Z5168,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,Z3177⟩,⟨⟨Z709,(R (R Z4744 u72 72) u76 76),Z709,Z709⟩,⟨Z1490,(R Z5339 u90 90),Z1490,Z1490⟩,⟨Z2504,(R (R Z7128 u34 34) u98 98),Z2504,Z2504⟩,Z3320⟩,⟨⟨(R Z915 u90 90),(R (R Z4865 u72 72) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1837,(R Z5570 u90 90),Z1837,Z1837⟩,⟨(R Z2697 u100 100),(R (R Z7450 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R Z4902 u72 72),Z967,Z967⟩,⟨Z1977,Z5637,Z1977,Z1977⟩,⟨Z2806,(R (R (R Z7523 u34 34) u88 88) u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3994 u72 72) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1110 70),(R Z5032 u76 76),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2136,(R (R Z6131 u34 34) u98 98),Z2136,Z2136⟩,⟨Z3012,(R Z7828 u118 118),Z3012,Z3012⟩⟩,⟨⟨Z512,Z4424,Z512,Z512⟩,⟨(R u28 Z1304 28),(R Z5223 u90 90),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u38 Z2362 38),(R Z6798 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z745 79),(R Z4777 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1514 32),(R Z5423 u90 90),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2540 113),(R Z7204 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3747,Z35,Z35⟩,⟨(R u28 Z985 28),(R Z4930 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2028,(R Z5775 u100 100),Z2028,Z2028⟩,⟨Z2871,(R (R Z7566 u88 88) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),(R Z4060 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z5063 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2187 u98 98),(R (R Z6410 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z622 15),(R Z4568 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1392 u92 92),Z5288,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2390,(R (R Z6847 u34 34) u98 98),Z2390,Z2390⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z767 15),(R (R Z4799 u72 72) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5514 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z7248 u34 34) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z4963 u76 76),Z1023,Z1023⟩,⟨(R u38 Z2044 38),Z5830,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2921 49),(R (R Z7693 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4152 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1201,(R Z5111 u90 90),Z1201,Z1201⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6547 u34 34) u98 98),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u63 Z3137 63)⟩,⟨⟨Z690,Z4710,Z690,Z690⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5324,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2454,(R Z7089 u88 88),Z2454,Z2454⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z886,(R (R Z4821 u72 72) u90 90),Z886,Z886⟩,⟨Z1791,(R (R Z5547 u90 90) u100 100),Z1791,Z1791⟩,⟨Z2670,(R Z7319 u88 88),Z2670,Z2670⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3874,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1072,(R Z4987 u76 76),Z1072,Z1072⟩,⟨Z2084,Z5863,Z2084,Z2084⟩,⟨Z2971,(R (R Z7742 u34 34) u98 98),Z2971,Z2971⟩⟩,⟨⟨Z472,(R Z4370 u90 90),Z472,Z472⟩,⟨Z1287,Z5177,Z1287,Z1287⟩,⟨Z2341,Z6749,Z2341,Z2341⟩,Z3195⟩,⟨⟨(R u70 Z714 70),(R (R Z4748 u72 72) u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1494,Z5358,Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R (R Z7133 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3357⟩,⟨⟨Z934,(R Z4879 u72 72),Z934,Z934⟩,⟨Z1897,(R Z5575 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z7486 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z972 28),(R Z4909 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2004,Z5689,Z2004,Z2004⟩,⟨(R u63 Z2826 63),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R Z4004 u72 72),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1130,(R Z5039 u76 76),Z1130,Z1130⟩,⟨Z2155,(R (R Z6254 u34 34) u98 98),Z2155,Z2155⟩,(R Z3016 u90 90)⟩,⟨⟨(R u79 Z555 79),Z4452,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1308,(R Z5231 u90 90),Z1308,Z1308⟩,⟨(R u38 Z2366 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z750 79),(R Z4783 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1525,(R Z5428 u90 90),Z1525,Z1525⟩,⟨(R u49 Z2545 49),(R Z7212 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3759,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z989,(R Z4936 u76 76),Z989,Z989⟩,⟨(R u38 Z2032 38),(R Z5780 u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2883,(R Z7586 u118 118),Z2883,Z2883⟩⟩,⟨⟨Z370,(R (R Z4068 u76 76) u90 90),Z370,Z370⟩,⟨(R u32 Z1187 32),Z5072,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2217 108),Z6519,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z646 79),(R Z4580 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u28 Z1397 28),Z5297,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2398 u102 102),Z7042,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3256 127)⟩,⟨⟨Z811,(R Z4805 u72 72),Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7253 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1045,(R (R Z4967 u76 76) u90 90),Z1045,Z1045⟩,⟨Z2048,Z5839,Z2048,Z2048⟩,⟨(R u113 Z2940 113),Z7714,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4214 u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1254,Z5131,Z1254,Z1254⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6559 u34 34) u98 98),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z695 u6 6),(R (R Z4734 u72 72) u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1464,(R Z5328 u90 90),Z1464,Z1464⟩,⟨Z2478,Z7096,Z2478,Z2478⟩,(R u127 Z3291 127)⟩,⟨⟨Z902,(R (R Z4825 u72 72) u90 90),Z902,Z902⟩,⟨(R Z1812 u100 100),(R Z5559 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2682,(R (R (R Z7401 u34 34) u88 88) u98 98),Z2682,Z2682⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3878,(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1077,(R Z4995 u76 76),Z1077,Z1077⟩,⟨Z2108,Z5903,Z2108,Z2108⟩,⟨Z2981,(R (R Z7751 u34 34) u98 98),Z2981,Z2981⟩⟩,⟨⟨Z482,(R (R Z4384 u90 90) u100 100),Z482,Z482⟩,⟨(R u28 Z1292 28),Z5193,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2345,Z6761,Z2345,Z2345⟩,Z3200⟩,⟨⟨Z720,(R Z4753 u72 72),Z720,Z720⟩,⟨Z1499,(R Z5378 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z7145,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3395⟩,⟨⟨Z941,(R Z4888 u72 72),Z941,Z941⟩,⟨(R Z1919 u102 102),(R Z5580 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2739 113),(R Z7494 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,(R Z4916 u76 76),Z977,Z977⟩,⟨Z2010,(R Z5762 u100 100),Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R Z7546 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z4028 u72 72),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨(R Z1150 u31 31),(R Z5047 u76 76),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u108 Z2165 108),(R (R Z6311 u34 34) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u28 Z568 28),(R Z4476 u100 100),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1355,(R Z5237 u100 100),Z1355,Z1355⟩,⟨Z2375,Z6836,Z2375,Z2375⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z759 15),(R Z4787 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1546,Z5440,Z1546,Z1546⟩,⟨(R u113 Z2569 113),(R (R Z7217 u34 34) u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1006,(R (R Z4942 u76 76) u100 100),Z1006,Z1006⟩,⟨Z2036,(R Z5786 u100 100),Z2036,Z2036⟩,⟨(R Z2906 u118 118),(R (R (R Z7595 u34 34) u98 98) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z376 u6 6),(R Z4092 u76 76),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u32 Z1191 32),Z5099,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u108 Z2224 108),(R (R Z6535 u34 34) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3108⟩,⟨⟨(R u79 Z657 79),Z4638,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5309,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4810 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5527 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z7277,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3540⟩⟩,⟨⟨⟨Z158,Z3847,Z158,Z158⟩,⟨Z1052,(R (R Z4974 u76 76) u90 90),Z1052,Z1052⟩,⟨Z2064,Z5847,Z2064,Z2064⟩,⟨(R u113 Z2952 113),Z7731,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4250,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1273,(R Z5150 u100 100),Z1273,Z1273⟩,⟨Z2326,(R (R Z6566 u34 34) u98 98),Z2326,Z2326⟩,(R u127 Z3164 127)⟩,⟨⟨Z703,(R (R Z4738 u72 72) u76 76),Z703,Z703⟩,⟨(R Z1471 u31 31),(R Z5335 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u108 Z2493 108),(R (R Z7118 u34 34) u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z911 u90 90),(R Z4846 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1817,(R Z5564 u90 90),Z1817,Z1817⟩,⟨Z2691,Z7441,Z2691,Z2691⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3885,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1083,(R (R Z5015 u76 76) u100 100),Z1083,Z1083⟩,⟨Z2116,Z5943,Z2116,Z2116⟩,⟨Z2990,(R (R (R Z7757 u34 34) u98 98) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z492,(R Z4402 u90 90),Z492,Z492⟩,⟨Z1296,Z5206,Z1296,Z1296⟩,⟨(R u38 Z2350 38),(R (R Z6769 u34 34) u98 98),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3209⟩,⟨⟨(R u15 Z731 15),(R Z4762 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 Z1503 32),Z5408,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2531 113),Z7177,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3417⟩,⟨⟨Z951,(R Z4892 u72 72),Z951,Z951⟩,⟨(R u38 Z1927 38),(R Z5584 u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2750 u118 118),(R Z7513 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z964,(R Z4898 u72 72),Z964,Z964⟩,⟨(R u38 (R (R Z1947 u6 6) u34 34) 38),Z5628,(R u38 (R (R Z1947 u6 6) u34 34) 38),(R u38 (R (R Z1947 u6 6) u34 34) 38)⟩,⟨(R u38 Z2770 38),(R (R Z7520 u88 88) u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3986 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1100 u6 6),(R (R Z5020 u76 76) u100 100),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z2133,(R Z6114 u88 88),Z2133,Z2133⟩,⟨Z3003,(R (R Z7767 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4416 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u28 Z1301 28),Z5215,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u38 Z2357 38),(R Z6793 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3219⟩,⟨⟨(R u79 Z742 79),(R (R Z4770 u72 72) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1511 32),(R Z5418 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2536 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z4923 u76 76) u90 90),Z982,Z982⟩,⟨Z2024,(R Z5770 u100 100),Z2024,Z2024⟩,⟨(R u127 Z2852 127),(R Z7556 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4054 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1174,(R Z5056 u76 76),Z1174,Z1174⟩,⟨(R u108 Z2175 108),(R Z6388 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3057 127)⟩,⟨⟨Z618,Z4504,Z618,Z618⟩,⟨(R Z1388 u92 92),(R Z5274 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2384,(R (R Z6844 u34 34) u98 98),Z2384,Z2384⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4796 u72 72),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5506,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7245,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1020 u92 92),(R (R Z4952 u76 76) u90 90),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u38 Z2041 38),Z5825,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7689 u34 34) u98 98),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4116 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,(R Z5107 u90 90),Z1198,Z1198⟩,⟨(R u108 Z2271 108),(R (R Z6543 u34 34) u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3124⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨(R u28 Z1409 28),Z5315,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7084 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨Z864,(R (R (R Z4816 u72 72) u90 90) u100 100),Z864,Z864⟩,⟨Z1787,(R (R Z5543 u90 90) u100 100),Z1787,Z1787⟩,⟨Z2666,(R Z7313 u88 88),Z2666,Z2666⟩,Z3560⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,⟨Z1063,(R (R Z4981 u76 76) u100 100),Z1063,Z1063⟩,⟨(R (R Z2081 u72 72) u100 100),Z5857,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2961,(R (R (R Z7739 u34 34) u98 98) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z459,(R Z4314 u90 90),Z459,Z459⟩,⟨(R Z1283 u90 90),Z5173,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2331,(R (R Z6738 u34 34) u98 98),Z2331,Z2331⟩,Z3182⟩,⟨⟨(R u70 Z711 70),(R (R Z4745 u72 72) u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1491,Z5349,Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R (R Z7129 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3324⟩,⟨⟨Z917,(R (R Z4866 u72 72) u100 100),Z917,Z917⟩,⟨(R (R Z1840 u34 34) u44 44),(R Z5571 u90 90),(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R Z2698 u100 100),(R (R (R Z7451 u34 34) u98 98) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z4904 u76 76),Z969,Z969⟩,⟨Z1999,Z5643,Z1999,Z1999⟩,⟨(R u63 Z2814 63),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z281 70),(R (R Z3996 u72 72) u90 90),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u70 Z1119 70),(R Z5033 u76 76),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2142,Z6155,Z2142,Z2142⟩,⟨(R Z3013 u90 90),Z7829,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4432 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1305,(R (R Z5225 u90 90) u100 100),Z1305,Z1305⟩,⟨(R u38 Z2363 38),(R Z6800 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3226⟩,⟨⟨(R u79 Z747 79),(R Z4780 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 Z1515 32),(R Z5424 u90 90),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2541,(R (R (R Z7205 u34 34) u88 88) u98 98),Z2541,Z2541⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3749,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R Z4933 u76 76),Z986,Z986⟩,⟨Z2029,(R Z5777 u100 100),Z2029,Z2029⟩,⟨Z2872,(R (R Z7578 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),(R Z4062 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),Z5066,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R (R Z6411 u34 34) u98 98),Z2189,Z2189⟩,Z3068⟩,⟨⟨(R u15 Z630 15),(R Z4572 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨Z2393,Z7038,Z2393,Z2393⟩,(R u127 Z3252 127)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4800 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5516 u90 90),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u113 Z2621 113),(R (R Z7249 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z4964 u76 76),Z1025,Z1025⟩,⟨(R u38 Z2045 38),Z5832,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2927 49),(R (R Z7694 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4194,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1202 32),(R Z5112 u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6554 u34 34) u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z692 u6 6),Z4714,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5325,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2475 u44 44),(R Z7091 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3272 63)⟩,⟨⟨Z887,(R (R Z4822 u72 72) u90 90),Z887,Z887⟩,⟨Z1808,(R (R Z5548 u90 90) u100 100),Z1808,Z1808⟩,⟨Z2671,(R (R Z7355 u34 34) u98 98),Z2671,Z2671⟩,Z3598⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3875,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1074,(R Z4988 u76 76),Z1074,Z1074⟩,⟨Z2104,Z5865,Z2104,Z2104⟩,⟨Z2976,(R (R Z7747 u34 34) u98 98),Z2976,Z2976⟩⟩,⟨⟨Z475,(R Z4372 u90 90),Z475,Z475⟩,⟨(R u28 Z1289 28),Z5179,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2342,(R Z6750 u88 88),Z2342,Z2342⟩,Z3196⟩,⟨⟨(R u70 Z715 70),(R (R Z4749 u72 72) u76 76),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1495,Z5359,Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R (R Z7134 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z935,(R Z4880 u72 72),Z935,Z935⟩,⟨Z1911,(R Z5577 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R Z7488 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R (R Z4911 u76 76) u100 100),Z973,Z973⟩,⟨Z2006,Z5692,Z2006,Z2006⟩,⟨(R u127 Z2834 127),(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R Z4010 u72 72) u100 100),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1133,(R Z5040 u76 76),Z1133,Z1133⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R Z6255 u34 34) u98 98),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,(R Z3017 u90 90)⟩,⟨⟨(R u79 Z556 79),Z4454,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1341,(R Z5232 u90 90),Z1341,Z1341⟩,⟨Z2367,(R Z6805 u88 88),Z2367,Z2367⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z751 79),(R Z4784 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1534,(R Z5429 u90 90),Z1534,Z1534⟩,⟨(R u49 Z2546 49),(R (R Z7213 u88 88) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z990 28),(R Z4937 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u38 Z2033 38),(R Z5781 u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2884,Z7587,Z2884,Z2884⟩⟩,⟨⟨Z372,(R Z4072 u76 76),Z372,Z372⟩,⟨Z1188,(R Z5074 u90 90),Z1188,Z1188⟩,⟨(R u108 Z2218 108),(R Z6526 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3099⟩,⟨⟨(R u79 Z647 79),(R Z4586 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u28 Z1398 28),Z5303,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2399 u102 102),(R (R Z7043 u34 34) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4806 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5520 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R (R (R Z7255 u34 34) u98 98) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1046,Z1046⟩,⟨Z2049,Z5840,Z2049,Z2049⟩,⟨(R u113 Z2943 113),(R Z7716 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4226,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1256,Z5134,Z1256,Z1256⟩,⟨Z2295,(R (R (R Z6562 u34 34) u98 98) u118 118),Z2295,Z2295⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z696 u6 6),(R (R Z4735 u72 72) u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1465,(R (R Z5330 u90 90) u100 100),Z1465,Z1465⟩,⟨(R Z2479 u44 44),(R (R Z7097 u34 34) u98 98),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3292 127)⟩,⟨⟨Z903,(R Z4835 u72 72),Z903,Z903⟩,⟨(R Z1813 u100 100),(R Z5561 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2684,(R Z7404 u88 88),Z2684,Z2684⟩,Z3615⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z1078,(R Z5001 u76 76),Z1078,Z1078⟩,⟨Z2109,Z5911,Z2109,Z2109⟩,⟨Z2984,(R (R (R Z7752 u34 34) u98 98) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z483,(R Z4392 u90 90),Z483,Z483⟩,⟨Z1293,(R Z5194 u90 90),Z1293,Z1293⟩,⟨Z2347,(R Z6762 u118 118),Z2347,Z2347⟩,Z3201⟩,⟨⟨(R u15 Z726 15),(R (R Z4754 u72 72) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1500,Z5393,Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z7157,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3397⟩,⟨⟨Z948,(R Z4889 u72 72),Z948,Z948⟩,⟨(R Z1920 u102 102),(R Z5581 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2743 113),(R Z7497 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z978 28),(R Z4917 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2015,(R Z5764 u100 100),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z7549 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z300,Z300⟩,⟨(R Z1153 u31 31),(R Z5051 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2166 108),(R Z6351 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u28 Z573 28),Z4482,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1356,Z5241,Z1356,Z1356⟩,⟨Z2377,(R (R Z6839 u34 34) u98 98),Z2377,Z2377⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z760 15),(R (R Z4789 u72 72) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5451,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2571 113),Z7220,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,(R Z4948 u76 76),Z1012,Z1012⟩,⟨Z2037,Z5817,Z2037,Z2037⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7596 u34 34) u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z377 u6 6),(R Z4096 u76 76),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨(R u108 Z2225 108),(R (R Z6538 u34 34) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z658 79),Z4658,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u28 Z1404 28),Z5310,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7058 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5528 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z7293 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3542⟩⟩,⟨⟨⟨Z159,Z3848,Z159,Z159⟩,⟨Z1053,(R (R Z4975 u76 76) u90 90),Z1053,Z1053⟩,⟨(R (R Z2077 u100 100) u102 102),Z5849,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R Z7732 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4258 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1274,(R Z5151 u100 100),Z1274,Z1274⟩,⟨Z2327,(R (R Z6567 u34 34) u98 98),Z2327,Z2327⟩,(R u127 Z3165 127)⟩,⟨⟨(R u70 Z705 70),(R (R Z4739 u72 72) u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1480,(R Z5336 u90 90),Z1480,Z1480⟩,⟨Z2494,Z7121,Z2494,Z2494⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z912 u90 90),(R (R Z4860 u72 72) u100 100),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1824,(R Z5567 u90 90),Z1824,Z1824⟩,⟨(R Z2694 u100 100),Z7443,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z3919 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1085,(R (R Z5016 u76 76) u100 100),Z1085,Z1085⟩,⟨Z2122,(R (R Z5990 u34 34) u98 98),Z2122,Z2122⟩,⟨Z2992,(R (R Z7758 u34 34) u98 98),Z2992,Z2992⟩⟩,⟨⟨Z503,(R Z4406 u90 90),Z503,Z503⟩,⟨Z1297,Z5207,Z1297,Z1297⟩,⟨Z2352,Z6776,Z2352,Z2352⟩,Z3210⟩,⟨⟨(R u15 Z732 15),(R Z4765 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 Z1504 32),Z5414,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2532 113),(R (R Z7178 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3418⟩,⟨⟨Z952,(R Z4893 u72 72),Z952,Z952⟩,⟨(R u38 Z1932 38),(R Z5585 u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2761 38),(R Z7514 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z965,(R Z4900 u72 72),Z965,Z965⟩,⟨(R u38 (R Z1948 u6 6) 38),Z5634,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u38 Z2773 38),(R Z7521 u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3988 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1107,(R Z5029 u76 76),Z1107,Z1107⟩,⟨Z2134,Z6126,Z2134,Z2134⟩,⟨Z3005,(R (R (R Z7768 u34 34) u98 98) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z510 u90 90),(R Z4418 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u28 Z1302 28),Z5219,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2358,(R Z6795 u88 88),Z2358,Z2358⟩,Z3222⟩,⟨⟨(R u79 Z743 79),(R (R Z4774 u72 72) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1512 32),(R Z5419 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2537 113),Z7195,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R Z4924 u76 76),Z983,Z983⟩,⟨Z2025,(R Z5773 u100 100),Z2025,Z2025⟩,⟨Z2855,(R (R Z7562 u88 88) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),(R Z4056 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z5059 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2178 108),(R (R Z6394 u88 88) u118 118),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z619 15),(R Z4558 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1389 u92 92),(R Z5275 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2386,(R (R Z6845 u34 34) u98 98),Z2386,Z2386⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z765 15),(R Z4797 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5507,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z7246 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4956 u76 76) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u38 Z2042 38),Z5826,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2912,(R (R Z7690 u34 34) u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),(R Z4134 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1199 32),(R Z5108 u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2274 108),(R (R Z6544 u34 34) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z677,Z4694,Z677,Z677⟩,⟨(R u28 Z1410 28),Z5320,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z877,(R (R Z4818 u72 72) u90 90),Z877,Z877⟩,⟨Z1788,(R (R Z5544 u90 90) u100 100),Z1788,Z1788⟩,⟨Z2668,(R Z7317 u88 88),Z2668,Z2668⟩,Z3561⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1070,(R Z4984 u76 76),Z1070,Z1070⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5858,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2965,(R (R Z7740 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z470,(R Z4316 u90 90),Z470,Z470⟩,⟨(R Z1285 u90 90),Z5174,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,Z6747,Z2338,Z2338⟩,Z3188⟩,⟨⟨(R u70 Z712 70),(R (R Z4746 u72 72) u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1492,Z5350,Z1492,Z1492⟩,⟨(R u49 Z2511 49),(R (R Z7130 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3328⟩,⟨⟨Z922,(R (R Z4867 u72 72) u100 100),Z922,Z922⟩,⟨Z1871,(R Z5573 u90 90),Z1871,Z1871⟩,⟨(R Z2699 u100 100),Z7470,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,(R Z4906 u76 76),Z970,Z970⟩,⟨Z2001,(R Z5665 u100 100),Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 Z290 70),(R Z3998 u72 72),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5037 u76 76),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2143,(R (R Z6194 u34 34) u98 98),Z2143,Z2143⟩,⟨(R Z3014 u90 90),(R Z7832 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),Z4440,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1306,(R Z5228 u90 90),Z1306,Z1306⟩,⟨Z2364,(R Z6802 u88 88),Z2364,Z2364⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z748 79),(R Z4781 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1516 32),(R Z5426 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2542 49),(R Z7208 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z987 28),(R Z4934 u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2030,(R Z5778 u100 100),Z2030,Z2030⟩,⟨Z2875,Z7581,Z2875,Z2875⟩⟩,⟨⟨(R Z349 u72 72),(R Z4064 u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1181,Z5068,Z1181,Z1181⟩,⟨(R Z2212 u44 44),(R (R Z6494 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3071⟩,⟨⟨(R u15 Z634 15),(R Z4574 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5294,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2395 u102 102),(R Z7039 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z788 79),(R Z4801 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u32 (R u28 Z1619 28) 32),(R Z5517 u90 90),(R u32 (R u28 Z1619 28) 32),(R u32 (R u28 Z1619 28) 32)⟩,⟨(R u113 Z2622 113),(R (R Z7250 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,(R Z4965 u76 76),Z1027,Z1027⟩,⟨(R u38 Z2046 38),Z5833,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2930 49),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4198 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,(R Z5113 u90 90),Z1235,Z1235⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6555 u34 34) u98 98),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z693 u6 6),Z4718,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1452,Z5326,Z1452,Z1452⟩,⟨(R Z2476 u44 44),(R (R Z7093 u88 88) u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z888,(R (R Z4823 u72 72) u90 90),Z888,Z888⟩,⟨Z1809,(R (R Z5549 u90 90) u100 100),Z1809,Z1809⟩,⟨Z2678,(R (R Z7359 u34 34) u98 98),Z2678,Z2678⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3876,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1075,(R Z4989 u76 76),Z1075,Z1075⟩,⟨Z2105,Z5866,Z2105,Z2105⟩,⟨Z2977,(R (R Z7748 u34 34) u98 98),Z2977,Z2977⟩⟩,⟨⟨Z478,(R Z4374 u90 90),Z478,Z478⟩,⟨(R u28 Z1290 28),Z5189,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2343,Z6751,Z2343,Z2343⟩,Z3197⟩,⟨⟨Z716,(R (R Z4750 u72 72) u76 76),Z716,Z716⟩,⟨Z1496,Z5362,Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨Z939,(R Z4883 u72 72),Z939,Z939⟩,⟨Z1912,(R Z5578 u90 90),Z1912,Z1912⟩,⟨(R u49 Z2719 49),(R Z7490 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z975 28),(R Z4913 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2007,Z5702,Z2007,Z2007⟩,⟨(R u127 Z2837 127),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R (R Z4012 u72 72) u100 100),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1141,(R Z5041 u76 76),Z1141,Z1141⟩,⟨(R (R Z2162 u34 34) u44 44),(R Z6294 u88 88),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,Z3018⟩,⟨⟨(R u79 Z557 79),Z4456,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u28 Z1343 28),(R Z5233 u90 90),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u38 Z2368 38),Z6817,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z754 79),(R (R Z4785 u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1535,(R Z5430 u90 90),Z1535,Z1535⟩,⟨(R u49 Z2548 49),(R Z7214 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z4938 u76 76) u90 90),Z999,Z999⟩,⟨(R u38 Z2034 38),(R Z5783 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2891,(R (R Z7590 u34 34) u98 98),Z2891,Z2891⟩⟩,⟨⟨(R Z374 u6 6),(R (R Z4082 u76 76) u100 100),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1189,Z5076,Z1189,Z1189⟩,⟨(R u108 Z2219 108),Z6530,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5307,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2400 u102 102),Z7046,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4807 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5522 u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7256 u34 34) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,(R (R Z4971 u76 76) u90 90),Z1048,Z1048⟩,⟨Z2050,Z5843,Z2050,Z2050⟩,⟨(R u113 Z2946 113),Z7717,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4238,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1259,Z5137,Z1259,Z1259⟩,⟨Z2318,(R (R (R Z6563 u34 34) u98 98) u118 118),Z2318,Z2318⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z697 u6 6),(R (R Z4736 u72 72) u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1468 u31 31),(R Z5332 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u108 Z2491 108),Z7100,(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u127 Z3293 127)⟩,⟨⟨Z906,(R Z4836 u72 72),Z906,Z906⟩,⟨(R Z1814 u100 100),(R Z5562 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2686,(R Z7407 u88 88),Z2686,Z2686⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1080,(R (R Z5013 u76 76) u100 100),Z1080,Z1080⟩,⟨Z2110,(R (R Z5915 u34 34) u98 98),Z2110,Z2110⟩,⟨Z2987,(R (R Z7753 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨Z484,(R Z4398 u90 90),Z484,Z484⟩,⟨Z1294,Z5204,Z1294,Z1294⟩,⟨Z2348,Z6763,Z2348,Z2348⟩,Z3202⟩,⟨⟨(R u15 Z728 15),(R (R Z4758 u72 72) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1501 32),Z5398,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2529 113),(R Z7168 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3399⟩,⟨⟨Z949,(R Z4890 u72 72),Z949,Z949⟩,⟨(R Z1922 u102 102),(R Z5582 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2744 113),(R Z7500 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z979 28),(R Z4918 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2016,(R Z5765 u100 100),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R (R Z7550 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4038 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1154 u31 31),(R Z5052 u76 76),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2168,(R (R (R Z6362 u34 34) u88 88) u98 98),Z2168,Z2168⟩,(R u127 Z3050 127)⟩,⟨⟨(R u28 Z579 28),Z4484,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨Z2378,(R (R Z6840 u34 34) u98 98),Z2378,Z2378⟩,(R u63 Z3239 63)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4791 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5491,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2576 113),Z7226,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z4949 u76 76),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u118 118),Z7614,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z378,(R Z4108 u76 76),Z378,Z378⟩,⟨(R u32 Z1193 32),(R Z5102 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2229,(R (R Z6539 u34 34) u98 98),Z2229,Z2229⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z659 79),Z4676,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5311,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7072 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4812 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z5529 u90 90),Z1765,Z1765⟩,⟨Z2645,(R Z7307 u88 88),Z2645,Z2645⟩,Z3553⟩⟩,⟨⟨⟨Z160,Z3849,Z160,Z160⟩,⟨Z1057,(R (R Z4976 u76 76) u90 90),Z1057,Z1057⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5853,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4260 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1277,(R Z5154 u100 100),Z1277,Z1277⟩,⟨Z2328,Z6731,Z2328,Z2328⟩,(R u127 Z3166 127)⟩,⟨⟨(R u70 Z706 70),(R (R (R Z4741 u72 72) u76 76) u100 100),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1481,(R Z5337 u90 90),Z1481,Z1481⟩,⟨(R u108 Z2497 108),(R Z7126 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3317⟩,⟨⟨Z913,(R (R Z4863 u72 72) u100 100),Z913,Z913⟩,⟨Z1825,(R Z5568 u90 90),Z1825,Z1825⟩,⟨Z2695,(R (R Z7444 u34 34) u98 98),Z2695,Z2695⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z3974 u72 72) u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1089,(R (R Z5017 u76 76) u100 100),Z1089,Z1089⟩,⟨Z2125,(R (R Z5991 u34 34) u98 98),Z2125,Z2125⟩,⟨Z2994,(R (R (R Z7764 u34 34) u98 98) u118 118),Z2994,Z2994⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4410 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1298,(R Z5208 u90 90),Z1298,Z1298⟩,⟨Z2354,(R Z6779 u88 88),Z2354,Z2354⟩,Z3213⟩,⟨⟨(R u15 Z734 15),(R Z4767 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1506,Z5415,Z1506,Z1506⟩,⟨(R u113 Z2533 113),Z7185,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3420⟩,⟨⟨Z953,(R Z4894 u72 72),Z953,Z953⟩,⟨(R u38 Z1938 38),(R Z5586 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2765 38),(R Z7515 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z4901 u72 72),Z966,Z966⟩,⟨(R u38 (R (R Z1950 u6 6) u34 34) 38),Z5636,(R u38 (R (R Z1950 u6 6) u34 34) 38),(R u38 (R (R Z1950 u6 6) u34 34) 38)⟩,⟨Z2775,(R (R (R Z7522 u34 34) u88 88) u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),(R Z3992 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u70 Z1108 70),(R Z5031 u76 76),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2135,(R (R Z6130 u34 34) u98 98),Z2135,Z2135⟩,⟨Z3008,Z7781,Z3008,Z3008⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4419 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u28 Z1303 28),(R Z5222 u90 90),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u38 Z2359 38),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z744 79),(R Z4776 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1513 32),(R (R Z5421 u90 90) u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2538 113),(R Z7202 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z984 28),(R (R Z4927 u76 76) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2027,(R Z5774 u100 100),Z2027,Z2027⟩,⟨Z2859,(R Z7563 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),(R Z4058 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),Z5061,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2181,(R Z6398 u88 88),Z2181,Z2181⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z621 15),(R Z4560 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1390 u92 92),(R Z5276 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2387,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2387,Z2387⟩,(R u127 Z3249 127)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4798 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5511 u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),Z7247,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z4959 u76 76),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u38 Z2043 38),Z5827,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2920 49),(R (R Z7691 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1200 32),(R Z5110 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2280 108),(R (R Z6546 u34 34) u98 98),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z683,Z4709,Z683,Z683⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5323,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7088 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z885,(R (R Z4819 u72 72) u90 90),Z885,Z885⟩,⟨Z1789,(R (R Z5546 u90 90) u100 100),Z1789,Z1789⟩,⟨Z2669,(R (R Z7318 u88 88) u118 118),Z2669,Z2669⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3868,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1071,(R Z4986 u76 76),Z1071,Z1071⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨Z2968,(R (R Z7741 u34 34) u98 98),Z2968,Z2968⟩⟩,⟨⟨Z471,(R Z4332 u100 100),Z471,Z471⟩,⟨(R Z1286 u90 90),Z5175,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,Z6748,Z2339,Z2339⟩,Z3194⟩,⟨⟨Z713,(R (R Z4747 u72 72) u76 76),Z713,Z713⟩,⟨Z1493,Z5356,Z1493,Z1493⟩,⟨(R u49 Z2515 49),(R (R Z7131 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3352⟩,⟨⟨Z924,(R Z4876 u72 72),Z924,Z924⟩,⟨(R u38 Z1873 38),(R Z5574 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2700,(R Z7472 u118 118),Z2700,Z2700⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R (R Z4907 u76 76) u90 90),Z971,Z971⟩,⟨Z2002,(R Z5671 u100 100),Z2002,Z2002⟩,⟨(R u63 Z2824 63),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z4000 u72 72),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1129,(R Z5038 u76 76),Z1129,Z1129⟩,⟨Z2146,(R (R Z6195 u34 34) u98 98),Z2146,Z2146⟩,(R Z3015 u90 90)⟩,⟨⟨(R u79 Z551 79),Z4448,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1307,(R Z5229 u90 90),Z1307,Z1307⟩,⟨(R u38 Z2365 38),(R Z6803 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z749 79),(R Z4782 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1519,(R Z5427 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R Z7211 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z988 28),(R Z4935 u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u38 Z2031 38),(R Z5779 u100 100),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2878,Z7585,Z2878,Z2878⟩⟩,⟨⟨Z359,(R (R Z4066 u76 76) u90 90),Z359,Z359⟩,⟨(R u32 Z1184 32),Z5069,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2214 u44 44),(R (R Z6495 u34 34) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u28 Z3086 28)⟩,⟨⟨(R u79 Z645 79),(R Z4576 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u28 Z1396 28),Z5295,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2396 u102 102),Z7040,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z4803 u72 72) u100 100),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5518 u90 90),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2623 113),(R (R Z7251 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1038,(R (R Z4966 u76 76) u90 90),Z1038,Z1038⟩,⟨Z2047,Z5834,Z2047,Z2047⟩,⟨(R u49 Z2932 49),(R (R Z7696 u34 34) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4200 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1236,(R Z5114 u90 90),Z1236,Z1236⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z6558 u34 34) u98 98),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z694,(R (R Z4733 u72 72) u76 76),Z694,Z694⟩,⟨Z1455,(R Z5327 u90 90),Z1455,Z1455⟩,⟨(R Z2477 u44 44),(R Z7094 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z889,(R (R Z4824 u72 72) u90 90),Z889,Z889⟩,⟨Z1810,(R (R Z5550 u90 90) u100 100),Z1810,Z1810⟩,⟨Z2680,(R Z7400 u88 88),Z2680,Z2680⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3877,(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1076,(R Z4990 u76 76),Z1076,Z1076⟩,⟨Z2107,Z5870,Z2107,Z2107⟩,⟨Z2978,(R (R Z7750 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z480,(R (R Z4382 u90 90) u100 100),Z480,Z480⟩,⟨(R u28 Z1291 28),Z5191,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2344,(R (R Z6754 u34 34) u98 98),Z2344,Z2344⟩,Z3198⟩,⟨⟨(R u70 Z717 70),(R Z4751 u72 72),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1497,(R Z5374 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R (R Z7136 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3394⟩,⟨⟨Z940,(R Z4886 u72 72),Z940,Z940⟩,⟨(R Z1918 u102 102),(R Z5579 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2738 113),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,(R Z4914 u76 76),Z976,Z976⟩,⟨Z2009,Z5706,Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R Z7539 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R Z4018 u72 72),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1142,(R Z5043 u76 76),Z1142,Z1142⟩,⟨(R u108 Z2163 108),(R (R Z6310 u34 34) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z562 u76 76),Z4458,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u28 Z1344 28),(R Z5234 u90 90),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2371,(R (R Z6829 u34 34) u98 98),Z2371,Z2371⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z757 79),(R Z4786 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1536,Z5431,Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z7216,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,(R Z4939 u76 76),Z1000,Z1000⟩,⟨Z2035,(R Z5785 u100 100),Z2035,Z2035⟩,⟨Z2902,(R (R Z7591 u34 34) u98 98),Z2902,Z2902⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4084 u76 76) u100 100),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u32 Z1190 32),(R Z5088 u90 90),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2223 108),(R (R Z6534 u34 34) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5308,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2401,(R Z7051 u118 118),Z2401,Z2401⟩,(R u127 Z3260 127)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5525 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7276 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3538⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1051,(R (R Z4972 u76 76) u90 90),Z1051,Z1051⟩,⟨Z2055,Z5845,Z2055,Z2055⟩,⟨(R u113 Z2947 113),(R Z7730 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4242,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1260,(R Z5149 u100 100),Z1260,Z1260⟩,⟨Z2319,(R (R (R Z6564 u34 34) u98 98) u118 118),Z2319,Z2319⟩,(R u127 Z3163 127)⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4737 u72 72) u76 76) u90 90),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1470 u31 31),(R Z5333 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u108 Z2492 108),Z7106,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3295 127)⟩,⟨⟨Z909,(R Z4842 u72 72),Z909,Z909⟩,⟨(R Z1815 u100 100),(R Z5563 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2688,(R (R Z7409 u88 88) u118 118),Z2688,Z2688⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1081,(R (R Z5014 u76 76) u100 100),Z1081,Z1081⟩,⟨Z2115,Z5931,Z2115,Z2115⟩,⟨Z2989,(R (R Z7755 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨Z485,(R Z4400 u90 90),Z485,Z485⟩,⟨Z1295,Z5205,Z1295,Z1295⟩,⟨Z2349,(R Z6765 u88 88),Z2349,Z2349⟩,Z3203⟩,⟨⟨(R u15 Z730 15),(R Z4761 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1502 32),Z5400,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 Z2530 113),(R Z7174 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨Z950,(R Z4891 u72 72),Z950,Z950⟩,⟨Z1923,(R Z5583 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z4921 u76 76),Z980,Z980⟩,⟨Z2019,(R Z5768 u100 100),Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R Z7551 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4042 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R Z5054 u76 76),Z1167,Z1167⟩,⟨Z2169,(R (R (R Z6363 u34 34) u88 88) u98 98),Z2169,Z2169⟩,(R u127 Z3051 127)⟩,⟨⟨(R u28 Z582 28),Z4498,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1382,(R Z5248 u100 100),Z1382,Z1382⟩,⟨Z2380,(R (R Z6841 u34 34) u98 98),Z2380,Z2380⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z762 15),(R Z4792 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5496,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7238 u34 34) u98 98),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4950 u76 76),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2039,Z5823,Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u118 118),Z7617,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z379 u6 6),(R Z4110 u76 76),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u32 Z1196 32),(R Z5103 u90 90),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2241,(R (R Z6540 u34 34) u98 98),Z2241,Z2241⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z660 79),Z4678,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5313 u90 90),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7080 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4813 u72 72) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1770,(R Z5530 u90 90),Z1770,Z1770⟩,⟨Z2647,(R Z7309 u88 88),Z2647,Z2647⟩,Z3555⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1058,(R (R Z4977 u76 76) u90 90),Z1058,Z1058⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5854,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z7737 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4266,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1280,Z5165,Z1280,Z1280⟩,⟨Z2329,(R Z6734 u88 88),Z2329,Z2329⟩,Z3175⟩,⟨⟨(R u70 Z708 70),(R (R Z4743 u72 72) u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1482,(R Z5338 u90 90),Z1482,Z1482⟩,⟨(R u108 Z2498 108),Z7127,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3318⟩,⟨⟨(R Z914 u90 90),(R (R Z4864 u72 72) u100 100),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1828,(R Z5569 u90 90),Z1828,Z1828⟩,⟨(R Z2696 u100 100),(R (R Z7446 u34 34) u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z3976 u72 72) u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1091,(R (R Z5018 u76 76) u100 100),Z1091,Z1091⟩,⟨Z2130,Z5994,Z2130,Z2130⟩,⟨Z2997,(R (R Z7765 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R Z507 u76 76),(R Z4412 u90 90),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 Z1299 28),(R Z5212 u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2355,(R (R Z6783 u34 34) u98 98),Z2355,Z2355⟩,Z3215⟩,⟨⟨(R u15 Z735 15),(R Z4768 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1507,Z5416,Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z7188 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3433⟩,⟨⟨Z960,(R Z4895 u72 72),Z960,Z960⟩,⟨(R u38 (R Z1945 u34 34) 38),(R Z5612 u100 100),(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u38 Z2767 38),(R Z7518 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26264 ok26264)
