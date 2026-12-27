import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s35106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 8560117993903508357140) (lf 57349)) (node (lf 1351843) (lf 136352529055856) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 7822284274044454305838) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 1004400584578973734) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3309929) (lf 8707755005684329529380) (lf 13624254603)) (node (lf 129205167055019) (lf 954842293356625936) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 9150548936441364922432) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 891816085010505788) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 107212584878104) (lf 8117414170323392626744) (lf 10182981046450943836164)) (node (lf 16308953267) (lf 9150449835259330035736) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 9298276025712291807322) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980598971) (lf 828739301008310280) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 963877534855512118) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12953526425) (lf 8265105201110486532124) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 1044940126306500620) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050817) (lf 6789167508031340363788) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335435) (lf 3162439) (lf 8707854076080038838292) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 6198808649475800924176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369674949) (lf 9150566940944269787182) (lf 15369674949) (lf 15369674949)) (node (lf 108807751488355205487820840) (lf 860288695306485802) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 702640716170477700) (lf 3219847) (lf 7305757421183091310630) (lf 702640716170477700)) (node (lf 7315218445) (lf 702645109854011416) (lf 7315218445) (lf 7315218445)) (node (lf 120410953392339) (lf 1008923970718318668) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867123) (lf 1004413780731969604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 107212853313564) (lf 1062950674914705464) (lf 5838675991)) (node (lf 103366442500260) (lf 8265105198911463276568) (lf 103366442500260) (lf 103366442500260)) (node (lf 6510256153) (lf 122606955347976) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792889672658288700) (lf 1062940778772611080) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 954870336271843392) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916399583387) (lf 8264925063722461151272) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 860288693830090772) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7231952416195958210572) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3162451) (lf 8560054952304818077732) (lf 11074117765)) (node (lf 22542605918217) (lf 9150341744470226436112) (lf 22542605918217) (lf 22542605918217)) (node (lf 15570878660) (lf 1116992771199991862) (lf 15570878660) (lf 15570878660)) (node (lf 7449960523) (lf 105014769909802) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892968591) (lf 756694357259911184) (lf 7231970447087142141994) (lf 13892968591)) (node (lf 131403384971431) (lf 8264898033328603856920) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933397) (lf 963883577471844430) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 1062972120894373958) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410069) (lf 963877533915988008) (lf 8707908141265799938108) (lf 3825410069)) (node (lf 100617327796375) (lf 7600815248872875294748) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 122610311200776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 1062952873400696840) (lf 1056891) (lf 1056891))) (node (node (lf 1826971) (lf 13087146060) (lf 1826971) (lf 1826971)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1062954525352886292) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 8560172032700990390284) (lf 3473693) (lf 3473693)))) (node (node (node (lf 891803995751956615) (lf 3318163) (lf 7231970443788607258660) (lf 891803995751956615)) (node (lf 57728185999369) (lf 9150422809263519252496) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 954868679756578880) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930637) (lf 122607492825138) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570453523) (lf 107212048302096) (lf 7453313365971596410930) (lf 5570453523)) (node (lf 335889) (lf 6863008534118911098904) (lf 335889) (lf 335889)) (node (lf 121510330785989) (lf 1117009263874408532) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456441) (lf 122609640308818) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361555) (lf 954870335063883822) (lf 1062957271984472132) (lf 10537361555)) (node (lf 66524816023593) (lf 864776895462899740) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057741) (lf 1004400582834143244) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 6272631652368769122316) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 1135023667417153620) (lf 6509830161) (lf 6509830161)) (node (lf 516155) (lf 9150548923247225389096) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1004411579561197604) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 1062926485658894348) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 8560136008302017871892) (lf 155659)) (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 864786793483468846) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 882810541465698342) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3408241) (lf 8707773020082839044132) (lf 13624500363)) (node (lf 1053944579064422562) (lf 8265123208911926280208) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 1008911877164236864) (lf 16040714439) (lf 16040714439)) (node (lf 7584194665) (lf 945860937725395004) (lf 7584194665) (lf 7584194665))) (node (node (lf 117108257235091) (lf 963877532842246168) (lf 7748515317645549535288) (lf 117108257235091)) (node (lf 8929061901273685835922) (lf 1008889885857775640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951430) (lf 1135043453861691504) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 738671705165299720) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 864793393975787578) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711622809) (lf 9298140883638609985564) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 1062926485121916940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1157563659344150720) (lf 7748398199865981878284) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1089541) (lf 3342663) (lf 6936723459416915230756) (lf 1089541)) (node (lf 127005338443943) (lf 702640714223419408) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630151012359) (lf 1116988373153480750) (lf 56630151012359) (lf 56630151012359)) (node (lf 13282196226605860028456) (lf 882810541734133802) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 85771571798148) (lf 3506557) (lf 8707745999584586399782) (lf 85771571798148)) (node (lf 499725) (lf 8264843990133075312664) (lf 499725) (lf 499725)) (node (lf 120410819158163) (lf 1008926169741606988) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 1044957722250641476) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 981891931620196380) (lf 8707746011679214305340) (lf 10268893319)) (node (lf 103366442385556) (lf 981868289167409176) (lf 103366442385556) (lf 103366442385556)) (node (lf 1549304248285167640) (lf 122607894986760) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067180221) (lf 909820588183601160) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270363) (lf 105564055928896) (lf 270363) (lf 270363)) (node (lf 9224227824150620029098) (lf 7084369471799921393704) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 882810540257738772) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 828739305035202572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3293523) (lf 6936777502612443775012) (lf 13221798021)) (node (lf 7046766631) (lf 7822203192758487072784) (lf 7046766631) (lf 7046766631)) (node (lf 43435877294091) (lf 9150449853951027707962) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957193) (lf 878301992559493136) (lf 8707709972986590625834) (lf 1140957193)) (node (lf 1071961176664260774) (lf 6715398552731947221016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 46734814781461) (lf 9150593980134220103758) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278484) (lf 92369916395560) (lf 8707755023276515573828) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 9150341751067296202780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 129757338238984) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105595) (lf 1062970465587003400) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 954876383787122766) (lf 1564815) (lf 1564815)) (node (lf 12953559227) (lf 1008898681950797864) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 860278799299035172) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8707754992490189996044) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 8117414159328276348964) (lf 9740061023700435124228)) (node (lf 128105521160357) (lf 7896071233846752313360) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625469003) (lf 105560633081920) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389501005) (lf 891817741928415288) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 756688302966595608) (lf 8560136024794692288562) (lf 12013707411)) (node (lf 925713) (lf 9150404799263056248856) (lf 925713) (lf 925713)) (node (lf 120960574963908) (lf 9150566962934502342742) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200477880) (lf 120959097798748) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 945866980207509578) (lf 12550627475)) (node (lf 11511308769138242289688) (lf 9150449837458353291292) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 51132995575837) (lf 1004406080392364044) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 7305649320498383061004) (lf 8658067577) (lf 8658067577))) (node (node (lf 12953329821) (lf 1117010363385823267) (lf 12953329821) (lf 12953329821)) (node (lf 1564859) (lf 9150593959243499175976) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 1004418176631062564) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 8707601874500905631764) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 8117450179329202356244) (lf 1138821)) (node (lf 11342749829) (lf 7084234350616960499728) (lf 11342749829) (lf 11342749829)) (node (lf 1663171) (lf 1116988373153185838) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 3178869) (lf 6936741474914936373286) (lf 42333143932939)) (node (lf 352293) (lf 9298167898639304491024) (lf 352293) (lf 352293)) (node (lf 15101190289) (lf 1135012667536048192) (lf 15101190289) (lf 15101190289)) (node (lf 7852679251) (lf 1044957721713770556) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525703317) (lf 1116999920173121560) (lf 8117459206319666413624) (lf 117108525703317)) (node (lf 12685041829) (lf 7896134288639582126104) (lf 12685041829) (lf 12685041829)) (node (lf 9076798001593970114710) (lf 122604941836296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084829) (lf 765702099425329160) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730843) (lf 963877535123947578) (lf 121508719730843) (lf 121508719730843)) (node (lf 136901614182553) (lf 1134992876326748188) (lf 136901614182553) (lf 136901614182553)) (node (lf 794719) (lf 860277698713649172) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 765688910251900940) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 8707610890496253411364) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 6862945479326081286160) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430101703) (lf 9150422830154240180278) (lf 14430101703) (lf 14430101703)) (node (lf 16712016101) (lf 909832139498405930) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301723143) (lf 3408255) (lf 1062940779310055462) (lf 5301723143)) (node (lf 7315365925) (lf 6420223625954293252120) (lf 7315365925) (lf 7315365925)) (node (lf 8043744303020015894674) (lf 123152819290188) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 122608700784708) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 1116999920441557020) (lf 891816088097570876) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 9150593950447406153752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104575551798932480008470554) (lf 107764957872136) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224522429) (lf 891810587452260360) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319067) (lf 1116999922857476160) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 7084387486198430908456) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 909832138022010900) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7748479264659274694668) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 801730901410463780) (lf 2617368583)) (node (lf 2751766537) (lf 9297942718657935556624) (lf 2751766537) (lf 2751766537)) (node (lf 99739700883462732043010058) (lf 963872582355566650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787))) (node (node (lf 87970662170764) (lf 107212048007184) (lf 8560199070791429079082) (lf 87970662170764)) (node (lf 385065) (lf 7600842268271616311320) (lf 385065) (lf 385065)) (node (lf 6241820693) (lf 8265105231896812109908) (lf 6241820693) (lf 6241820693)) (node (lf 8121147497) (lf 122609103437898) (lf 8121147497) (lf 8121147497))) (node (node (lf 101165808427158) (lf 878301994572759086) (lf 8707773037675025088580) (lf 101165808427158)) (node (lf 1515577) (lf 9150368772665060474908) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1004384090159480844) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 6272559594774731063308) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 1117005970372755534) (lf 2214830105) (lf 2214830105)) (node (lf 16980091067) (lf 8265069178910537269288) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1004400584444756004) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 909804098328018956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3162467) (lf 7305793448880598712356) (lf 1138699)) (node (lf 127555698237606) (lf 9150449830861283524624) (lf 127555698237606) (lf 127555698237606)) (node (lf 51132458639373) (lf 9150512907644345892928) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906717924) (lf 990896933730746424) (lf 15906717924) (lf 15906717924))) (node (node (lf 14161240211) (lf 878297595049787416) (lf 882803391284674610) (lf 14161240211)) (node (lf 11216124835161132302352) (lf 837753101091291160) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 120960574849172) (lf 9298167937122211463254) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389615731) (lf 1062977070374420584) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 107214061568046) (lf 1062964968565866578) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 1008892084881031196) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 1004411577950584844) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034801) (lf 8707601870102859120652) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813465) (lf 119859854573658) (lf 15100813465) (lf 15100813465)) (node (lf 4362575929) (lf 9298275998224501112872) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 1044957720103157796) (lf 6778560549) (lf 6778560549)) (node (lf 3408183) (lf 6789167512429386874900) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8707773011286746021908) (lf 1138823)) (node (lf 1368103) (lf 8264825971336519286800) (lf 1368103) (lf 1368103)) (node (lf 11953868503918561476612) (lf 8043744282121173909550) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1908841) (lf 1062972118746890278) (lf 1908841) (lf 1908841))) (node (node (lf 5167620109) (lf 3342709) (lf 6936804525309719674918) (lf 5167620109)) (node (lf 4093992997) (lf 6198808653873847435288) (lf 4093992997) (lf 4093992997)) (node (lf 50033618231379) (lf 981901273039798348) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 1062972120223285308) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 878301993364799516) (lf 8117513249515194957880) (lf 14295474325)) (node (lf 12685090965) (lf 8265096191712208519192) (lf 12685090965) (lf 12685090965)) (node (lf 8120967255) (lf 122606552645640) (lf 8120967255) (lf 8120967255)) (node (lf 68727329366077) (lf 1044925280483049480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 1116999922454822970) (lf 121506572181645) (lf 121506572181645)) (node (lf 94902964506261946789871642) (lf 7600842277067709333544) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 860280997248581652) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 8560090967907697573900) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 7231889378995314442276) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 7822176171160722800656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630405) (lf 9298023804341949300790) (lf 1630405) (lf 1630405)) (node (lf 1117020816129425576) (lf 1044940128319766570) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745239183) (lf 3539327) (lf 7231952432688632627242) (lf 11745239183)) (node (lf 1433647) (lf 756688305382555672) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 138546787516492) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 990900782491205702) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 864783498371137576) (lf 8707809062073997606972) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 9298275989428408090648) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 122609103093768) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606779068) (lf 1062950674377408520) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826977) (lf 116561319460940) (lf 1826977) (lf 1826977)) (node (lf 4094124061) (lf 864783492532666408) (lf 4094124061) (lf 4094124061)) (node (lf 942147) (lf 990896931314827284) (lf 942147) (lf 942147)) (node (lf 3424537) (lf 7305793435686459179020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 7453313358275015016484) (lf 13355835527)) (node (lf 57727112224777) (lf 9150404794865009737744) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 9150593969139103825978) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 1044940128856637490) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 981891930814890000) (lf 1062942978333311018) (lf 3422724115)) (node (lf 4362461201) (lf 8264925054926368129048) (lf 4362461201) (lf 4362461201)) (node (lf 64327672045637) (lf 9150566961834990714964) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131113) (lf 1044957723190165586) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946378251) (lf 95668450983982) (lf 945863681672626244) (lf 1946378251)) (node (lf 31339772715033) (lf 9297978754052024352796) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 1004393985764278284) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 8559955859918876213260) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 1008922877850550356) (lf 2214797329) (lf 2214797329)) (node (lf 139101174472861) (lf 954855487496159272) (lf 139101174472861) (lf 139101174472861)) (node (lf 1597603) (lf 1004406082002976804) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 8707854071681992327180) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033517067) (lf 3342691) (lf 8560172045895129923620) (lf 5033517067)) (node (lf 3959775243) (lf 8265069165716397735952) (lf 3959775243) (lf 3959775243)) (node (lf 12249124504285601103884) (lf 9150539929242110165056) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1957999) (lf 105015709433912) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 864774695835664408) (lf 8707908135768241799218) (lf 46731190542357)) (node (lf 11289920813158002606098) (lf 7822284261949826400280) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5839151127) (lf 9150593986731289870426) (lf 5839151127) (lf 5839151127)) (node (lf 8255135803) (lf 129757338304620) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1135014320159031342) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107875993) (lf 7896134290838605381660) (lf 101717107875993) (lf 101717107875993)) (node (lf 139103053766813) (lf 945860934504169484) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 6936723446222775697420) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 123158389456992) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 7084387489496965791790) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676933) (lf 105014367256612) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 6936777493816350752788) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 8707691946493453205524) (lf 90117)) (node (lf 1368227) (lf 138551552344176) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 7896071250339426730030) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 860288695038050342) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3342697) (lf 891802893958037540) (lf 11476787339)) (node (lf 129204361715851) (lf 8265105194513416765456) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339913230) (lf 8265123235300205346880) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 891817742196850748) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046451145187332) (lf 927848735823216664) (lf 8560136028093227171896) (lf 10182981046451145187332)) (node (lf 12550824083) (lf 9298023787849274884120) (lf 12550824083) (lf 12550824083)) (node (lf 135804116164807) (lf 1117015860944175200) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 846753699786227720) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 1008913531129298998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711688377) (lf 8265123215508996046876) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 1044957718492545036) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018081) (lf 6936741460621285212172) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8707908119275567382548) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 6420169578360718196752) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 9298140893534214635566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282160193960349040680) (lf 860290894329774122) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79174300680324) (lf 3375485) (lf 8560136018197622521894) (lf 79174300680324)) (node (lf 499749) (lf 7600761203478323494936) (lf 499749) (lf 499749)) (node (lf 133605092925651) (lf 117655261069388) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 945863686705791044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691175955) (lf 927848736091652124) (lf 7305793462074738245692) (lf 3691175955)) (node (lf 103366442500244) (lf 963853890657894424) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120868889) (lf 105015306240008) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792889672121417788) (lf 828755793682972680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615939732) (lf 981891934036115520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001394393259) (lf 783718701655769128) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 1004403881905946644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 7453313345080875483148) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 8707628904894762926116) (lf 13221601413)) (node (lf 57727112241189) (lf 9297915697060171284496) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1135007169977909302) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 122606955954218) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187857) (lf 878294295977984016) (lf 7305757423382114566186) (lf 1187857)) (node (lf 131403384971407) (lf 756688307798474776) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 9150548944137946316878) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 108864469893190) (lf 16577880247) (lf 16577880247))) (node (node (lf 2214797321) (lf 1008898681950502947) (lf 1044938475428446268) (lf 2214797321)) (node (lf 135801968418983) (lf 8043537106642709839900) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 127556167467016) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 103361878130696) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 136352529055820) (lf 1237135) (lf 1237135)) (node (lf 68723839311901) (lf 864783494948585512) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 1062972117538930708) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 8707745985290935238668) (lf 3490077) (lf 3490077)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 7305757420083579682852) (lf 22541666230281)) (node (lf 101716168335525) (lf 864770298393133072) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 963875879145537600) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389533805) (lf 860290895269298232) (lf 8389533805) (lf 8389533805))) (node (node (lf 82814444134824463330082835) (lf 1116999919636250640) (lf 7748461271151486107698) (lf 82814444134824463330082835)) (node (lf 925737) (lf 7084369463003828371480) (lf 925737) (lf 925737)) (node (lf 121510330785941) (lf 9298276022413756923988) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956185273) (lf 1044956072647655516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 963865988708352046) (lf 8707773038774536716358) (lf 10537361547)) (node (lf 66524816023577) (lf 7896071240443822080028) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555702301) (lf 860288693293219852) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 6789140486433576091660) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 981902379597906006) (lf 6510092321) (lf 6510092321)) (node (lf 516151) (lf 8265123222106065813544) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 909832139095752740) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 6272631656766815633428) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 8707709960891962720276) (lf 286739)) (node (lf 2751766533) (lf 6420151563962208682000) (lf 2751766533) (lf 2751766533)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 8707854084876131860516) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 981863891120898064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 9150593972437638709312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8657969257) (lf 1004418178241675324) (lf 8657969257) (lf 8657969257))) (node (node (lf 10537312403) (lf 981891931351760920) (lf 8117450199120411656248) (lf 10537312403)) (node (lf 12685090995) (lf 83570400526360) (lf 12685090995) (lf 12685090995)) (node (lf 999917328870719638) (lf 14965792776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 846758097832804360) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 878307492936286266) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288604825) (lf 1008892085954936860) (lf 106115288604825) (lf 106115288604825)) (node (lf 1135028616763703452) (lf 1062972117002059788) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 8117333081340843999244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7231871364596804927524) (lf 872488965)) (node (lf 100616656707719) (lf 9150287701274697891856) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027664488512300269574) (lf 1135002771931398190) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016103) (lf 1004410480452206634) (lf 16712016103) (lf 16712016103))) (node (node (lf 3154255887) (lf 3539325) (lf 8707755006783841157158) (lf 3154255887)) (node (lf 892989) (lf 702645112269930520) (lf 892989) (lf 892989)) (node (lf 133605361377491) (lf 119854284357708) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 1062957277017636932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 1008913529384468508) (lf 882808888842813500) (lf 12282175639)) (node (lf 1499191) (lf 9150566928849641881624) (lf 1499191) (lf 1499191)) (node (lf 1549304248956256280) (lf 105015977410568) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139105067049149) (lf 990885382684229640) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 107215269527616) (lf 221207) (lf 221207)) (node (lf 9224227824150620029082) (lf 8264961092519480180776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 1004410478975811604) (lf 876645) (lf 876645)) (node (lf 3391763) (lf 7231970430594467725324) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3342675) (lf 7231925407792333471780) (lf 1105927)) (node (lf 31338833174537) (lf 8264925050528321617936) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 1116994970222952506) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726091) (lf 1004410480989077554) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035172900632860393480) (lf 878304191582781456) (lf 846770196219133994) (lf 10035172900632860393480)) (node (lf 1071961176664260750) (lf 6862972505321892069400) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 1117005965339525198) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 1044957722653294666) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 87971199107220) (lf 107213658914856) (lf 891820486144081988) (lf 87971199107220)) (node (lf 9076653869361651925142) (lf 9297915703657241051164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 12818743304) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1062977062656868360) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 963883583041880142) (lf 1826959) (lf 1826959)) (node (lf 106115557187741) (lf 92366493548584) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 1004393987374891044) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 7748542315054057996300) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 8560136017098110894116) (lf 9740061028098481635332)) (node (lf 101166412513444) (lf 8043645186436697161744) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132458688525) (lf 1116998268757835840) (lf 51132458688525) (lf 51132458688525)) (node (lf 110016824881924623630630988) (lf 1004411580903374904) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161191059) (lf 756688304778575896) (lf 8707709977384637136946) (lf 14161191059)) (node (lf 7583834153) (lf 7084387477402337886232) (lf 7583834153) (lf 7583834153)) (node (lf 990909030104334484) (lf 9298140915524447191126) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708339384) (lf 122610311397468) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 8707854105766852788298) (lf 14698111123)) (node (lf 12953526455) (lf 954848888547278876) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 882810539720867852) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 7453223273088327909388) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813469) (lf 1117010368419266646) (lf 15100813469) (lf 15100813469)) (node (lf 1564855) (lf 9298167911833444024360) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 990896932388569124) (lf 7315693605) (lf 7315693605)) (node (lf 3309875) (lf 6936723450620822208532) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 8707745989688981749780) (lf 1204357)) (node (lf 15369314469) (lf 684626313297985552) (lf 15369314469) (lf 15369314469)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1044940128051331110) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 3195253) (lf 8707628905994274553894) (lf 1946296333)) (node (lf 499755) (lf 1116971880479064080) (lf 499755) (lf 499755)) (node (lf 1843345) (lf 9298276011418640646208) (lf 1843345) (lf 1843345)) (node (lf 7852679219) (lf 1062952873400721468) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876933) (lf 1135014318682636312) (lf 8707755016679445807160) (lf 10268876933)) (node (lf 12685041813) (lf 8265069170114444247064) (lf 12685041813) (lf 12685041813)) (node (lf 6510272597) (lf 105013292728328) (lf 6510272597) (lf 6510272597)) (node (lf 68727732084797) (lf 828752495148040200) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 88521223348365) (lf 1008913531397734458) (lf 88521223348365) (lf 88521223348365)) (node (lf 9150449853405433495704) (lf 6862972514117985091624) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 778331) (lf 1004392886789505044) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 6789203536828359393292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3457357) (lf 6567806592340562624548) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 7084306408210998558736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 8265006136212335362102) (lf 15503909063) (lf 15503909063)) (node (lf 136904835899561) (lf 1004413778987139114) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301985295) (lf 3441023) (lf 8560090984400371990570) (lf 5301985295)) (node (lf 7315169293) (lf 6715371531134182948888) (lf 7315169293) (lf 7315169293)) (node (lf 8929188018558074372242) (lf 1117015860944044108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 1004413780866187334) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 1135014318951071772) (lf 7748542341442337062972) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 9298167903037351002136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 122608700391432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 945853783786012680) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1319063) (lf 1135012670153392192) (lf 1319063) (lf 1319063)) (node (lf 4362575931) (lf 8264979106917989695528) (lf 4362575931) (lf 4362575931)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 8560136003903971360780) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764852231) (lf 3293529) (lf 6936804524210208047140) (lf 4764852231)) (node (lf 7046766629) (lf 7084369458605781860368) (lf 7046766629) (lf 7046766629)) (node (lf 99740291233316286277107722) (lf 9150566947541339553850) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 1004418177570586674) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 927848735286345744) (lf 8707773023381373927466) (lf 1204243)) (node (lf 532527) (lf 7822203197156533583896) (lf 532527) (lf 532527)) (node (lf 7852433477) (lf 963886876006727764) (lf 7852433477) (lf 7852433477)) (node (lf 66528440295481) (lf 990907379560972370) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101165808427156) (lf 837765199141748782) (lf 909834884653596740) (lf 101165808427156)) (node (lf 35737953558569) (lf 7084369465202851627036) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 860277698176778252) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 1135020368882270286) (lf 2214830097) (lf 2214830097)) (node (lf 139100906021021) (lf 927833889731887144) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 860288694903832612) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 8707809035685718540300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2885787659) (lf 3195235) (lf 7453367401470543560740) (lf 2885787659)) (node (lf 127555698237604) (lf 9298023783451228373008) (lf 127555698237604) (lf 127555698237604)) (node (lf 59928551661581) (lf 7896161332227578953792) (lf 59928551661581) (lf 59928551661581)) (node (lf 16913375466) (lf 1004423675531460664) (lf 16913375466) (lf 16913375466))) (node (node (lf 14161436819) (lf 878301993096364056) (lf 891810590539431986) (lf 14161436819)) (node (lf 1466419) (lf 9150422813661565763608) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1117010363386036310) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 127556167565416) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1062970466124005468) (lf 1286173)) (node (lf 106115288719529) (lf 85769423781916) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 909804095509356556) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034785) (lf 738667312487628812) (lf 8658034785) (lf 8658034785))) (node (node (lf 12953329809) (lf 1117012567442522202) (lf 12953329809) (lf 12953329809)) (node (lf 96718788228421268288241696) (lf 7084369475098456277038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 1062939679261188132) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 6936741465019331723284) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 8117513229723985657876) (lf 1204359)) (node (lf 30239321546759) (lf 684626315713904656) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940561512599404548) (lf 8265105211006091182126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642343) (lf 105014501474342) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 86321394720907) (lf 3252619) (lf 8707691956389057855526) (lf 86321394720907)) (node (lf 2885984269) (lf 6420169582758764707864) (lf 2885984269) (lf 2885984269)) (node (lf 47834460741651) (lf 1008922871206674508) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315731) (lf 105015977869372) (lf 16846315731) (lf 16846315731))) (node (node (lf 7822122132367603810436) (lf 878304192388087836) (lf 945857084602859576) (lf 7822122132367603810436)) (node (lf 12416491669) (lf 954846691403137048) (lf 12416491669) (lf 12416491669)) (node (lf 6510272537) (lf 105014500835336) (lf 6510272537) (lf 6510272537)) (node (lf 68727329235005) (lf 1062939679260966920) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121508719730837) (lf 105564055633984) (lf 121508719730837) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 7822203205952626606120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1004396185324437524) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 8707664920497642422284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 7305676355290286866468) (lf 4630683653)) (node (lf 1384489) (lf 8043537100045640073232) (lf 1384489) (lf 1384489)) (node (lf 15637995717) (lf 963870381587398710) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 1044957720505810986) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 95668450910254) (lf 7453313361573549899818) (lf 13892722831)) (node (lf 3154468903) (lf 7600815246673852039192) (lf 3154468903) (lf 3154468903)) (node (lf 6241820755) (lf 1135043453861691468) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 878307491728326696) (lf 945859283626115132) (lf 1253401)) (node (lf 101717107957911) (lf 6420223628153316507676) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 115461539381256) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 882808885621522440) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269911) (lf 117660831105100) (lf 1269911) (lf 1269911)) (node (lf 8389107771) (lf 7600923341861002149928) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 1004423673115541524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 7453367388276404027404) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 3825541129) (lf 7084387473004291375120) (lf 3825541129) (lf 3825541129)) (node (lf 981897982089117834) (lf 9298167921729048674362) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930667) (lf 1044957721042681906) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570207763) (lf 1008895936393117712) (lf 6936804531906789441586) (lf 5570207763)) (node (lf 7583834159) (lf 783709905562746904) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 9298140914424935563348) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 1062972121699680338) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 107214061273134) (lf 8707854102468317904964) (lf 3959660571)) (node (lf 66524279136297) (lf 837755300114546716) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767885) (lf 860280996711710732) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023663) (lf 8707529812508821061644) (lf 2023663) (lf 2023663))) (node (node (lf 4362346521) (lf 116561319690324) (lf 4362346521) (lf 4362346521)) (node (lf 16980091037) (lf 9150539916047970631720) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 882810541331480612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 990868891620835340) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3178857) (lf 8707745998485074772004) (lf 9597722763)) (node (lf 7181131819) (lf 927820695592353808) (lf 7181131819) (lf 7181131819)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 122607895478328) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980732527781374738436) (lf 878307490654584856) (lf 7231970454783723536440) (lf 83418980732527781374738436)) (node (lf 11289920815357025861650) (lf 7896071238244798824472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7986667591) (lf 9298167939321234718810) (lf 7986667591) (lf 7986667591)) (node (lf 16980599027) (lf 666609712007053320) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 878307492667850806) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614297257) (lf 8265096193911231774748) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218709) (lf 1004418175020449804) (lf 139103322218709) (lf 139103322218709)) (node (lf 8657838145) (lf 8560036924712169029644) (lf 8657838145) (lf 8657838145))) (node (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 837765195719196718) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 122606553301028) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 6936804515414115024916) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 828743703081713684) (lf 155653)) (node (lf 1400995) (lf 1135043458626453624) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8043645202929371578414) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 1004403883113906214) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3244397) (lf 7748542328248197529636) (lf 11476885643)) (node (lf 129205167022219) (lf 963849492611383312) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893198023) (lf 981890279399964736) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 1004411581171810364) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321931657363) (lf 954870333587488792) (lf 8707709980683172020280) (lf 86321931657363)) (node (lf 16308986035) (lf 963853888912982040) (lf 16308986035) (lf 16308986035)) (node (lf 118211661586583) (lf 1135030259722092640) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 1062926485121237000) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 107214598438966) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12416524441) (lf 981870488190664732) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 1062926485121654796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249018049) (lf 7231889365801174908940) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1062930883705405460) (lf 1597587)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 1008901981559586862) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 846770194809847850) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 85771571798154) (lf 3391869) (lf 8707709970787567370278) (lf 85771571798154)) (node (lf 303117) (lf 7895909108658213191704) (lf 303117) (lf 303117)) (node (lf 118211795902611) (lf 1117010363385823308) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 1004418178778546244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 954870333855924252) (lf 7748515319844572790844) (lf 5838921751)) (node (lf 101167016476820) (lf 9150548914451132366872) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120967193) (lf 122607492284424) (lf 8120967193) (lf 8120967193)) (node (lf 114852675792886373586534460) (lf 846770192460890120) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414155484147122316) (lf 1008911880586788928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102816351084699) (lf 9150368779262130241576) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 860290892853379092) (lf 17248821469) (lf 17248821469)) (node (lf 3293449) (lf 8560117989505461846028) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3227987) (lf 765702104391434276) (lf 11074183301)) (node (lf 3825541159) (lf 6715398548333900709904) (lf 3825541159) (lf 3825541159)) (node (lf 50033081294923) (lf 8265006138411358617658) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 860288695843356722) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973581) (lf 783715955024183312) (lf 7453331375972059414570) (lf 1140973581)) (node (lf 131403384938639) (lf 9150341748868272947224) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045651) (lf 9150566958536455831630) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 122608835002438) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410057) (lf 1008898681950724136) (lf 1062952873937961020) (lf 3825410057)) (node (lf 135801968320663) (lf 8264898035527627112476) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 127558314950664) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 1062957271447273480) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 138546787221539) (lf 1564823) (lf 1564823)) (node (lf 8389107741) (lf 9150449844055423057960) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 105013293514772) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 882782500563746828) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3408225) (lf 7453331372673524531236) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 7600923328666862616592) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 981890277923455040) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194637) (lf 882810542673657912) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 828760195756130354) (lf 10134659219)) (node (lf 532497) (lf 819738700165857304) (lf 532497) (lf 532497)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754200477928) (lf 1044957723861254236) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12550643867) (lf 963877534318641198) (lf 8117513257211776352326) (lf 12550643867)) (node (lf 66524279021593) (lf 8265006121918684200988) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057693) (lf 1004403881369075724) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 6936714439023520940044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813401) (lf 1008923977362178134) (lf 10805813401) (lf 10805813401)) (node (lf 516143) (lf 981877085260431400) (lf 516143) (lf 516143)) (node (lf 7047258149) (lf 1004413778584485924) (lf 7047258149) (lf 7047258149)) (node (lf 3506477) (lf 6789140490831622602772) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 846758101591228436) (lf 77978150488493595035746308)) (node (lf 6778331173) (lf 6715299469142098378768) (lf 6778331173) (lf 6778331173)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1004413778718703654) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3482023) (lf 8707908128071660404772) (lf 1155085)) (node (lf 1053944578863022218) (lf 1008885488885170192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1843407) (lf 9298167925027583557696) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 1004423675799896124) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657349) (lf 1008913529116033048) (lf 8707746009480191049784) (lf 86321931657349)) (node (lf 12416606373) (lf 1116976278525280280) (lf 12416606373) (lf 12416606373)) (node (lf 1108007568553951382) (lf 122606552866852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 1062930883167813640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186381) (lf 107214866579514) (lf 103914386186381) (lf 103914386186381)) (node (lf 136902151184553) (lf 9150593952646429409308) (lf 136902151184553) (lf 136902151184553)) (node (lf 1135030266232471708) (lf 105012756643852) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3187075) (lf 8560054939110678544396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 7305658340891777351716) (lf 1409359877)) (node (lf 127005875314855) (lf 6420223621556246741008) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106338197510) (lf 9298276001523035996206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915945) (lf 891817740988891178) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5301739535) (lf 3359103) (lf 945847188998209574) (lf 5301739535)) (node (lf 892941) (lf 9150287705672744402968) (lf 892941) (lf 892941)) (node (lf 133605092909203) (lf 1117012562409111628) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566740) (lf 1062972120760156228) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429659287) (lf 89620667564060) (lf 7453376421863937851452) (lf 14429659287)) (node (lf 31339772796967) (lf 9298140881439586730008) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 103360468844552) (lf 1794139) (lf 1794139)) (node (lf 141304224653533) (lf 1062942977795899400) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221199) (lf 1116998268757737507) (lf 221199) (lf 221199)) (node (lf 9224227824150619963546) (lf 819747498674798632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 891817739512496148) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 7305757406889440149516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 7305712384087305895972) (lf 2617319431)) (node (lf 57727112241161) (lf 783705507516235792) (lf 57727112241161) (lf 57727112241161)) (node (lf 50032947060747) (lf 1135009369000869946) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956877) (lf 864780748316999696) (lf 8707746001783609655338) (lf 9731956877)) (node (lf 1071961176664227982) (lf 7084333434206809341976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 9298276019115222040654) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 1062960575552520266) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278484) (lf 1116999921246863400) (lf 7748542345840383574084) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 7084333436405832597532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 14966226952) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 129750157590536) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1008919579315667022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139101174472891) (lf 1116985074618302504) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 860280998322323492) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 8117477196528920117260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061028098951421958) (lf 3514795) (lf 8707709969688055742500) (lf 9740061028098951421958)) (node (lf 1044936279962468516) (lf 8265006115321614434320) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710733) (lf 8265069192104676802624) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554371817700) (lf 945860937456959544) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12013723795) (lf 878294296514854936) (lf 7305793456577180106802) (lf 12013723795)) (node (lf 7583637521) (lf 837753098675372056) (lf 7583637521) (lf 7583637521)) (node (lf 120960574963860) (lf 1008923971792142422) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153058410315186360) (lf 1062977062656868415) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 1062960570519355466) (lf 12550627467)) (node (lf 12416639145) (lf 963856087936237596) (lf 12416639145) (lf 12416639145)) (node (lf 68725718491165) (lf 1004410478438940684) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067553) (lf 7748371178268217606156) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805780625) (lf 1135024766928781398) (lf 10805780625) (lf 10805780625)) (node (lf 1564847) (lf 1116985074618597416) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1004423674189283364) (lf 7852564549) (lf 7852564549)) (node (lf 3326259) (lf 7231871355800711905300) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 882786898610257940) (lf 1335429)) (node (lf 15369281669) (lf 7822104113566684741648) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 954858786031042606) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3277173) (lf 6936777503711955402790) (lf 42333143965709)) (node (lf 352269) (lf 1134986279256981520) (lf 352269) (lf 352269)) (node (lf 15034073232) (lf 963883575726948428) (lf 15034073232) (lf 15034073232)) (node (lf 8255332403) (lf 1062954528037240892) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108257235077) (lf 878294296783290396) (lf 8707773031077955321912) (lf 117108257235077)) (node (lf 12013838485) (lf 9150512885654113337368) (lf 12013838485) (lf 12013838485)) (node (lf 8120885333) (lf 122605478772744) (lf 8120885333) (lf 8120885333)) (node (lf 70926889558077) (lf 846766893925957640) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914654638221) (lf 102265521045562) (lf 103914654638221) (lf 103914654638221)) (node (lf 1531963) (lf 7084333443002902364200) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 860278798225293332) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 6936777489418304241676) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 6789167521225479897124) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 756683907336044560) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 864791191529979958) (lf 14430036103) (lf 14430036103)) (node (lf 15638241449) (lf 945860936517435434) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731956875) (lf 3473791) (lf 8707664936990316838954) (lf 9731956875)) (node (lf 7315365901) (lf 6862945483724127797272) (lf 7315365901) (lf 7315365901)) (node (lf 8929206032956583854226) (lf 1135030259721961548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 945864786217418822) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 783718705078321192) (lf 8560199080687033729084) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 1116976278525575192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 108864469516296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910172) (lf 846777889042399240) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319055) (lf 1135014321366990912) (lf 1319055) (lf 1319055)) (node (lf 35738222026781) (lf 837761897184313384) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 945860935041040404) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 8707709956493916209164) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 7231952429390097743908) (lf 4765048839)) (node (lf 31338833158153) (lf 8264961079325340647440) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385788735498) (lf 9298140900131284402234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 990896933328093234) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 954870333050617872) (lf 8707854088174666743850) (lf 1543675923)) (node (lf 385041) (lf 7895990173451506008088) (lf 385041) (lf 385041)) (node (lf 5704818709) (lf 9150548947436481200212) (lf 5704818709) (lf 5704818709)) (node (lf 70926621122665) (lf 1004423677276291154) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269787) (lf 864786796906020910) (lf 8117513256112264724548) (lf 1269787)) (node (lf 35737953558553) (lf 819740901605031964) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 1004392886252634124) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 6936642381429482881036) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 963886881576763476) (lf 4362346525) (lf 4362346525)) (node (lf 12953559197) (lf 7896161319033439420456) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 1004403882979688484) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 945832895347048460) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033271307) (lf 3228003) (lf 7748515306650433257508) (lf 5033271307)) (node (lf 1400875) (lf 79172354015248) (lf 1400875) (lf 1400875)) (node (lf 59929625468941) (lf 8265096213702441074752) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817700) (lf 1044940129259290680) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 909824989048946738) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 864774696439644184) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839151175) (lf 9298276023513268551766) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 127558315049064) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 1116999921649516590) (lf 1062977063193772136) (lf 15944730714125)) (node (lf 106115288719513) (lf 1116978477548535836) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103053766869) (lf 909832137485139980) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658034753) (lf 6272640659568023879692) (lf 8658034753) (lf 8658034753))) (node (node (lf 15100813457) (lf 1135026965952036954) (lf 15100813457) (lf 15100813457)) (node (lf 106115557171361) (lf 8264961095818015064110) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638241477) (lf 1062954526426628132) (lf 15638241477) (lf 15638241477)) (node (lf 3473719) (lf 8117333085738890510356) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 8707809040083765051412) (lf 1597575)) (node (lf 56628540153895) (lf 9150269686876188377104) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940565910645915652) (lf 9150548926545760272430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 122606687518758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 86321394720901) (lf 3449251) (lf 828753598686363686) (lf 86321394720901)) (node (lf 7315218469) (lf 6715317487938654404632) (lf 7315218469) (lf 7315218469)) (node (lf 102158438002440724053245970) (lf 1135023662652096588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 122608163913788) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 864780749122306076) (lf 990893080876646456) (lf 1237015)) (node (lf 12684927125) (lf 9150539907251877609496) (lf 12684927125) (lf 12684927125)) (node (lf 8120885273) (lf 122606686879752) (lf 8120885273) (lf 8120885273)) (node (lf 68726792364093) (lf 846767993437601800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121508719730829) (lf 107215269232704) (lf 121508719730829) (lf 121508719730829)) (node (lf 94905178124558541550600218) (lf 7895990182247599030312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 860285395295158292) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 801717707270930444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 7453250307880231714852) (lf 4630814725)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 2751782949) (lf 2751782949)) (node (lf 1908935) (lf 100063074943030) (lf 1908935) (lf 1908935)) (node (lf 7315742795) (lf 1062954526829281322) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745222795) (lf 878285499884830736) (lf 8117396148228301717546) (lf 11745222795)) (node (lf 3154436111) (lf 7822176175558769311768) (lf 3154436111) (lf 3154436111)) (node (lf 5704933445) (lf 9150539936938691559502) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 1044943978019749958) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759285257) (lf 107213658619944) (lf 8560280145480326545468) (lf 31337759285257)) (node (lf 101717107859607) (lf 6862945485923151052828) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 122609640030216) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548160517701820) (lf 891816085010481160) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1269903) (lf 119859854393420) (lf 1269903) (lf 1269903)) (node (lf 68723570860061) (lf 7896071247040891846696) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1044940126843371540) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 7748515293456293724172) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 8707691955289546227748) (lf 13355901063)) (node (lf 7046897705) (lf 8264979093723850162192) (lf 7046897705) (lf 7046897705)) (node (lf 1053955576127045770) (lf 1116994970223247418) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194667) (lf 1062954527366152242) (lf 7584194667) (lf 7584194667))) (node (node (lf 5570224147) (lf 1008913528579162128) (lf 7231952437086679138354) (lf 5570224147)) (node (lf 7583686673) (lf 9150368770466037219352) (lf 7583686673) (lf 7583686673)) (node (lf 64327672045589) (lf 1008922872280514644) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131065) (lf 115456506216511) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 927848737299611694) (lf 990899677946413124) (lf 6107144219)) (node (lf 66524279136281) (lf 9150422815860589019164) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 1004396184787566604) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 666609718449569804) (lf 2023647) (lf 2023647))) (node (node (lf 6509830169) (lf 1117009263874179107) (lf 6509830169) (lf 6509830169)) (node (lf 1135012671898730652) (lf 8265105207707556298792) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 1004410480049553444) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8707908114877520871436) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10403029131) (lf 3211625) (lf 7453376408669798318116) (lf 10403029131)) (node (lf 32438747488267) (lf 7896161305839299887120) (lf 32438747488267) (lf 32438747488267)) (node (lf 43435743043599) (lf 8265105220901695832128) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 882810542942093372) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981046451145187346) (lf 83567984271384) (lf 7305757431078695960632) (lf 10182981046451145187346)) (node (lf 12550856883) (lf 8265006119719660945432) (lf 12550856883) (lf 12550856883)) (node (lf 5839052823) (lf 1117012562409291866) (lf 5839052823) (lf 5839052823)) (node (lf 16980599019) (lf 738667307118723080) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 107214598144054) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297241) (lf 954848890426392604) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709890928797) (lf 990896930777956364) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050873) (lf 8707610877302113878028) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 1135030264486920288) (lf 352291) (lf 352291)) (node (lf 9445602264933595545760) (lf 864786791067549742) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369543845) (lf 860280998456541222) (lf 15369543845) (lf 15369543845)) (node (lf 3326265) (lf 7231952420594004721684) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155655) (lf 3309885) (lf 7231970434992514236436) (lf 155655)) (node (lf 1466531) (lf 5756068777307456864272) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 860290894061338662) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3285391) (lf 8117477209723059650596) (lf 13624369291)) (node (lf 837765199679471754) (lf 9150548910053085855760) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 9150566950839874437184) (lf 16040714443) (lf 16040714443)) (node (lf 1076488969238724782) (lf 1004413780195098684) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10268876947) (lf 963859940656201752) (lf 7453367412465659838520) (lf 10268876947)) (node (lf 102816619585683) (lf 981868287690899480) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 76973598670856) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 1116999922186387510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16711622825) (lf 9150566931048665137180) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344028) (lf 1062954524816015372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17248821441) (lf 7305676342096147333132) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 6272640672762163413028) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 8264843985735028801552) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834057990151) (lf 9150593962542034059310) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044840) (lf 1004406082405629994) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 85771370446980) (lf 3416479) (lf 846767997195878438) (lf 85771370446980)) (node (lf 892965) (lf 8043483061248158040088) (lf 892965) (lf 892965)) (node (lf 133605361361107) (lf 1135024762163740748) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681444) (lf 1004423676336767044) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268893331) (lf 963877533110681628) (lf 8560172059089269456956) (lf 10268893331)) (node (lf 103366039732372) (lf 8265123213309972791320) (lf 103366039732372) (lf 103366039732372)) (node (lf 1549291054145634328) (lf 105015708942344) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139105067180253) (lf 882798990016725000) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414157133615890572) (lf 1008913531800387648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7010609527555859234970) (lf 9297942731852075089960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1004406080929234964) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 8707691942095406694412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3277139) (lf 6789203550022498926628) (lf 13221666949)) (node (lf 2751782921) (lf 7084333429808762830864) (lf 2751782921) (lf 2751782921)) (node (lf 58829174317131) (lf 864793390553235514) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040960235) (lf 1004403883919212594) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973577) (lf 878297594512916496) (lf 8560136020396645777450) (lf 1140973577)) (node (lf 855780147877691534) (lf 9297915701458217795608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 1008919573745631310) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 945866985240674378) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 1008913530189774888) (lf 7453376426261984362564) (lf 84626873552489231146975240)) (node (lf 7010591510958326464662) (lf 756690506821730332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 129755190755336) (lf 53332555817045) (lf 53332555817045)) (node (lf 115457138689183988937637950) (lf 1062960569982205960) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 138551552344140) (lf 1826967) (lf 1826967)) (node (lf 11658900736126696767516) (lf 9298023796645367906344) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925351) (lf 122605479559188) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 7453376395475658784780) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 7748479277853414228004) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 7822284257551779889168) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 1008911876090331200) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 1004410481391730744) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 7305757427780161077298) (lf 10403094675)) (node (lf 925761) (lf 819738702581776408) (lf 925761) (lf 925761)) (node (lf 121510330671253) (lf 981902374027870294) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315186360) (lf 1062972122370768988) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698127515) (lf 981880387217866798) (lf 8707809069770579001418) (lf 14698127515)) (node (lf 11511056563710617518104) (lf 864776897878818844) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718556749) (lf 860290892316508172) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105473) (lf 7231862344203410636812) (lf 2105473) (lf 2105473))) (node (node (lf 10805813393) (lf 117660831318102) (lf 10805813393) (lf 10805813393)) (node (lf 1581247) (lf 1008898683024703528) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 945860936114782244) (lf 7852630117) (lf 7852630117)) (node (lf 3309873) (lf 6936714443421567451156) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7748515297854340235284) (lf 1106053)) (node (lf 10773348921001831055364) (lf 6862873421732043227152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 95665028431918) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3506545) (lf 1062939679798427684) (lf 42332338626571)) (node (lf 8633913991695749628042) (lf 9150593946049359642640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695889) (lf 1116998268758130752) (lf 1695889) (lf 1695889)) (node (lf 1990771) (lf 1044940129527726140) (lf 1990771) (lf 1990771))) (node (node (lf 10537345173) (lf 107212585173016) (lf 882806689819557944) (lf 10537345173)) (node (lf 12416606357) (lf 1134990677303197720) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553853078) (lf 105012755791880) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 747687700647411720) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 954870335869190202) (lf 121506572230797) (lf 121506572230797)) (node (lf 136902151184537) (lf 1116978477548830748) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 122604942688268) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 8707628891700623392780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3375437) (lf 8560036937906308562980) (lf 2483101701)) (node (lf 100617059360903) (lf 6715371526736136437776) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 7084387493895012302902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 1004411579963850794) (lf 15638257833) (lf 15638257833))) (node (node (lf 5301723147) (lf 3383707) (lf 8707908129171172032550) (lf 5301723147)) (node (lf 4093943821) (lf 9297861658262689251352) (lf 4093943821) (lf 4093943821)) (node (lf 8929206034056162730178) (lf 1135026961187029068) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 107764958265412) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 107212853608476) (lf 8707755018878469062716) (lf 12282159251)) (node (lf 65424633258023) (lf 1008889886931681304) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 122608163454984) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224653501) (lf 846774590507466760) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 1116998268757762112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9224227823600260169882) (lf 9150404808059149271080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827459) (lf 1004411578487455764) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 7453331359479384997900) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 7748434241857140441124) (lf 4764803079)) (node (lf 3825541157) (lf 9150368766067990708240) (lf 3825541157) (lf 3825541157)) (node (lf 58829979639883) (lf 8265105217603160948794) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 1004411580500721714) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715085) (lf 878307490117713936) (lf 8707755008982864412714) (lf 10805715085)) (node (lf 8781505959233624260750) (lf 783709903146827800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852499029) (lf 8043744303011894837332) (lf 7852499029) (lf 7852499029)) (node (lf 66528440393785) (lf 1062972121162809418) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101165338640532) (lf 819750800632234030) (lf 8117477227315245695044) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 783712104586002460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 860268902083624972) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105567) (lf 6051198665889813790732) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 113262784806990) (lf 1318945) (lf 1318945)) (node (lf 12685107357) (lf 1134999473396219944) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 860285396368900132) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 8707773006888699510796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098951421956) (lf 3539297) (lf 846766897684250660) (lf 9740061028098951421956)) (node (lf 127554691580068) (lf 864770300809052176) (lf 127554691580068) (lf 127554691580068)) (node (lf 59929625468997) (lf 927847083871420480) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554371817700) (lf 1004418177973239864) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161207443) (lf 783715955561054232) (lf 7748515314347014651954) (lf 14161207443)) (node (lf 7583834129) (lf 7896044216647034552344) (lf 7583834129) (lf 7583834129)) (node (lf 117112082825364) (lf 9150593984532266614870) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200363192) (lf 1062977062656868447) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14698373275) (lf 95668451278894) (lf 990907374527807570) (lf 14698373275)) (node (lf 12416639129) (lf 981870486714155036) (lf 12416639129) (lf 12416639129)) (node (lf 123709890978005) (lf 891817738975625228) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658067521) (lf 8560027917512914272268) (lf 8658067521) (lf 8658067521))) (node (node (lf 12953329817) (lf 1008926176385433690) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 1134999473396514856) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1044940127917113380) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 8707610881700160389140) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 7748542319452104507412) (lf 1597573)) (node (lf 1026913085091496068) (lf 7895891089861657165840) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940565911115702338) (lf 9150539919346505515054) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15503777959) (lf 1062954526560845862) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167521805) (lf 3309941) (lf 801732000922091558) (lf 5167521805)) (node (lf 892971) (lf 9298275985030361579536) (lf 892971) (lf 892971)) (node (lf 1728595) (lf 963886874261880908) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1062952873400983612) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295441557) (lf 783715955829489692) (lf 909828287583830072) (lf 14295441557)) (node (lf 12685090981) (lf 7896161310237346398232) (lf 12685090981) (lf 12685090981)) (node (lf 5839167513) (lf 105014366601224) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 990882084149297160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386137229) (lf 107214866874426) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1004393986301149204) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 7231925394598193938444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 6936741473815424745508) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 7600815242275805528080) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 9150449851752004452406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016041) (lf 1004423674591936554) (lf 16712016041) (lf 16712016041))) (node (node (lf 9731956871) (lf 3506559) (lf 6936804527508742930474) (lf 9731956871)) (node (lf 11068532865973654683660) (lf 7084306412609045069848) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 8929206034056095482002) (lf 136347495825484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1004418178912763974) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 878301994170105896) (lf 8707773033276978577468) (lf 14429905047)) (node (lf 93696104730988573316399126) (lf 1134990677303492632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439179) (lf 122608834625544) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910140) (lf 1044936275599491080) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1564833) (lf 113262784528460) (lf 1564833) (lf 1564833)) (node (lf 68723839311931) (lf 9150422822457658785832) (lf 68723839311931) (lf 68723839311931)) (node (lf 876579) (lf 1004418175557320724) (lf 876579) (lf 876579)) (node (lf 3408153) (lf 846753703544717324) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 57728185999397) (lf 819734304535265296) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314768011) (lf 1008908578629353530) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224444023324234301610) (lf 1004423675128807474) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812111379) (lf 963877532305375248) (lf 8707908131370195288106) (lf 1812111379)) (node (lf 925743) (lf 8043564126041450856472) (lf 925743) (lf 925743)) (node (lf 7852433429) (lf 8265123246295321624660) (lf 7852433429) (lf 7852433429)) (node (lf 8658034805) (lf 1044950575089516626) (lf 8658034805) (lf 8658034805))) (node (node (lf 1946378259) (lf 878307492130979886) (lf 8707809066472044118084) (lf 1946378259)) (node (lf 66524816023607) (lf 9150404801462079504412) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 860278797688422412) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056415) (lf 7453151215494289850380) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 981901280086278228) (lf 6509830173) (lf 6509830173)) (node (lf 16980123837) (lf 8265096200508301541416) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 860290893927120932) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 8560280119092047478796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885804043) (lf 3309923) (lf 8117450188125295378468) (lf 2885804043)) (node (lf 3959808043) (lf 1116971880478769168) (lf 3959808043) (lf 3959808043)) (node (lf 12249124504285601153036) (lf 954868681635692608) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16913375460) (lf 1062972119954849848) (lf 16913375460) (lf 16913375460))) (node (node (lf 1220629) (lf 864774695634100248) (lf 945853786067976242) (lf 1220629)) (node (lf 63225878470707) (lf 7600923333064909127704) (lf 63225878470707) (lf 63225878470707)) (node (lf 7986667603) (lf 1008926170815397978) (lf 7986667603) (lf 7986667603)) (node (lf 8389615675) (lf 129755190820972) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025421) (lf 1135002774548742190) (lf 33537051025421) (lf 33537051025421)) (node (lf 136902151184567) (lf 1134992876326453276) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733455517) (lf 1004413776973873164) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657969249) (lf 6789149493632830849036) (lf 8657969249) (lf 8657969249))) (node (node (lf 15101075617) (lf 123156241973344) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728441) (lf 819750797209681966) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 1062939679261450276) (lf 15638241445) (lf 15638241445)) (node (lf 3506487) (lf 8707628896098669903892) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 945837293393559572) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 9297843639466133225488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115943859833552900) (lf 981880383795314734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860044900) (lf 860285396771553322) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 702640716170477700) (lf 3187075) (lf 7231970444888118886438) (lf 702640716170477700)) (node (lf 7315365931) (lf 7084252369413516525592) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020455122562727954) (lf 981902372551442508) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1126035163082014898) (lf 1004411581708681284) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3691192343) (lf 878307490923020316) (lf 8707908139066776682552) (lf 3691192343)) (node (lf 846777896962130068) (lf 8043744270026546003992) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8120967253) (lf 105014769303560) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672658419772) (lf 1044926379994693640) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6936696433977169445004) (lf 927848738507571264) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399648939) (lf 8043564134837543878696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1004400583371014164) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 6936804511016068513804) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 7748398213060121411620) (lf 10000375941)) (node (lf 31338833174565) (lf 756683909751963664) (lf 31338833174565) (lf 31338833174565)) (node (lf 1908933) (lf 1008906379606097974) (lf 1908933) (lf 1908933)) (node (lf 7315742763) (lf 1062972119015325738) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 8707691958588081111082) (lf 11745222791)) (node (lf 96218744414351) (lf 7895963151853741735960) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852433491) (lf 8265105228598277226574) (lf 7852433491) (lf 7852433491)) (node (lf 16712130743) (lf 1044957722384859206) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677893641) (lf 954870334661230632) (lf 8707854098070271393852) (lf 1677893641)) (node (lf 135802102669479) (lf 7084306414808068325404) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 120959097602056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060608667254972) (lf 1044938474622779400) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1564827) (lf 123158389325900) (lf 1564827) (lf 1564827)) (node (lf 4362575901) (lf 8043645199630836695080) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 8117450174931155845132) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 828752499174735908) (lf 13356032135)) (node (lf 7046766601) (lf 837748703044780048) (lf 7046766601) (lf 7046766601)) (node (lf 1053962173196812426) (lf 1135009369001164858) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389501035) (lf 105015306780722) (lf 8389501035) (lf 8389501035))) (node (node (lf 5570256915) (lf 89619862257680) (lf 7305739413381651562546) (lf 5570256915)) (node (lf 532521) (lf 9297942723055982067736) (lf 532521) (lf 532521)) (node (lf 64327135043605) (lf 9150593983432754987092) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121032761) (lf 115461539659858) (lf 8121032761) (lf 8121032761))) (node (node (lf 6107389979) (lf 954858789453594670) (lf 8707908145663846449220) (lf 6107389979)) (node (lf 35737953443865) (lf 9297996768450533867548) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767837) (lf 860285394758287372) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 6125057699778824273932) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 1117009268907638868) (lf 4362346513) (lf 4362346513)) (node (lf 532543) (lf 963862686750916648) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 891817740586237988) (lf 7315726437) (lf 7315726437)) (node (lf 3260711) (lf 1044912087149379596) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11476770955) (lf 3260777) (lf 7748524313849688014884) (lf 11476770955)) (node (lf 102816082649227) (lf 8265096187314162008080) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339946054) (lf 963875880890449984) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 1004410481660166204) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981044251920580612) (lf 89620398833688) (lf 7453331383668640809016) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 864774698855563288) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 1135026961187209306) (lf 7986667543) (lf 7986667543)) (node (lf 16980599003) (lf 765688905285599240) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 954870335600754742) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953526441) (lf 8043744272225569259548) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 1004423672578670604) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050849) (lf 747674511742386188) (lf 17249050849) (lf 17249050849))) (node (node (lf 417827) (lf 136350381572208) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 7600923345159537033262) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1062977070777794724) (lf 860285396503117862) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359035) (lf 8117396136133673811988) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35106 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40161019004913b015c11a47b9913a1ee2165c231046e184416552b1a32a08dc30684408f931f240d752af80761072956d22108391fce44e87f2a557015c0e652a98d524a9e20e881d112d4a9606c925aa54707a41ff52a18f66225a94fc5f908454a763b282c503994a6e02f8617086d4a6605f80bd004d4a5e02d8150883b101420e5295802e170c054529387d61afc095834aa52315ec2d3528f85c20b8c537528d897e135c269900e8967104c2594fed89ae134c7f6528b84021834901800f046d4a260ea83b5250f056c0c1528583ae21bc0c187c5902a1f12941c15f0df21264299528183da052293fc701075149f628f851518f949ee28f851517b949e6291851f0a2a2c8293bc3eb02560d1a1b0c36124ee2adc1ab8ab2a4ef0d8c1ae8ba886c30d941ad836115c549d63068638a4e72ab41dc8af2a4e311942398fd0a43f17f490f5015a02a13048ac526f8e961d4c39a525b880a00ec07f9221083912ce34e84b2975f2ebc92d5253882610342774b5da4a62da41d98b5c8867167436284330a1d49b66e38ee109923ac2935c1f1029912ce07984b28ab749ac5c6855b16e949ae2af8569196549a658083b315e5499e4d883b5133149962e5801d046d498e2cc81f10efe169a1d5c3e9075549860d881bb0291497e0f885a6975f497c1af8355175d497e5e28359186d49760248422a4b72ba456283531601496607584b4a4af0c24013827f02da0eb2257c59b0b3a12ba92ac6150c221d9217cc1ff05f1494e1dc83bf1891494638083aaa49f1e041fe524d882612ca925c5fb01514926301804f0c4a01ac923c8810f4b21843d2524584061834119524387ce07bc1eb83fc875b0fa41d6524187d21c041d6523f8caa022414642cd87da0b3291ec3e703d20fe291dd23b1f060a5c7da523b85560a4c7c7518b8552462a91cc5e30c4948de16492358d061a042ed523189ea14a220cc405083112262208489086d3f360a2813f1ea510063c384009f7f3f349188fbf08ca3f62918cfcd2462118c7e152338bc61072918c4691f9b3f3c7e6846f1f753c8e791813f1fe132e66558cb90a9632c27bdc25f048e3dea917cf2104923d2a916c76b0e4148ae096850ca2b711ac233915aa45317a420f481d90c22072913c1b1037605423d9c8610f6548961b286a8a4471014238817b23764754910c81f0f6b20243da521f809202a2386c5c70b921c328cac617232948761f3878703ee0ff290dc78703ee0ffa1ecc3d924331e041ff52178ede0fca90ac5910eee168a909c1f307fd48462fb85f320f5483e10b877d0ec94836207859f0b3a10da905c6e10dc61d92904c13f09ae03fa3f4c89f0fd140ae33186651969054e12882472055053e0a781b302a5481e07984b686670f8c19952058f422062901c5f701514806018841aa3ff103c02c80c1086d47f62fb91fb808202a28fcc08108b547de2ce8135004e05840e641818b22168c0c091f590ca1ef645387bc8df704b40a842178dfa1bec2ed40a98402085a052c0a5002202a211ac203046947ce040845ca32b080c8ca51f187ce1e141bb8400a3df0f9c20051ed82ba14d28f5c08108bd47a638184a70a7d479e2f991e58c9619c28f1c81110d721b443551e1807e039401351df825607bc1ba8150a3bb1be40af839aa3b716642be85a6a3b318ac37251d78172069e0f980d0834b06940d881a6a3ab137c06c8100841f179410751d38c0e015421751d183da05428e7c069239b1f4c3d0c8a10f411bbe0fc87d1041d1bae377874b0dd5472e0fc820ea393030c05151c78e6619ca8e2c1e50299470e04f818b032607328e0c3a10399221644d8884a37f1c6435551bd8d9204dc1a5482b9056227c40b51bb8bda00ec26f841ea373132c06d8100a36f1b2409b850ca36b1f543d8c8870f6146ce0d78857114e1f228d8c1b503660b343ad834ca35f46bc15382a51e0946be77e82ad1e3546b603f809e8a571b74267852a8f3310443cc50058c1a099c19e805b046d1e6632a808908b91e462f087a10f4a1e443cc889311021aa42d9862481cf403418b900481cb039c07281cc90671fa444f88908fb720cc3ed51ab87da0b2a39fc59f0d0a122a39ec73d0e921cfa8d4c12b06de0522413c861104d208644f882a8f1b1e34410484782560732419c89f10f51f063e0888d10651ff609681cc8f3b1e743fe47958f2a211a8d3c60308594696312887d8f2221f28d1c6250b661a92411c7911045468636c86248fbb22843ee42c787da0b1a8cdd19b1ece17d47b7519f913e1f6a8cec6050c49466e2fb85fd1f811ea644687a88cef079c04e81a0826b04c409a80268ce719dc2df8672a33304cc0978026824f04a4093802687ff0f9c1ff51978dfe059c29f519580be08da8c9c3cb03d20ffa8c8c7ff115e228a8c7c2a7054a0a447c7518da11e0ab47b9518b855a0a5486451898a42147c2898b24a22b2c34659851b1949441e8c4911508e6441a8c4c46d08ce44328c3c5e10db61a928c2c6df028a2c328c1c7510e9205941d5497192e226ac46782dd12ad25c68c1897105b223828c1c2db05de231a8c0c7510e9e45fe02b805b039945f68be851f0a2a33928beccf90a2633a280dc4bd099a406a8bdc40509aa10628bcd17922f600ac0178f4ea2f745e478480351df545e6016803300723bf28bbc1e307e5) (ReplayFast.packedGroup 6 0x5fc06280c90f561ee40a340c78f7e1eec3dc879b018e051a111c04d04454ca63429328a6830b1c0e1834ea67f1e1c2d3533d8ca60a3299dc1d725f14ce637a8722a66f4c7c0c15335a66a2e342b68cb2a66b15942b08b74a667146c6405331826e143a997c7f911594a763b6929ca65b4a64166532b8826104429e532981820b32993c6b706654c963e3883ea647049435b922298a71bdc37a8c52a6370dcc8f7874b0e9a4c6a990c15903094c7e3e188028853056c37b842903094c7643e8870a637089416681c306994ade06092b6a633010c94f53179012057437a81af09f214ca98ac0ed004d4c4e42b8864a6231f0c40852eba5d61072987c59d025a07b40e6530d845e0c1c01352c98efe4b22985c09b23ef02748fb52f382b64bca0b1c16102c6009a984c21904e14c1e096850ea5e70ef4979521983e64862982c6c10ec94c0e22293018cfe120297fc62510fa1f4a97ec74d05994bee0ad83b503094be62b2876d0b454bde3aa83aca5eb056c979c6f707391ff63268288821b16743fe4105821a041401352f18f0e4b82977c00d105210ba976c2c7059a1a0414652eb8fb2207a974c1ed25ba4b9e0e18148a5cb1be42228534a5c71c2c2a152e183de0e2c8f752df8a861504250858ca5bb07b406852db807e0282455c6610ed615b40ae86f5088a1c8c967853488ab1ef43e444298e4605663e288aa82af1db40eb85650b46219444a88310f7a218c41b80990cd24b6423c8185031211dc39287450de61bd437881ad02ae056426f86a9112220843e7878b08aa10a424152d98eda1584334929da53a168a96bc1670a814b56250853aa5a706b4968c67b09014b3e40488a8a59b05bc3858540a59702e48d552c98afe4aea8f1d1e30b454b1e095814ca58b056c0c2435f8ef60d7a961c081014d4b060c292bfa3ea168a95ec7c303091ede3de87b6a57707ac2d3435f86be217295cc15d0dea126429952b78d0a46aa95ac6f50a654ac644a8878a53b1c8c948c89510c94a3e1f384008f9720743e552838f36218a92bc1e923dd48de3cb87caa46717cc31c522983de47ba911c1af10ed485e2f692a8a4131bd444f5201a35a027c05e82c6a3db00ec95451d9900a21ba8eac20724ad1bbe2f686eea3870fb494e51b1807e470a8d1c5e123450b2e10182caa34f080c958517b87da48da0c0c1d7030140569469014a2ef00b4904515b8bde46fa5d7c599252122e616f928e916f164c94148b588da456a459c031246522c61b08bae915f0f7c90b48a7880a48a2452c4052401228601d9222913f164c8f6489b836e46c2446c407234d083e0fc820e90db00ec8ea48618d76476222ac40908a9168e2c885a2885f101c217433587c60cd2111c1fb044508860fd8220843f07ec10f433787c60cda198c3e306610bee0ff82fa90bb0f7c8bb43f387be0fca20dc4050835205601d917a882f101420b441f880a107a24ec40b093910ae203842a885b101c21645318b2614c229ac5930a6912062cb84808f8f20543e34813902a204a402c81510091fe640a87f8835f21b40d747c390da1f0a41ac86d106920f6436883c901321b442e400d901200323ecc8090fb11e9e40487a68fdb20243f6479790c21e5a429c86110a52126430884891172234445483b911a20ea071c8a701c5225645388a490af229c42b4831914e20c2400c8a710011f8e45387e290e722bc439479b915e1e6a42ac8af10a920de45788368fff22bc3ff47ef915e1fba443c8871129214644388508ff7221c3fd482d913620b2427c8a1109d1f3e44f87ce8f17227c3c54841913e21023a3c8b50e8d22b645c874690f322c43a34877916e1d1a43ac8b30e8d21ce45687468b7721d42dd487190e616ea3e7c8710b751f3643c85ba8f9721dc2dd41af8f9a06ba3e3c7cf035d1eae3e581ae8f371f1c0d740e38f56038a006c79b00191e5e3cb800c8f271e4c006478f8f1e00323c5c78b00194ace02384e708450e661f0839887370f841cd439d87c20e72299c5930a6514062ca850088ff165c23f44838b2e120a228c40908a1114e2048452893f102c24f501b89aa406a94fc40d253d4a2e132928aa4ff0fa493f524f87ce493a200c1f70801497e2cc925ea4bb103492e522b8b3a48aa928c3e924a149662099258a4870e0492152118bea48428fcc41123f1481e34e9206a3d710448f551bb880a46ea8edc1eb23b547761f091dca3e710448f951d3880e474a8f4c59b23d1465e2bc919685930fb416442cf87da0b3a245c59f09150a1e1028286851708141454289840a0a2229dc59b0a75108e206842288c31044230445b8822116a22cc41108b10d261f58348869b0fac1a6434f87d60d3a1d7c3e9075d0ea61f483a8874f0fa41d34237840608da119c203046508e61018238851b081414644b7882612da258c413096108c610182308a231674288450f8b3a143a286c59d0a190d1e1f5834686970fac1a5519387d2464a184c20706110a3e102828e886f103c21b445d8822117222fc41108bd12d620984b48a131674284450b8b3a142a1fdc3e707f50ff61f383fc87f30f9c1fc45a78b32169a2a1c59b0a8514fe2cd853e8a7b166c29e45418b36150294dc40f25354a4e1be9292a4cb17ec8fd44af882612ba91fc205247d17662ec926487b307a41ec51b78b3a46da8dec3eb2379)) (q (ReplayFast.packedGroup 6 0x2ace90d840115330f541e4836b271123ae04e81650bb123a6171876b02ae07cc05c91d700fe4e3c160937f04ea2edc1f38ac51582486c20083b107aa0f241b58a99247e2ad48ca8ab309160f8437b92f50d622aec369c8010b2e3cda0abc1f3176e02e48eb807f271e4dfc046935702ae1b4c1c0836b165205cc0eb9297158e2b0c47588e90eda15949608399156a0f2462583c519ea003c0148041008608dc55c86732252180496c914120da178c37886f3041e1f643e652c18cc22ae294bc1f30da60e045db815726ae4a5c960866326bd4b06369838103e62edc0ab935726ba2cda94bcb2903ae05cc369836b070207cc5db81570172475c03f938f26fe02349ab82e3166a2cdc3b9856507322bc41e48c4b078a33d40208673189a094c8364c4b8c1a4e1a5e6d1fb24ea3132594c6d306d60e040f98bb702ae02e48eb807f271e4dfc9ab8bcd16520ffc1ea929696530fdc62581f307ce2ca494bc2e31555338e346888b0e8d2ca603f80b9013a19cc2ec816702ca063c146935b0b7e47ec93a935d189a18745788b290776152c89f4c4d9e9609448464bcd8da60dac1c081f3176e055c05c91d700fe4e3c9bf935707ce2b1c5618a99013a0f5455c867307fe158433085d902ca063c55a83bb227d1b4e0f98bb702ae02e48eb807f271e4dfc9ab91ef07f21d3c1e4828d0b8e17443698bcd189a4a5c59e4c4d958e198c5614bcd8da6475c03f937f03e602e49c791ef07f20f2414685c70ba22edc1ea83b10e9e055c13a9357179a2cf402d91d0979b312c3318bcd1555312e1718b36979b075c97c866310c64df457846d3a3ae01fc9bf81f301724e3c1fc83c9051a2edc2df927523f619343698b43989a2fc2369c6d303ae07cc1fc83c923de1d9c5db815726fe475c046935716862b1c55a8b498aca0e625a1d1d700fe4dfc0f980b9271e47bc1fc83c9051a171c2e883d50e9e4e1459e4b418be2107259ec3e723c2312c11b46d3a3ae01fc9bf81f301724e3c8f783f907920a345db85bf24ea47ec326923f07aa0ec43a4876702ae164413a935716922f346268b4b167a2d1c54c83e10dee2d0c4448c5919c62d043698f378cf621e2671c1f307f20f549bf8b4723de1d9c62c868d0cf62d0262cc3c9247e0f540f980b923ae01fc9c782c126fe122c0539195007e312e095934e96871bdc4008895073a1c8c9a481550a8a15045a14bcd8186447c82e82531e7200bc10791cd00dd2ede1c184298f0a47ba1ccc3bd0851055e292839903ba475c9bf8275011a312c0ab8b49078a2edc1718c5882af312c6718525073207742d081f30172475c03f938f26fe4d5c1e483f906d64cd40ab8b49971e0b8c5a441578eda01fc04683c519ea003c0148041008608dc339906d225218348a08f4103f217c4202825902ae2f3267ac1f307fe02e41f385d902aa4b02625cce30a4a0e640ee813b03e602e48eb807f271e4dfc9ab83e7013a0f5491e867307fe0dac2ec816702ca063c629828d0b7e47ec67a8c4b0a9632b267ac56125b20a8c8454ce38a4a0e643318669196d31665c78c5d0aca4bd40ad9342989b0974127908c976f1db45db8b4917da1594331842897e32fc412f825120b52fc679b82531e2517662ec874f0e9246040e6823718b24d9a1ccd37f26ae31341cc83d5247a0e0c2928d0905c62fc2626d35703e61d9c3bb877323de0e0c684439983e602e48eb807f271e0b0413a8205011a4d5c1f3938b23e20dac08a91ef07f21d2c3a783c9051a17448f0939100860e648de85250a3633d21ccc3b103ba0bcc1a081cd02aa0e642d185250a4215142788ce28733218c43287ff0f7a0e646268b5f0ac606129c8d199004e0bfc1a5538f859a1d341ff83c925d94e3618183aaa7174dfc05c81f327160ffc3a682cd23ae01fc053800f0086469a9c5d37f23ae01fc05c83c925da4e2614685c7270f08dc9c2c00f014d478603f820523c14e0e03f80a6a7033ce409f9002a6ff07cc1bf83f923ae0f541e4931b00fe0a342e780a7002600fc020830906494df63ff92f4a6f70d7408f86b106694de615682a71edd4dde15682a71ec54dd67d382a520b94dce84682a51fb940ae8158d050cd232c298accb105c62f22664ccc9223e1b748ba4cc98db21b7c8904c59840a09fc98a83aa971b31646838b8d077a33229b8c51d0a4633429b7d23f040a150c042816b051a1744013536d8cc61c929b5c1370a214da637a929ca6cf171c146536582c2067a8a7cfbf116a453c239916a81e3149488a40ef81e203bc0e64b898ac2158c2a48b88a6c712842844aaf955e15842b28aa0955f2c3c2b18aaea6c304640cf535f8cca2c3a9aec6690cc62c2a9adcb3505c62b12625ccb718962c3465d86630dee0eec0ee929ca6b3123c3cc4cc99992340c6838cf9171a22ac6595351817207cc9ac935123560dfc3a691eea6b34d5c68383c918b21bdc1ea8b8d02b60ec413a839d0ffe340c45186630ed64cd4391535787ae48629a8c3e726a22a3c0f980b923560b1c3a683ff23de0f549aac36b05964d4e0078019014d4d461708be8a69f0e040a4534d87d205940e6534b82ca0eb29a4c7770cc61bd42a58722a64f0494993534780fe4d16326828aa6874c7c0c2417f824a1adc0d787f70665045605f822f059904260848115004d031e250850c818b056c1f081d3018e) (ReplayFast.packedGroup 6 0x393418480d31a0d356e06c8d069a1f1a4c6ca409183f20364048820f239617bc77940918fa21f5c3c587b30122040253ed351038a0fa40db83eb0ebe0fb492e8423001e00440098029008e010c11882390476171c2e486010c5e0a3c6ad845d091e143c0a5924d14fa353c6bc8d6f1a1e04fc27a84c1162d29f63af81c50a1e4d546c0840714fa01cc6ba829b1a2d29f6203924d1a3e38d46ba84f50982023c53e4d5f90921f5a6adc3e907d60c246ad8d5f081201d46c08e311aea4d56716829b1bbd38c668b829b1a3d36066c8829b1b3135d602783e907d60c246ba8dcd1b9e07f406c878b027e1e7c0354d75809e0fa41f5830903f235d43c6878b085e036c06c84f3249a39426bac79f012e01a26afce310536378a6adcd811a9e35bc6af8d751a1e354c6ad840703fe03640278079041e1e5c3eb535187d60fb49a4c61700be08e298ad31526871b7c36e8ef2a62b39d436c8e789dd300e409e8d069ce33ba41f583ed0db239c47718267248939c677486dd1ce14c061f583ed08b2116c934c5c7244b006411c4e1b8c9647aa709c253239538260a2806a890b12143cc4e078f663722701c19d07b937260a080fe9b2b1b6426b86a89863137c20e4bd1986237246ca8c311b92385c94b8bd09bff147424e4dfd87d20fac079c0f30d3a0c226cac2911bf9355e36e86a89a37323c1ae8c349863355c70b8dfd18624c546ca831d0526381a618cc311a36489470183f11c0e0c4418e93011bfe365470d802d1c124732618cd571c2e37f49128e0307d21d441f5875f07ce384c9a18d95062a0c7470d86e71bfe381c36d8b5d072e30c40878c4906aa49a29a1c0f71c26355c70b8dfd244a380c0e283e90ea206dc3af83ed1c361b9c36d8d1b029204f456e827715e54b061f483ed07ce4b0298ac0f71aae385c6fe92251c0607141f481b707da0f9c68d8149027a4b0657582771599385e1f483ed1e6d355e70b92c1063a36546ab92251c0607140e481b707ce346c0688149027a03245084e179aae4b0418e8d950066386c1888dff244a380c98091cd0bce385c94b82951bf94c0670d831d09ae365297cc13d2491382670d85ed087e3822960ce070552355a912c3171c0e489494b82931bf94a5e1f483ed0ff9489670382ab1c2d473634980d923020be43f587e90f66224407f83630d5146061ab8355230146d695080fea3271a4c06c919305f21fac3f487b31122489407f519386b20d6c8c0c0ff25421aa279bc07f050d341e07f91b5041d33d6301804f085d316601c80ff236a472a626c6032471312e34b8beb81c212725f1c8870fa92f4670b82b31aad2f363a8875f0dc92f261f086f710e52ece3f7880a9757081410182c8968b1bdc3914b438c9a19b259ec0b326012ca6096814a957721ac40485a3035214d255ac1ef07f12ace01782550bde2a660358945a39a472a4a1c77d0dd123ae3c186e891d302d405b8026906b1e0c95d439b82b61bdc1cd47a98eda152c2d140cb83a6218c434879b0f5205d406548018e9a460416646f38d6e049419a46f183e610a61c684288ddf0b34976874d232510061e2827725e904560f983e70172475c08a91ab058e1d341ff91ef07aa0dfc9aa41578aca061208ac11502ae4d5c378902a822b055c0f98bb70172475c03f938f26fe0f9c08a86ef070210041fc8be707920a342df864d23f649d45a146ef822a055c9bf86f10dde2f9a378c1f30172475c03f938f26fe0f9c55946efa6ae475c0f98bb702ae045405c807f271e08649bf8275011a0f9c6818d05165e1da455d836b187e4dec3f887e30dde0f241ff874f17a219cc37883c511d62e2a378c2b704a64502377c07f04ea02341468c5717920eec12982b68da741b41288f408bb307442b68398822b055c0f98bb70172475c03f938f05824dfc13a935707ce17641c091ef08020fe43a783b107aa0f249a8828d0b8e16fc2e8864d23f649d462c8b3d022a2d0c5d986d317d517660f980b923ae01fc9c7937f11d22ad43b58abb06d61764594921a8bb3055c0f9937f176e17641718be88bb307cc05c91d700fe4e3c9bf88e9156a1dac55d836b02ae0864046935707ce2a641ff874f179a250c4a28bab26f61fdc3f887c3106a200444a867318962f4462682370b7a18048fd8be30bb200a404e9315168a15b41e2872308f21c9483691410de21bcc2f187cf0ddd2f8e0aa816502de2d145f181d1078a15640c24c4d8e9e003c02d934d014d312e13a828d1766171c37b83bb046e0e740aa9180979b475c0f98bb700fe4dfc05c938f11d22ad43b58abb06d62a641ff874f0c3a2f241468bd126ae19cc5e64bd1817207cc802934d18952f3630e8f4b189a0c6c09f9022979316fc3268bcc953307cc05c91d700fe4e3c9bf88e9156a1dac54c8aba96530f541e493888da71bdc1f0876b168a2eac5e892f50d621b4a563c80110f12aee0ab81f3176e02e48eb807f271e4dfc04683e708020fe41ea83c926a20a342df91fb24ea2aec5a28bb303a20e642b68bc895770d945f84ab582ae4dfc9ab83e7156a100455d4ab582ae475c03f937f26ae0dac55a828d0792486c55dc2e317d52ad60ab81f3176e02e48eb807f271e4dfc9ab85c70b7e193411b91fb24ea003c05383d52436341c5f5861d189923a60ab81f30172475c03f938f26fe4d5c1f388e91666))) (q (q (ReplayFast.packedGroup 6 0x13d46d6427d8ff209f434b47f9805e00b46c8427d887e06fc9a883eb07da0f9c11d8e31046204fc0078af515ca108c1a98d811ca239d413e8e448d2f4d4421f81bf0d2e214c6de8d910c061794683851d0ff1214e027840707d20fb409f8aed159e23f403587a10fa6214c72c80d90f1e09dc03882871c71214e048820f1bf11a5e3a8875f1d7a36b46ef8e4d005a04fc12c8d5b15721454586852b870e1bb2280c4f3222a146428e8b08828700ac5e89351038a06dc1f5875f07da0f9c2878c631876050c922860d04ce08e40a8800f160a108c0ed83550c6e14046524143828606fe0e281b70296011c9ae842282870fac015875f17a24d440e2850f07da2c140a18145037e1a5c2118c97001e148c29582308d2f1d7c5e89351038a143c0df8b051b021404295c387194914061f5875f17a24d440e2850f18760f9c6318751036e1dd49bd85250fde32844058baf23b60fcc65383c316d906fe3a8875f0dda4c54652402b97a24d440e283e90ea20fac3af83ed07ce29f421f850f26ba00ac11882331b02012c00c801b0b8e172430086ed051e0c244588e211c8a39a473a8d2704fa39b47288697037d09f62728da11cf203643ac92a122ed06fe20384b9085e20a44128795037e36842728beb1cd906fe0fe83e907da00b406c813f001a2bbc13e8ad480572f4453e802b087e4d7425c823b0a5614040df8d131a86214c6a54a878a4a3392429c6030bc21b64312887b10fe210444387591a4637f469d84f501b61a4424e47598bc2343a0dfc40714fa10fc295823b09721d643a881b7037e013c5e688531b7a353c6e286030bc21b64312887b0f1a2234217847b09ea36d46fe84e11b3a169c6dc81ff0d263b1c3e785410c7647ca429c04f047612e4016813f00d61e8c3d087b110a21f4c4298ef3150e0d449778e2c950f3bcc09f931524623b5c8bb8dfd01b23962429c23b005a013c09f806b0f461ec40488a871bfa397c06c80fe909b17943fcd2ff041d140611d8bd126a235bc2808d348de72cac2a48b308a032f449a88dad027e00b475e875f038a143c25c875107d60f9c3728ec30bc21b645928ae916021adc0928853092e37f42808e4d109a1fe48e686f290a736b409f83e71d861b6458083e915e60fb456e85e1005a12e475a84ed0d22214c352889711261e9443e806f05ba18a2429c3e907ce1c3c1db8e031d0514ae53e935d09724d443ac8751036e06fc3af92b309ca1b9429f85a71ce233c475e8ec31d723ad42f086d90d22395436c823b26a2225c44c88530fb24d9c6ef82631cd20514295854916553b1e2f0862510fe221c72ac6a50ac2155467c4cf1836e1d442d381bf0eb214fc3af86e526a207142878ec71dc63b5c27a8e551dae13d47798ee3036e1d442d3875f04764d440e2850f0eb24d0c98a8e2d04c600bc18c93550e723a3c292871b19e13b1e02787510ebe1b9411d9351038a143c3018ec71dbe13d421788290f1a1f6443d9301262a098c6fc9367805e083a980c3ed07ce189c60ecc1d05b63202763c6030bc21b64312887b0f1a2234217847b09ea4c04763844516564d7e28d8cf89ce306dc3a885a7037e1d6429f875f0dca07142878e70a6bb07140db935b822e052a9aac04f00d61e843e98a871de637bc977c5ef23952a1e027806b0f3e1e343018091085e13d476f402b97a200ac53e843f09ca4acc08b87510ebe1b940db85a7037e1d6429f9351038a143c5438e719a6a350c6a58d3f1a761b6427a8e5599de15246744e519cd213d47364a87811a07240db80d101921d443af86e5036e169c9a881c50a1e1d6404793151ce2046418c873915062abc50c4a838a3a1494541408f950e287428d8a8e80572f4453e843f17a24d440e281b7011e36f46d6814b1a2600ac7188d07028a36846c08263054a36426c0c75107d61d7c1f38d809c6336f43a883eb0ebe0f9c11d82611b023682683cdc50123178436c9248811f1d7c5e89351038a143c3a881b707d60f9c0a5808f1a6a02440a08d271b0205046938263054a345a2dcc6d91a9502466a181b7038a052c019808d0ea21d7c048817b1a7e13846a586e51a761b6427a8b248123350c0db81c502961d440df875f012234ec27081a11a961b9468340918972036c07d87af109e352c36c9230811f06dc0e2814b00662f4425c8091027e023c11d85b9009e01ac3d187b10132040a716cdef04c639d2430c597016606ba2dcc08d26a207243a881b70ebe3af46ef82630dda39a406886df01922872047d35107d20fac1f682310466012c00c801b0b8e17241478309027e00cc25c808f1d7a38b472681fd00e6036407f87ad0f661e2c44b85af0b723654761408f827e00cc25c840710c207fc06c80ff0f5a1ebc3c587a1011e019a430c4070c0200cc72c8e1f03fa01cc4308e5109ea036c9774861811a1d440db81bf09c2068472a88611cbe05ec683c6d9155928365068357142102469a883eb07da341c11982390476012c048813f006601ac4a2c7a10fa6083a048c0331d7a04fc048806b0b522512683c1c50ea206dc1f5875f07ce18046838ebd0296024411d82551cea36063728392812304fc0278407006612e4035879f0f1a10bc27a8ed71bfa024472c4d078b9200cc25c82591a0e36043eb820e9b03013c01987a51aeb04fc0354d0784b20fa41f5813f1ab6) (ReplayFast.packedGroup 6 0x212440e849f237614b423291eb1bc530c663183151a2637f4188830d186234d47328da11cda398c01d84df254e341a69acc310622318c18a8d131bfa34d46b58e7d1c2e345a69acd351a9e369470b82931b3134d669a8d4301b6137c01d8d3f1acd350e70b82970556388a69fcd071c0e225a69acd791d12385c1498e3498630c446c68e9b1c2e30c2691c13d24b5318e2268c631a4634d46c383111d2a385c1498e3c9a6b344c69a4d3b8dce1b6c5ae4d35a52e37f418a8311061a34d46cc8e351c4200ec26f80db1a7603fc09e8d1e9a771a4426f87b3112e1aac38786729a6b34d41498e629a6b0a4c6d28e890076137c34880db1b4a00ac0e281b707d60fb415d81491a5604f496091811591344e2268d130bda179c6ed8d239d560c4494b8e7d1a2f0a4c7144d13889a3abc2f48c639bf23bdc18892971d3630c61498e40889b11342f885ef1d5d1d462608dc8889b1d44631844d1b1a318c3a8844d1a9e37f46bc803d1a46345a226c44d1a26132426f8c309a4f007c00980a29a27348c61d444d807a10146fe802b03f60fa41f58db51a4e36846e284c70d2234d418480d30616369469d8d3f0476472c68987d10fae1f5402688410f162074443849f083e456c296844d1b82386c6d84d3f87d60f9c1c981c5036e052a69dc6cd255134d62e7828f05223662693c02b047e00f48e587d7103a37f46da84bd0839345e68b91ca9a4708f40154c638ea237f40158ea31b5200e47578c631a2f1a4426580db0fa21f5c3ea88410f66221c24e80ff0a3a1aa2683c4cb0d2246fa3a8c0e90b9e0c4c3a88d6b1cfa0a3c14c8e288ea300ac01e875111321f64631c23d23951d4618780e90d1e37f43a88d791b1a358c2638d568ea30c4c18780e90b9e37f46838c63051e1d4468b86dd1c41345e14c86dd1cc51d4601e802b0ea239e2147c3e907da0a3a631cdfd1a0e00f40158c630ea308fc3a84d0789a612f476f4c63861e03a43478e790d520c3c6fe8e79098e39b25f5c6db0d51083e975820e97a3135420e4ab985aa0b946044a778c06188a0dfc0db01fd01960df91ca80572f441f583ed00562ae4922826517d601946318d07007a29da683c3eb07da49141328df90be20fac1f692450476341c8e54d0f832e029a683c7d70f4a0fac1f6860d0472012c922823b1a0e01ac6a54d07828a352a631c3eb07da49141328ddb05222f8c7144c319bfa3b7a3fcc0d901b6373c6fe8de680cb2fac1f583ed0c1a08e400c804b001e491411d826526a21fe403285ed1862377c68b8d91006204f426f888d240a1072618cc31028a05046894c318bda00f48e587d7103a1e940358c311a2501966ed8d311b5217bc017813d23961f5c3d28065018603240518d6a8ff32fac1f583ed0c1a08e4922823b04ca1fe46ed85ef1a6200bc8e587d70f4a0064025800f18c605148e4806498c717bc698802f23961f5c3d2804b1ad603240a280648ff30fac1f6860d0472006c00c804b001e491411d826704ca17b43fc8c63097213642638deb1a7e3b4c01e8dfd23962acc3eb813b0f4a046c03483210192065c6be4c638bda318c018841d19e2207c06187d90146472c0648d5298c717b461d8d168ff30fac1f6860d0472006c00c804b001e491411d826704ca1fe46318199014d33c60188cf098c717b46318d171aa600c40648cf1883a48140344c638bda30ee01e87508ff317b425c84c718c630ec0cd8d07007a472c3eb87a50ff233c469d47f9864237f43fc8d789a0f379c678cdfd064130ee0e281b71875318e25c81c5036e066461dc15102352fae1f583ed248a099c1328dd3052238845f1c3e907d60fb41449269050d2f363f987aa961b171c3364af390fa48e2576c60323412ae65e8802b157103a61f483eb01d20c22572c2ef05ba300255cd351088129f632591f294ef00c468b4945910e1aa247ec4df25492236027806a90a700e409e825515311fe606480688ebf12e420e4751a5d6472a23dc04f027a01aa147c07f051d06fe3eb881d0835050e344862280572f449a883e907d60fb401585bd0bba16fc2e085fd0bea17e411982390476012c00c801b051e0c243a88421028637e477b829d1c81050e1f483eb06120fb414781431b9e387c14e8e5c82870fa41f58309038a1d7c0ff86930a1e49343fc81bf028612fc75a41bf8db20fa41f6828f0c0606fc3128dcd08f621ea3fcc6931d7a37bc76b802f09ea12fc07091cb1abe127223dc603080e1e343e7888d0c8a18fc23d845d1d991d466a58d471a6a350c68b8d1f1a4618fc20386030db207e43498697a63a18922dcc63f0f9d06fe301862511061f649b341439d7a377c7268ec3005e1a4c36c86a917c6083a078c501194203c4582402b887e00ac5e881bf02864d443af81c50a1e1d4437286968287050c21f85b91a851a5e1f683e7222a31ac608849305b229da13ec5251941050e0158bd1028610fc0df8751036e1d7c13e92b30ff109f621f81bf0ea206dc3af827d24ba1a5c27087f98dca169c2804697a6a21d441f5875f07ce1a5c09f8af515ca1fe455c82631ca2214c37691851d79214e27a8ed7179a46123fcc23b06a63604728427d887e06fc9a887f904fa37f434b813f11fa13d44298ed704b2379a47ec13f0ea21d7c75e86e51d861b6458648539bfa013c27a806b1dae25146f346979b6a)) (q (ReplayFast.packedGroup 6 0x3b946de8dff1b6a3b6470f8ea9098e328c7658e071be217bc01a8dad083d387e2fc92b2883f119c20f4dad8bde36d476c86910b32166c40d88870d560abc3878dad1d21381e6da8ed90d22328c7658aa70b32166c022929f1d52119c01b85ed098e107c40d88870d561c3c08785869c0716642cd8cd70e9e1d74372851919b137fe6de8df9822e2a9a6adc59d0b3612e426f84cb1d523b6494f8013096122864508033006e36fc6fc8ea891433bd455388a11bf2356c76c8dfd822e36d26adc545092e13a46518ecb1dea3aa426c8d5a9bf3328c765846b160a37bc76c852f1bf1356e3ab8d5a9bf31d3c2cc875d0b361b94654859b0a3232b26f7c4e51b6922866df88a11d5237bc1528df0914313740bd8ca31d9611ac45091bb1cb6207c6e087b51db2036c07d4def954e071c0dc921f070a05326f5c59d0b36167c22d8459003e173c25b4d079a0e207a6f3c31d0e75378e27385849bbf166c2cf80890caa11826decb1f154d2c563878588962736d476c4b098b32166c58484451b792c262cc859f16252a9e5848b05162a3bc46ef8aa7164e3aa42708ed909ea10e475f4ddf962a2c243ab874f0b32166c2c285831ba70f6c39b4dcf9b0637260ce87369b8b166c2cf845b08b200446cec5bf08452c9e58884651d952c566cc8ecb160a1d3c2cc875d0b3e2a9c3728b27088a2c4e589851916292c9e2cc859b164e2c143a7875d0dca3672553cb050e9e16643ae86e50a012a8e2cd859f15422a9c2228aa29b8316742cd8db09b7b2c9c6cec5191655330695086aa96671d5c3a78734965b06e40e0859b165615342a38aad163a0f6c08c81a296133b943a78b2d0eae1ce41ed8b090b362ccc5538563160d2cce2a6854915412c262cc859b15522c9c2ab8b08965b3b942cc8b2d197e2ccc2aa8b08997f152c2a48b0e965b3b942cc859b164e2cb42b08b06994f1d5c3a783db0e71328e2cd859f23f21e646cc8d831c760a847784ca18b3a166c2cc8ce50b3e32fc65091f91b39325e2ce859b193e152c6534c958eae1d3c959819b0bf21cda618c1c7037205425bcd22101f52c7e0e381b902952c462cd859f23f236646c184731de12c162cc859f092a2c140618b111a8a166c2ce81c70372167c0a58b1f1d521104018929b1c2a013403387a7103e2de46da8ccf097a3b625bcc4b9083a17b477a4b1f8b3a166c2cc8ce5193e1d3c3ae86e522fa333c08884e716fe158c7724b11960a071c2cc859d0372166c2cf8b1f197e32842228ecb23f211646cc8d830b7e3bc423a847316223b9258fcb05038e06e40a58b05163e1ddc2ce859b0b3e30c48fc8ecb16f2111464a85470a9a325c0888b6c992b167c2cd91f91d962de4222808d01ee1674772819919462db25bcc08d01ee16742cf8c950a923b940cc8b79194705740c04c31839606e40684b1f838e16642ce81b90b36167c6768cc11946339c22285491d963b948fc84591b32360c2df8ef108e62c4675492b302952c165828d8318623512582c59f0b3a2c442cd8b1f23f22c146cec4451d95359603f864d0ce635561e6828c986302340e5859d037203440648a16820304046c185e31b1e134c36c8d61255200f46ce8d55186235a26b0c59d0b361a3c3488d7b189b03ac25b4c318bc630c418a8d651ac209743498c4d0d5221fe443887e8203360c2f18d510076135420e881f103620643da888710fa363c36c8c4d04ba35943ac8d610db236f418586ad02020f146b44dbd8b3a166c06980db01b235ec6b0869d096d36d62ce859b1b6936e626f8d8e9b6b03ac2584c3186360c346a88d8f1ac200ec26f869301b2107440b881f10361fa43da8c309b63104c9034dad8336161a3f6c6230fda01a26d2c81910fa207c3d38603009e188c17480689b4335c494d8d589b3b00f401d8d55063a35426ccc59b0b3e364632584589b1b16642cd87330b0531362f1859d0b3e31346b8929b233a35626c3c70b02de0eb26c0c6950dee0bea6bec1ef071e47ba541c3d124a1050e12f8142811f2a0c0474d798bc236526b7c3950519015602a82209acf0ce411c4d63893a001c2174d5b892e15146ad4d5f8dfe14ea6adc53b0a5e11ac64c4d578a5e32626a9c3d10519353e32686709a971ccc33a4d478c9611726a1c6a50cc2187a69fc28b0b8e08d269ac1670a8510b6301804f0859344e19c82368447181411147dd8c0618923c7c7dd0f1d341e3da80fe98c7021c04483ac98b71b249b54c55803e029a618c88705f621b4424c3bd0d5508764248e28843707ec10d821d246d2d7e70b8e2890930aec01547ed85ba088229bcc5518b615345af444d85f61fb43e643e98a6e116a03bd2a70d5501460fd807700a20032074c44d186203a46fc428f903a46ea074c44d1bfa30c46898d531bb60a3c0748d9107d20fac18480d31bce131c34887f98ff21aa401d884910361072424c03b0f621e546ff80fe8ff300ec26392a6851f37f46f384c70d22173c2e0828f1b9a21246fa87f918c61aac4488841093e14b48f58de30a5e37ac33a87330526375a631c5cf0b821c3c33a47f98ff236441898dd70b9e0a3c1498dcc9093173c1478dcd10921fe463148498b9e0a3c6e6884918c73644189829f1bad21262e78dfd1bce131c3488849112e1aac3878c6290931a444244c6387d20f9c38c87171bae380c6f548498992) (q (ReplayFast.packedGroup 6 0x1624053873300fe369c1fe83ad16b914de20b8041072e0824001874f0b3206e40e0875d0b36138c0cc85371b32387c18e8315063616142c480a71ac61b9c54183fd09721c3c00c807f19462d746de8e8b1c4e3a1c34886ad081607f432288910f9e1804301920d1d0914de1cb841703321d5c3a785990b36360c2c44417872e2114001874f0eba35442ad8d8b0bbe105c6b88d8f1ac214dc37286d90d1216c229bcd8f0006105c6b884e31af61d3c2ce875d0dca1b6427a84bf19a9105e2ad8d8b0006363c2cf859d2536356420b85df09c635ec2058d61097e14dc44885b90db21a922dcc5990b361c3c38c8587033635a220bc6050bbe138c6bd840b0972139c6b68d8f0db2358429b881710f622446a184168a6f18140fd85df0f9e14dc31e8d5d1bbe35da2d8c60309c635ec205859d097213d430f89e910f61e3442085b10f9d156e0808e1f1ad914de0fe85df0b710e5e3ab874f072e14dc6f38537072e156c2dd8ef91dd61c746d645bb8b761c5c38d8dc88b773b9c38c831d1d19156e29b83970e9e000c3ae831b0dce06e43a791ef0ab61a2477c8e770db60b9c649455b8b7616642cd8cff0ab634122ddcee71dd639cc34486db1a11156e2a48cb88a6f0e5c42280030eae1d3c2ce859b0b3e35446598dc31b76177c6e387350e2e47e46d984090c7a11a44e289c7195e14bc6db92071b3e1a4c2dd88850cd50e5e42288ad0b36354470d8db3008236ec001874f0eba371c1cb8311062e367c6d186e703fe1a4c29b83db0ce514de36d85e1081232cc2cc80a70ab64cd403f91871b3635144484397908a22b46e38d51008236ec3ab81b90382068c6d380a700fe366c1d68537072e367a456c31d0eae1d3c39c86728a6f371c00187570e9e06e40e0875d06220c340d18da7075a368c1fe8d3a872f1d5c3a78599037207042cd83b10e360e5c0d187390a6d196e32d861e8f8b1f144564845811a072c2cc81b90b3e21126e5c5fd24b9372618e8e989b7f038417d4dbd9bf636b618e8e9c9b2f1814026824d0441360e18e87369b0316742cf804f009a3b0494d8e189ac7178c2f08eb09ab7193414644e389c636d26a2c6450f9d33ee302860319f3372c94d8de099b7138445384f51b6d330e001874f0b3216743ae8dc70dca1b6488a46979966371c34886d90d2d19ae344866a9983000c0e3874f0b3216740dc875d0b36052c6e386e50db233e4674851b165532ce2ce859f0c0a180c6cb929b1b5d32962cc859d194a445465981110a9a2dd2652c59b1959328e36c86df1cf532863a7875d0dc932562ce859f0c0a180c706929b1d65313699284808b6316d42d88d62964f00441464b158b3a167c30286031627382c94d8e9e96234a6c2204b05884a1102553c59d0b3e387494d8ec4950f16742cd8c4c914f16742cd859f19d2330c2228ca4808f011c94f48598b3a167c30286031c224a6c75d484581a21252416c5990b36154c2af8ca89057166c2cf91f8900b107c2cc859d19aa146c66f441f8b32167413ec52526e1000e2cc859d0b363bd413e841f1d522c442f68b271d963bc423184671dca360c0018b130b0a160c0b981990e1e36fc01d88051db2104c90384af1cb61a3c6ad48058d2233048dc400380063514402841f1d52351401884b904fa2c4476584671b06118c7728ef50bda000c2cc859b09c6066476c85890d221c3c20e881b110e1a9428e85251941107e13e859b0b3e21146c191f91d96107c77884691dca20b4586441f8b3e09f42cd88451b0647e476593191a8a107c4158ee4908b000c4228ecb08da11ac7788ee51c3e36fc09f8d44908b37146cc8ef108ea3b94416c82b1a891e4e3ca8792883f000c20f813f0a5e36fc6f78ed89057000c27388048b9312c4257801b0b924832402c13f1b7d13160b98b1484fb131400185990b3a09f2262c00302761d3c2cc859d0eba1b9488a427d8a3a09f2028c6930f6a17b4202886d01b21aac35481d102ba360417d82f90ab214cc1de811f10b2217c3f988050f8e4dec02892f4883f000c3a785990b3a1d742cd86e500124d7c67440098b3216742cd851d150d000e6518ecb083e18f42628ea908ca2c147728aa71db214bc26180031dea1a4424f8009000a114c41588a68007119431e88450f2a20b440d84530006229a553cb051dca107c6518ecb098a3aa4232859d0b36104c9038e5b154e36fc01d84db01b2341c4534aa79bfa2a9a582caa7038e06e40a58df916092c4e26f84c7162636fa582c41f0cb21d5c3a785990b36160c2c28dcf055a107a262c5990b362c1426285830b0a32546de4b0d8eae1d3c2cc859b0b0637242c244c5960a2c3476c8ef5083e19646518ecb0eae1d3c2cd8ee50e6a1314297871719b52c165868ed91dea107c32c8ca31d962c143ab874f0b321d742cd86e51b7a139c77287350a5e1c5c680851919f52c3655381c7037237bc0a5441f954e071c0dc814b1bf2107a450c5bd1619107e20f8d831de216742cd88a11db2104c9038db5096212bc72d8dbf0026034c34785c11dea356c77284dd08463aa42f6925a9ab716642cd93191ab6160c2c28ea90e1e05cc2f686ab254221b2450c41f1b063bc42cc859b1dea1a444508ee52632160c2c28ea90e1e05cc0cc85ed098e36fc01d8cc10205228677a8ca31d962c1429784c51c05107e7788ef51142) (ReplayFast.packedGroup 6 0x8ca64ac60504412e1e187830b03452dfe92a823702524aaa484c59f0176073233bc1bb0ced241e48389090bb5077e0ea81df03b6281a598d1891662462428b8cee88bf1954044857908bd19de0f381a10cee026c093453983ee4cfa043c0870a72117a5b6c07f05192cb63a687550e692cae3be86e4963f1e146be4b15875606ec1a34b1383d20ff2586c1e525d2027404d812702912c260ae8a9895e7075c0c14aa383c21ea254cc1d7030927a60ea92fa93bb3b446ef8e42938b178436d919325f122b634982f8914f16742cd85630a9a327a442c5990b3a166c5b68b7f0a922e0243fc4f50976333a415c8410939172627a8c4a8a032f5428c8bd6899f113c212861908821724706844f0e9e1d7430c88451ab220ac70886e5099e140442cd319161920ae2e48e0d089e1d3c3ae8619105637bc70786e5099e13d4453482b9a3a071c0dc86190286052c09f874f0b3216743ae859b0c321b9426786f3222919ae09f8aa28a03138428088a68b9320ac4228d588a0313d470744cf8db23872265c4d509ae3ac223dc02d08f5113e22785e1154d113e265840d154e19ac22784b90c32133c3e983970a021a9c016813f10fd132e3a8844f09721a9c30c84cf0fa60e5c280813f24b5113e26787d31b96113c30c8440889f2a9c2e488290c32133c3e983970996172441486a704be113a2e4c59d0b361722227c40b0db2103c335859f0b3a4a6c3a7875d0c321b9410786250b3e32f42cd8cd913ba1a9c107887b11021f3c40e844f116638346e287508fa716742cf8cf8899f1a9c01785e5099e2a9c35382590bca083c3e9887d23411d462ce859f1625140606d80d90ea220a434e8500900b09642f28ee9000e214a3a8c59d0b36034c06d84b710511c660cb92da8cd716742cd86910d2620a490385008b67036c3a845b18fd207fc3e782fb0c7635ba280c59d0b3e2212267c2592395095e01d841d102e1fa406c82f926f6496a107c6030c0a186412b8aa7041e2c5438c88ad072e16c2107c4cf0c06181455386d90eba18643a786e504ae083c2d98397028616c43358385022e14045ed466b963a139c33545b3899e180c3028aa70db21d7430c874f0dca095c07b85b3163e19ac2708b1c8cd7166c5958599166221645968cbe8b67180c3028aa70db2095c2d485b30d52225c3d9882901b645dc35344cf899e181430189c510521d7430c874f0dca095c4028aa70db2083c3ab859b108a0e5c0a1866b0b620c6408c88ad162a139c41588590e7232542978ca5170e15b468048ad8db216a42d988ac938b180c3028aa70db2095c2d485b30c32133c1cb81430b6237bc4568b14899f180c30284ce8e331b642d485b323d9140612c86a6899f04fc35342578c06181455386030c0a186425f84cf09ae20a442c84e30285083e3018605138a20a410784bf154d083e3028603138a20a434b86190a020e5c2d882570286211433585a90b6616642cd820f162a20ac64a8aa70e32224444c88410fb2472c002849f0a5e21640cc8de2841f00f410749c58c3214041cb85b10286181430186970dbe16a42d98def1b6a2a9c58a84b9115b00f495445018c0a180c34b86df0eba18643a786ed038e16740dc859b0b3e03dc0a0814d1222140406d80d91052481c442ce4f25363802280c1c7037203dc0a686030c0a1a5c0a0875d0c321d3c37686df0b322cc42ce8b250a26166c2d485b30b3e14045848c9523f219ac553803310ff46d46ca48298b3a167c707929b1d6d1c763c8806a8e3316a42d98bea8d4f16742cf8d372536347234bc59d0b3e39ac94d8e048cd716742cf8da08c8b4724034463f8442187e8cf879e8b77090c12c8d1c8b6316742cf8cfa8ab701fc14544c38f4e20a220dc4c308c6355a20bc04d153107e627a8ce8820304046b641439b8e21146a881431b86000c1cb8d930bca156c6d5803d03f2170420d84170839106e25c84c7095e36da0fccd93007a371c335859b1c3636cc2f2859d03f2106c20e84630972131c6dd8db71b1a104c903832683f3166c70d8db3081217940fc8cb3102e1f3c3228d4f1b35156e4228d510286370c6e3866b0b36386c6d983971b26000c65981c70e9e16642ce81b90eba4c6425c86e51a2a052c21c86d904b244546d78ec719b636ea20bc81f0fb2384a0a1c8451aa2166c2cf8417072e364c0fc855b1b8e19ac0018cb30bca1024438887d0285156e31e863f1b66377c6cd41439966050c68a4417a3f236ca1cbc537082e01041cb80030eae07042cd859f1b8e17842ad91f91b6610242dd8dc324ca0c5c1bf830d070a0e1c6d38d9f075634540ff85b11b564a7c30f8cc10896330a2d8c23b1b8e00c436c866b0bc216642cd92a916ba12e42d885828b77196429b859f082e166c6e391f91b66156c001874f0eba1b9436c83170b7519ae2ce859b0d221a4c310cdb71b62367a2adc0030a6e105c1cb874f0eba1b9c6e38da30db6178402085990b3a166c2cf91f91b6610242ad8dc30c7a16ec0ce8585014e01fc6cd81fd0c3e36ac2328c312229187e270921f1b6e08ec34b45bb9b86371c3ab874f0b36167c6d387370e32333468084451975156e6e38da30db60104932823b0ab606741918dc11b6e1a442d886728b731aa443f86208b631784659870f0b021a9c98c889315e636aa2adc7570e9e16640dc81c10b36))))) (q (q (q (ReplayFast.packedGroup 6 0x40a41228ba8962b0a5c15582ad0e9a0fec2df87550eb617dc39b86e722063ecc8638b6d00fe0a2c16090a3048a1b3c6d382131be60d5c5d682fd1629369e1098bc28d9f33043674da18b7e16f43b18dc501a2242405c8686851f0aac1474d9b9b3641dc23490729b371194237908699c70c3c0cf428f851e1d543a6873720d636d431a8ce288c300c42304ce38e9a338c1ff92a303e60292671c74d0d9e338c5f782df1921338e3a686cf0cd231a416f8d7c8e2b0b941708bc28d9f0b9c174866305c6290c9098bc688c301a490288a4851f17dc2fe85bf06360ab415582971f66450c8939009218e2db4186839521d2118434980d9226a0bec232828e86c305941d54257842a16fc12b83610d9e1c541498db5208601fc14582c119811c5610a825706c21b3c82e83f1211e1d341fd87550e6e170c2df82931b6a410c03f8b6d1b060a2c8188685058609146cd8bc28e27096c78d46cf8bee084c88f83f10eb61d3437391751dda3bbc1fd87550e6e19e414990d71b0642bc1228bc7178a2f0c38a87130d9e338a1b0c21506c2084c31a908c9ac702e416343618eaa1d3439b821504ae170c2df82931ac636d4847904300fe2db46c1828b20621a141618d9b1b4236f416f83609b434a8c78d82471b4d0d861b08bc29b370a4c8218db500fe1d8c3aa87610e9a0b9c17482e31b424a8c0b28bb90f3228cc5e38bbb0756422404e81e70e3611140e6908b177e04d42a185770965358e14982a90b7e17dc6b18fdd21ae0b8c6cd8b6c8dab21a4445868c86c3091c78d428f851e1faa12bd1410bee41b210ac21504ae0a5c15586890c3216fc3aa874d0eb61cdc37383611b6a41bc829903700fe1b6c12e828b17da0b041364361842618643ad874d0dce0a5c155868907f60d8412e8bc317da0d5c1b186db175a2b0c865812b1b060d321b0c29705561a2485b8d83213209246be42158e9a095c1fd86190eb61b9c10a906d20ba423c149825d07e21b6c8218bc5191e09b41608df6842b084c6fe82930eaa1d3439b83fb042a36f412e8ddf1b0642fa10ac5fd0c321d6c3a686e70eaa1cdc1fd85c30ec61d8417382e905ae0b8c36a8da114662e545e281652696079c05c82c1075609fc0e6821505fa049c1b0909b221a1a2c79c4dfd8c321d6c3a686e707f6451488286db04ba084c6f94df9991e0b4c6144df785ce0b5c6054df397da0b9c5e24ddf8492097484d4c6384ba097c79c42578c3216fc12b8c6305560a5c6f98db51bbe40da6f9c21304ad37c67d784651f55379e6f1907308da3d9a6f1c47308ca3daa6efc07f05160b041374c6384ae18642df821320da36d42ff829320862db4631826e9b9f119c7da4dc980fe028a631c7550086318c19d4dc5836206f40684dc3a2c245b42338fe086770eb49a5816d014d095e12b833b0d122ea412482ab052e40a46c1903697531d543a687371af90cee12b8dc50eaa1d3439b833a8d1700c430fc04d1b2e187c034433b84ae41b414990430b7e36d403f828b05862db46fb8df306a218642e187550ec21d3433c85ff211e010c05380a3254605940f38dbd07564d34173868b05e60cec09a8bc717522ef438986b7265e4c9a6dbc1e7033d095e12b82ab04ae1a243aa874d0e6e0a5c6be824904be3c746c18f249afb2f2c3348bee890f121c8f942578eaa1d3439b85bf04ae0aa41498d6305c6092412f830d1b8635f47be8b6d212535f61498d831e59358e3a68d631afa366e1868dc29afb1d543a68da102ca366a6b1c6d517de0eec5da46d585ce36849518bc707762ec212bc31b0bfa17748949145201600ec26f841d102e20648cf887d1b6e095c85286051b5a0b5c31142578bfa44a418d900b007617748a284df083a206c44388170fd23a5c7498679043235f46b190eb0d26036412b42f98076137c349921684af485c17d82f90d561b5435882570dee4cba6e2c25f1e35370e3aa874d075606c40b283ff1b7a0b7c64883c516cd36f65f783c1178535f62df830d1af936de12f8f409b6b36d415582a91ee136d67b282ad20d936b66cb8f409b0716fc2de8d829b4f2fbc1e28b469b430b9c1748d9f07fe07cc52183c51441367e5e383c5167d366e18683aa9b2b079c0684d8d9a260cac87588ad81b222b2631c2c10ab51fb60268817103e20648cf87a710fa1fb2230c75518c60ea41d5828b02de1a142304d83858208d400c828a9afb1d541d483ab058202141454d6f85820a226b1c5c10b7a0ce4689801b061135862f18d2282ff16540bf4d5d840e4c322ebc6c10bad2fae2f08bea9ab3152c9b44d57a6f24dca6a8c76b26d9055e0eb815691830b544604d4589a6333a598d27916612c262a68b089a7700e48e54d1d8bc64aba430c3e510c134060f7934e900302fc4004cff81664c0a0afc15f25c933ee2a992b8997b04cc65e482d8ad220b2111c24d04450e6e1de839a99f307c437d4cef8efe2eba459c405116521763bd885c8a6f03dc29b4ce98f02490a66dc59b232d133e2678e1499b30dfc1ee493985a60b4449c48c185a223025f8cbf1049e097478c4ccf8bda10722ebc5d70baa04d401384350a1d333636493308c171824305876499871ac41994cc184d617dc1384cbf80fe01ec8d5453f82ce14fa230c64f08c1016602c81cc997b08ac1a64cb384b62fc2652c1e7016e073264fc371070e) (ReplayFast.packedGroup 6 0x2ae655c82e705d20b5c52345f5810e08541d885c30b7e16f42108dbd0d0a124c5bf85f50bee18c46f9843d1c422f3c8f98e0d1c8a3afa706d0551d52416416f846518d12dfe6de8421010e08542de87550ec21d343ad8e99019e386c7068b7f025605248e1803f1c59383605c85c30b7a1d8c3b08e13021a073470681291d23010c2444e1b8842124c3a6875b1c363a4475f86e71be5386e17382e31c362adc5dc8665028a3c6a72cc74d0eb6396470d86e7116139667488e5911613a6618880410bfa10846de80b90b8616fc2de87630ec2033c71681cd1d32358c02d8ebd237a122275fcebf05be0d9457f4ebf95860d8c5e14c63a23e318c7544ebd80b608da12bd11f1e72443412b868b21353a665b6807f1d0b0f3c0534df39be60b7c1718c8e9cf339e474c4b9b9d0a0b5c1718b9a9d7331a41698c0e9d6f0674757d2bb09293a5654982e5191d398e731907a9d0b39dc6704e71a0f63dc423390889cc70ab47b34ba995862fbc6be8be717ca1c560ee8d588d0f39c417482d705c628b2210c71511720b9c1748a32810f08545d48087084218d43434e5b85ce0b5c72d46878b7e16f42478687022a18c421e85bf0b7a123c3438bcf0172124c1a883b10ec63aa416f8c8f1912398c70985250a322bfc9878c7e9cc71d6c802850f1bbf146463f4bcf8bea030c2df85dd05ce0b8c73182970cc619945e78bb9079a475c5b68ddf1d09398e2ee92111e36423c84084d31c3936f673182e705ae0b8c5ca4421810e2ea46de8e9509261d343ad85ff08421b941c28ea39cee2cd467085211a05377e81c8ddf20753a5613785bf0b7a0b9c247868705823a541bf908d09261d343ad85ff08421b9484786d9070a3a6e5808c8b0a4231e26dec0870b7e16f47278dbd010e2ea41a8821509260454748c3b10b7e3aa416f8e9118d2360c74d82ad0cd23a8c6488b6d00fe0f4c05380430bfd3aa63aa874d17862f9c5e5885d0ef6078c408886b0b4615142b0873517dd366e6cd908920f6118c8454e9b84ae4232748ce8504be3a448464e639cc62f0c1698ba29c77017c11a4e319e1e092478c4dbd810e2ea410a85bf0b7a124c2478687022a36f26f1d20500dd36f617182d705ce030c2ee8bc1177219948468f1b1b7a40c43028d97009a1f848cf87a510f601b429286249b7b0b9c1718bb90cca3c6c3bb85bd0eaa1d843a6875b1b06054c74d808d019e470c0aa818d1c5a2cfc01f85630302052c51dc13f156d054e02d8e30810f36f431a8215175236f46f185f5147616fc38a8e71147e0fd471d8a8d0a7229d458a91af048e021c73a8153206211cc7af4e758eaa1d843a6875b200a470a043c0870322379c51480991ee138ee10a8ba91b7a378c51d87151ce218c454983f50eb639d4292851f14362a0471d85191d6d38ee70985c30b7a1d8c71d8435021a2ca405e81089ceb1d6c8028eaf0a1e14645424de38c6a0b8430c8a3b0e2a39c43428e750a722f2c58a809723363dc46f182970f323d826decba9042a36f47548a3b0eb60e1c54985ff084210e454085230a2a286c75bd30715093aa651d8715147e3adc29c8b151d513ade51d8e749d5f1c548ca83751c23149450d4dbd842a2ea46de837f175208546de82e514761d6c1c38c8f0bfe108421c8c770a46145457f930718fd36f61708a3b0eb61c547388685092a14e45e58b15012e355c7b88d7d1656463436c8bec94770b9c17482e3147618d47088a32947716fc2de874d147609bc75792e1071a36f424686871c6a0b0474d4dbd85ae0ba46de8a4f1d6b282c2928a4a9d5f0b5c17482e70e9a291c1608e9b1b7a2c5495d80a494770b8c16b82e905ce28cc5168685146e3abc29c8a35162a199474d8f710f3202648448a21088a15cc51d4eaf85d20b8c16b8dbd14593aa66ab825f235d3a8e7bd91ae9d37355c3448e99a0860a547b84e958d123a4614b90409d17028c705c0bd1c152f665ec82e115013a261ea80a48fb718146cb87db0c453a1678d8e83852e3c4273cc2ad052e3d825d9c77503b62eca708c2e305d20c641eb8381148628243318e109bff1d543a68dfe9cef39dc597851f163539de292852319b939d66de8e709c2706f470982c69ce339c451f82d1149939c616a82e1174539b650d82d515b539a664482d318492ae655c8a6f05a62932731c2df05a2302238ac715117228fa72fc4451f9d38ee34287630ec210dc8ff80191c753976303863f8c7e01a272dc66517f939663a6875b0dcd3956358811f2445394608a8e4f891e1a1a726d34d013a3832722c14f23a200fc0948e0d025608da71ac0a5033a14e25bfc7630eaa1d843a68b7f1c6a08da720c465114938ee02e92ed23820b1a71ac00f1c59209e3f0882723a538c619e82369c5b01f40c680a69c43417436e908e9c3b013c6784bb3a6f62ecc1f94e1ba0ba1a2482d4e198e9a38563ad86e89c2338447f44e13874202149764e11827e3c6a706c1c3024e382e03f82c69c0f07a40524da19b4238160e180d09c07491c0344dff8af61cd26fec1f323dd377e02784609b7b1a1424a4195832a02926d3c57d09292ea618b8214962b067405246cf8aaa11148b5428f8e9a1d6c372425784be48ba10ac5bf0eaa1d3410a8257051e0aac14b8b151b6a414c81b807f0e6e0a2c16086cf19820aac14b90370b7e36d403f828b0582)) (q (ReplayFast.packedGroup 6 0x110c222852314d633042b892d4818f021c2f9874d0eb61b9404385fb0be609cc1c280870be61d7c34285fb04de09cc1a88225058a089c17382c1043208ec32c85dd0cf2124c3398ae3018e2c044d789ad18e2322c635811f03ba048c5b481ab83ce0cc46d041238eee02642b185a310ce219443487f31062222c19a847908ee1a3435986b52472111c98e40c789260b9c2fc85fb0be619642ee8679018e23dc47c8af715fa2bd40d58da1011a0cc454f81d702450cc62fc85f30b8616f43b18ea90911048e2cb86b10ee20f8c09141ab8b2e23e447b86b10ee20f8c0e781e7153e0264091c5630b46219c431886510d21fcc43987bd1062222c19a833108ee1a340d581230d2a111c30d8a9907721132063c77109260b9c2e185bf0b7a1d5433c875b26f61fdc3fa883d11161a3476c8da1090e14946368c6708821224212847f088a320c2918c75018e15d40dd85409db3079c067852516ca319c04c86d91f220a447b94ae395c630dc2928c329d5317142e1930a9c9f17e42f985c50b8616f43b18ea909111d7e7278ab88c0f06a42ffc37f1bf906a60d482d705ce2b320d4caff05a62b6a043c5c5010e0a9c10481a90c6a09bc10c82910c0e1d7c01782c121ae17fc16090d9047610e486786d90c062132303c5c50c0e393e2df85bd1c9d3b5e28d8cd29da71bbc0534ecd9c0629da761c0e502713ade1d281cc8acf159c3924ea9821a2ca403e81089ca3441c7d38fa108ca3e8a6c2c7a500d1181e0d480870c0e082431a918f0b7e16f4137827305822ae4145837324492f1e09b834c97870dfc947461f86fe09ca303c61f0c0d1d7e79682c11e41187e3a68ac70149181e55c8685010e0a4415382a3035218d4104874d04de0b048648eb701490cbe09f8ff680ab181c02a41a9865e1d7c0d4832f010e0a8c153918f054a3b4c6de8d831c263df411e861f09263aa47618fe10dba2fb230fc2a5054e463c6de86850f323f3c11e82b905861d5433c82e717762ee42228bbf0a8215142498bc10eee187c346888f01a221ac0e785a28c3f08f40618209235e00bc30f4ba983aa2c261e188ae90a703bc25a47c58e9a07cc1ff809b031a1f120d4c1a9065e1d7e2df85bd1ca106a6197849303511c560ae9321267118fe09f900a8353021c14882a7035208f4128863e8cef149457f463f9e5a360c79041a9810e0cbc6de863f0cee06a434282a7054602342df85dd0eaa2f0c5f38b4703c61dec8f98bcb0ac6168c43287bd10622c244f48187030a11e45f28bb5007234ec0aa85410fae0f4440e875f0b1906a6153808d041219e417382e317822cfc3bb81d71772158c0d446779b7a0ae414882a7054617748648d8300fe429411e8677014e00fc7a0900b1d5201344294677818619e41738bc1167e1ddc0eb8f410cee15142d180a710d2010c44591290d161a3233bc7550e9a1cec89f8565178d18fe1978dbd01721a140438291054e0a8c2e185bf0b7a1d8c3aa876103ce026c04e822f23e618fc6c283d3031a06740cb81cd0a8219dc75e87151752093c11e909a8e2b0b9c1718bc1156e2f1c38a8bbe8c7f02740f380b90572030c2e185c10b7e1d543b090c91b062db4852934d02ca08f41d580ed23aa012c02e912f1e82181c017863e9d7f029c716807f1d9a358a72cd2bf16111f160f9874d1bfa02e476686ee87a702e42e185bd0ec61d840f3809b013a06341e981cd045e1f126c2c5bd1b0936268f183f28f8b3af497641a98b4621944348831111611e434684150c3217fa0c3c187035206220abc5910f8a055a6c2c0b903ce026c0c683cf1d9a4bb2117c7630ec246649a681cd25da05841178026975b1d543a68736865f021c72c832f047a0a9c8c782a51b063df25a4c5450a712b1e1ea92a2865f10843a6832f07f64a3c8f781cf03d20ec421083c907ae3afc51082a7054a0ba45188a3d14861ddc5a4432f9da63b5c3438685084219e41c1836b07920f5c185832f17a62d1c5f78bed175a2ed414885970ed24bcc1f186b1158d0cbe33c8a21054e0a448c782a505d229046c48d851b063e6c5218a31145e1dc47be832f25e62b1e37b8ac69daf3b4c1ea84209da70a8c15382a51f693b363aa87610e9a1d6c0a991c29aa3159499d92911aa13b2e3f98cc29d8f159499d91f503113b0e318828e9d7f2fbc5da8b4717ce0a9c74cc6f70aca4a7272cc4211d1210843a692a30149288617182e9144139166818b351c37146c6794d6f873e0c92660c2e705d2299a631c2e705d229c22fac2972069095e5e18357175908566318cc90db20ab47d24087810e08542df85bd0e9a1d6c2fa825723de06cc70d8cc116fe17dc73c82c11ade0a2c1cf8019069608e2710cc2905aa2a4a70dce1b04ad290652082e917d9386e3a68dfd0d0e1a1494784949c1b0d9450d4bcf86220d2a12bcbcf04ad381e7068fa7052a42fa631cfa9055a448212bc4211b7a36840f682570bee39e46c1889b18c618c44584c63a6ee417212bc4211b4207d40f68dbd04ae39e46c1889b1cb1095e2108da103ea07b46de82b901860ec43a6875b0bfa1b9c6f98e071d7e318c6c18257055a3c047bb8fa51f423dec3454c63884236840fa8c631c1b0ab414b8f809c0f0b9c1718ab70a4a2f022fac0870e9a17d48f78dfd1c0d28e617482e3147117d604385f5179f18d45bfc21304e5) (q (ReplayFast.packedGroup 6 0x40be253869e9e1f1d543ad8f0e9def089477b4fa9822e053a180c30106913e8e1b682709ef707b425692dc9ee318dc3724f5f8e9a1d6c2954f1f8826103c2844f19862a13ba787cea909461a7c187843909dd3bde09b834f236e1a7610384130d3a176a77ac6f702b6488a44dc3732636089444d4ef38c6e1bb2778c37f23dd3bbe1bf83d707f53b4e6b191d700fe3b4a776c30106953ba61c486e88baf04ac1be91d0895b1d8c3ad922b021a2ca4256807d007e175a772c43d1d513b8e1b886e69dbf08141018d629db30bcc34f4ea98946142273cc6811c9f021c3384cb3894646da5f8ccb317e127a604c89e896ff0e145bf4e4d888a3132098c50f026214226d0c0830515362637a815d0e4205660ac8182915f0f041b188ae9b07094c11e8f1e978b097c1238251205d2e561488f2c8acf1da43518566948f148c533418781320f1407c81869467463c73c4a2d94160b4c50845798af24b5a3dbc7b7028d1c963588bc8830f19a42b6818702b21c921e9c3d3145a0b7c1688a46945b0f4c51682d314650f4e17082e505aa2e52063c137069d021e3a680c718e2021a0abc9ad17cd021e5e283d3018e021c2fd85f30e9a2c1459a81571bfa04541bf8a4195b60b4456141578e9a19e450d8e6d05c22b0c1bf8a4107f64a3c57383b107920f5c1ea8b2f07c61ac45788b3715561dcc0ad86f70126055a5e2c0c70e9a2f14638c38124512f161e980c70e9a2f146fe811506fe2ac617182d715612f161e980c7010e19643a68ae306fe0fec94791ef07620f241eb83d5039e0ba450c8a0f143e3a645034ae385c60ba450449af8ac626ba527ce0b25d926be95f81aa904f26bc5a3469597de0b8454a43d3810e19cc063869524360f4c04346958d2a031c043874d15c6293c04385f3018e2c1434a85fb0e9a1a144138a8d198e26b468181d90b2e02b45f3837f148209b41fd8c3f04320f241ea83e3023e4dec62b8b8b0fee056c0d74827810e031c5e2837f0e9a209a5e2ca4f010e17cc0638b050d2a14944184ae395c61a1a527c0870be6031c58286950e9a293c57182e311ed2c163a6875b07061b9a527c695018e021c3a68a4f15c70dfc4134a4f8a4a214a525d2850b4529061b9822504d928de82282951ee526be1708a28935b0b8454648f985d228da47bc2e91479214e1718a40908f146c5f044c3809e33d4261806890632fb41708a92904f0fec1eb86728feb1fd47b182911f011fd6152829520691d7e54682d518491ace51482d5169d1a5604380c726ae19ca33bc2d705d2293a243c2d705d22912241c2e905ae292a1e9c7330a710dbe413805486630f6433942c594360b9457f425786c60d546204131826212d20aac22506da09b2063c0c70842124c06380870be61d343ad869506620b7c06382c5010e1d7c21080b9179619cc5f385c50b861d8c3aa87610e9a0f4c0f68da1011a05541b78b4682ab1dec0f187630ec20efc2b185a310ca21bc3de8813030a21740aa884704ad0f4e16f8be70a4a2b0a1b7c3d3013a026c39c8127031e0732198c0c70842124c0438331058a32240638df30ee61d7c3428c6f084202e404385c50b8616fc3b0867318d219dc0f68da1090e0dbc6b18e0b16da39340468c690cb217043b1875516ce029c0eb8563001e004c2d18e4f10ca20c423b84450d6632121b7c08d03da1a1463785c50b861d543b0874d0eb6360c1b7848316cd0dbe32c81d70ac6168c43287bd106206ac23b8c47088a0dbc6424677858a031c33b8df2858b0b9c16246b5823e330a162c0c70842124c16246958dca37ca162c2e30ebe031c21082c5010e17cc3a6875b17821ddc35a86e50d291ad63428d630f322eec05c85c50b8616fc3b081ed1b42382c5b68e4d011a2ee432c85c10ec61d5459f80a703ae158c00780130b46393c432883108ee11145df86b382de150c086924c8d2b2f142928ab68c370bcc66142c5810e17cc3a6875b0dca0b9c1624483813a026c1e981270e72063c8e1436f9b0e05bc3998540858b031c21084930ebe1a1404385f90be60b8c6f98bc10882465494d81370a4a2adc0f6836f02a106ae0eb83b92589048e1dc8bb0818f021c2f9874d0eb61b943af80870bf617cc1378225018e048c0d58227058a086413983510bf2170c2e085bd0ec61d843a6875b1d2a120c17286950ce61acc5d9861b14351ace3aa874d07620efc39c857f14511a563af868502461252241c0c702463a543af80870bf617cc13782250356089c16282190d0a17e42e185c10b7a1d8c3b0874d0eb631bc53784950ce6120c57f861b83e2497c5d784890ae2214c9154483815a19e49bd87f7107a2c1424141ab94ae0b9461a4123810e17cc3a6875b0dca031c3af80870bf617cc1378227058a089424985fb0be609bc10c827306a20e140d58123089a186c59a8b2f15562c2c3ba81e3077e158c6c4461b8d2a2ecc30d8b8f1a06158c65b4695877e2e3c2928b8a8c37076c5d98d0308f31dec6c4444d991e2bfc221c52519110cc62f9828e824731045738525187d031e04385f30e9a1d6c37280870ebe1a142fd85f304de089c06382e705d2089453282190bf2170c2e085bd0e9a1d6c24a8673024607c492f8baf09122ca42b892592455048e17382e914c6294c63185f90be6170c2de87550cf228449bd87f7107a1104244842508fe) (ReplayFast.packedGroup 6 0x1ac41f187550cf21d6c439887511461fcc3918cc30ab20bcc8178c82830f032c0ab82e70c36124c6458b65191a31d43b886a3030e319a30dc08722fa0ba4173815701961a143ad8c630842470c4668a6514da29cc5128771246a165c33183c50da233041808a5306ba047c388861b07ba0c1482a851d14d1186e8a2861b227d1c462b78a6b1156298a30dc6b107c61d5433c875b0ab21c445358875094e1fcc30d869e8da31dc4351818714c5055e08a815701961b445978a1b251e0b841bf8ac28da3055c06582e915c62f0c50c41578196055c3688d03251e04541bf8a428da30454174815701962a3c5e1885282af1d34563811510ba032c3a686d102ae0f5c90d41579dde055a368c85d019626bc90d928f144e14e405285450da20dfc41346d18d0a2174043917d0cf20dfc18c83c9062e445453d91bf0d2a494c6ab85970ed248d428e86d90da23c3c88f8c50944f4a3c1bf8523147126be342874d0cf2055c5c58cc71a0a2a3444d81d10b2e1da4056837f187e0fec1f186b1023e0f2477a8c5691f30a9c1528f5a91ef42041528fc891b715ec29c485d822a2172437c6a3030d217617480cb10ba23dc4378bc311b523de42e889b0ee20ba406586850e9a19e41bf928f23de0fec53c8a55036207a41d883d70792165c3588a27152229745e486630dee228c38f87230d4615142ac8a7f23d22a22437c85d05d2032c04392351786237242ec77105d20b8c06586850cf223e447b859724360ec442e8a2f07ae0f24358869514622f2433188a316922d1242ec36b251d12ae59a84a385ce2c02163c35d06c630d20e7c0412359032e16380cb09562cd40e78aff05be2b0c2d0875b0a322c8c73b8f0f094641547548ee508723c6413944ab81960b1c043875b039e14946478df30602095c3bd84ab21d221bc409885d07820efc6848dd3171d12ae0ee85a3196e146c2b185490ac233cc5c78cfd09563422445c88b05560a4c85f488ba16e0a5c8824869a31648ea3a1d37726e9032e06582e714561d0c08a8b008e871d0c17381cf1456021c0ee877722d62da488183d1189231ac04c89ae8e870b9c0e78a2b0eb619e404386830d020b1c6f98b03186e07743bb87551926198c6208b69078a4cec2b287431ab221a494e8351190e222c37b868d18921864182816f04e20b041d74c4186c231241dd86f725b231aa3a1c663023e07741e2933b0aca14846ac8867253a31e464387f30e86129c76c833296073bdc9994a97854e0a447fb4361879e0d82515c2e30a4a0b9c0e78ab7058e021c3ad8a2b0a3e146457c8afb220641547728a6186160c441394a2b8eb645f458186630a3e146457c8afb1dca3c3c6644361860a0d82418c57720ed164625383050d3d113628c8bbc839f0454065c5910d0a1d3422681cf14563a544188ccb15262cd48f783fb113602b40f081e9076231045c783e3023e024c1eb8d091d8e4cec09f80ca9457073c22682c70e9a1d6c2928a1b05ca2bfc8f781b30b42146473b91871645073e226874d05d2073c6318a1d23de0fec0ee81e9076228ac1e483d714c239d454b41cf85d20b9c226874d0a4a28448f783fb039e07a450383b107920f5c5078a1f1ceb198c74c444d9cea3bc4226837f1d2911367788ed31c221684172844c9de339d4778837f18c53bc617482e71da614945084ed386fe39d65218ed30a4a39d2769ca430a4a2b8a73aca1b05c22b0a53dcbd305c229ea47dc8fb06ba25ea163c74d233a0b1c7788e751bfa021c76f8ed324693bc6043919d058e3b7c91a8023002e104420987550e9a28044888e0703ba07cc8eb83ff1c5a029c1d889c30a860f6433289f31ab2281273ad19d058e021c76f92351cea3b4e7698525121d3b4e173852511f539d676f9235081a005c20780b90e9a07cc8eb8ed307fe38b473a84409c0f26c41738a00858f021c3a691a1058e48d477891c91c0e4734174898506ba243a8e6c8c906ba22f2703c0170046470c3a691ef03d2027c1fd8681010e0f241eb828d22fa381a8e4c37f23853bc650082e911c50b1e1028203058e06d477888cd919a237c17289a8919b0b9c17488cca3431d6c44d91a1246a470e8e189ab05ca23828e1c2e7119f0ba4467519d810e467476f92352383045449dc93b13560b7c4a5493b85c60b9c49d519d810e290c8df92350a4a46728dfc421010e1d3400a82050406008410082c7036a0ffc1ea83d7013e45f451951b591860ba44a551a1840a080c1039340a33b243c17188ec97b326d41738a02944328844134a4390a620c234ac69505c60ba45214a3994722f628cdc12b06f247428cbc1070291464e101820104d5463e1c2810f16191cee2bf83db0e7521e62cb815f0df221e2255c4ab19b504ce1a58349026608d2765c16d05151eae76587aaa3130bcc82a5187894614328c2c1b107fd3ea61c28fa8a3031d543a685810e6945f6323866ea2d70f6c881515b82ca0f3c17e83aaa287080c1038348a24319442ad51038eaa1d348814dd38eaa1d346e9511f97921bdc1de88a30e4133ee2ca8cfb0dea21e642b8878a22b182431c510787360ef40ad9336a2071cdc874c6470ce1433e5e18686a1370c141d54dcfa26e373c894501da03a12f48095087802e008c0535077894e14fa82dc3cf075541660b28a8286030db41128300a0ab1d543ad84a30d3d)))) (q (q (ReplayFast.packedGroup 6 0x32c970822f0bfe0b941738a930e223ea428f8a808bff032c3a692e1045e17fc1748c6314da3ea428f8cc08bff032c3a692e1191e193c644422f892608ba221d255047108be0658087045e0b9c22180b91dbe17fc4fc8d03246a3dec6768fa90a2a33722ffc0cb088602e4043822f05ce3b7c3a692e11f5217fc7038ce1246a3dec2898cf28bff3ea405c92dd1dbe0b9c0f680870a3e14643598cd2888708bc17380cb0e9a4b8473482e705a630a40658fa90a3e3052117c60901961d349708087045e301c64589a7134a02e491a8fa91ef649f463a422f819618243a692e1010e08bc05c8edf0886381c91a8fa91ef631e42898c808887032c1c2874d25c21d6c7d4844304e610f428f8519260e31ca221c0cb0c1208bc043868101724b7433885ff0ebe3ea476f874d25c2372c3e092351ef6110a3e0c41317b2421c4d08663021e1a8c812917109924582221c0b91f52372c10892dd1dbe1a141c28443231e029c00c8e0b086e09942204725824e465c01345ff810e18241178681019602e496e8671011a1d3497085ff0e491d7e7d4874d25c2147c63b422f81961d349708c0b1f5208ba359c75b095a1aca392c7730eaa1d3428f851918e62cb439b91810a8a15d41d88b6318f6075c72c46b39e3e48d2327c51f1f5231da304c74d01964b8416b8c8f057239a46ef85ff870a07b437d44438c1218441384401854e4322117c51f1801055e0c580a68197032c0ab822f073b2ac4520422f8196055c3a6860710a5062628c8b1682af214c065874d02ae1c9416881891b7a2fb40f983ff0d660f249ab83b103a22ed45f78769080215b45e5418990a6062439282d302ae1d342ff8c8f073a08bc221439d8e9a17fc3e08c8e83131c9416981570e9a214c2ff8c8f01960624169844283130b4c3a685ff16ce07440438755031243a46348dff013232443b483c50ada19a438a8401190a311c2b7816f1fb21504248864f23e50626169874d0bfe2d9c043875518ee21bc64890e90e6e0b4c5b38c7718d215a404c80f903a20ec41e881890da2311c3dd827702b61ffc42e839d0ebe1be47fa8571190921be4378c68915f104c20684e890074d4c11c475f807e029c39dc01f0235186e292861a880310040ad89f710060ab495e472582ae032c04387550e9a30a43928b4f21d21d7c1ec85250e7639a23afc0cb02ae303c3928b4f18521d346158ac70cd230240ed83c1115e203444a8567182a14948ed8e688e4b055c0658c2910a61c946158a2b1462236c3af4a318e9a149473481f5175d28ae0ab80cb1852148c60a472583a2055c0658c2910a61d343b4872503ea303c334856d01320e645fd886f182a28ac6048a2f8792486a515c3c50ed20744457880d112a4ce42d3856f183d21be3b4886e8e4b055c06587251851214e515885305aa0b5c50d4a2d8aca10044fb8803055a1f0c0d54a2b8196214c50582e915b5289e51682d505ca2b324fbc3c5135f1004466d1911689214e06581571572214c710485d813203e42b48f511f160c743998a3290a7032c867875e90630294519480f86fe0fea3afc525101e0b440ab80cb0e9a1d7c2ff8be68d672b1c35985ff168d209e7f182971fd1203e0ab80cb0e4b14946124187852e3e320abc0cb02ae0b5c171874d030e2e942ff8df6830f061c065849302ad1b463288288830f032c16b82e7030e120e2928c06830f055c16b82e30e9a37f4292837f1741055e3438ab90cee14945e184828197032c0ab81870da22bfc59782e50926286a368c18702ae032c17382e915fa124c50841878e4a124c368818702ae032c0438c891a060d8c3ba81db1cee440c1d883f310221f0c8748cb123022cb45c585450aea02640c2815d19ed1c960c381571d2a1b440658711010e1c943e082e50a462a023e0c52318ed1c4664482e515191b4636884930da2021c8be818702ae1d3474a871105ca2a540ed88af10221f0c1e085231502476c0528a2914ea15b404c81850cd205747ec856f15151c460ab81871d2a021c46691c3246a1b443888a6f03b232443b4874d23b62d9c634856d013219a41cc8c470a3a0c1482a8c7e8e23061c0ab8c770a463a52368c18702ae032c0438d0313f227dc6828c890ed248d41e0836303b60fcc40787f31cee14746768cb3187e1ac408f91890665061e3888493030e0b9c0ab80cb0d0a021c6368e790da246048818b2d16ca0ec42a2857503a2320c633815d088a199404c81850f8211da368c2e702ae032c3684711830e0ba417381570196021c53687110e4b43a46ff471182ae318c17382e9148d164604390e8845f1d348ed4187830e164404380cb02ae0b9c24981e71dbe02e434287551916269c6368c8d0ee248d433186d118ce20c464186f50aaa1114068868518da165c4d381e71dbe02e433c808d013a026c1178c3307c61ac4439882f08ed1b46645861b8a4631d22c8c18705d20b9c0ab80cb0e9a29b48ed875502ae0b9c174818714e6021c46691c3246a186c2c88a628c370eec1b08a5a8b230b9c1748a6714e6198c3428a650b2e021c46691c3246a318c3b884210eaa19e43ad856711460c041b08a530e4a296a0c3c2e705c6055c06580870c363b7c0c384930d0a1d543ad8c8b16ca269c5e08c6d191a1dc41e292350b2e198c1808c3306ba047c36886f70dea31142c88c828da3) (ReplayFast.packedGroup 6 0xd8638283608af31bfc2bc4bc78d922f1a60ac6171c752f7e2c993168913165c62642b594f21222158c73306510a8665b8cb10a4a2c2a13ec27d19bd0a7e4f389f10932276a14ec29d056a0a7c1588f60853b0a847b2829d1f050a8615982a08d5b1b643564bdd97d22f7428e8ac0975b405494684d5097a407a591cb2319b9155e2ab856319ad01962f8803d00c91ab62f6803b09be4a9c3564b958a3631fa591cb951636144c5914b958a423b5a562c4e11b95211e4238ac50a322afa423c525108d2e16561851b17bd2d2628b8bdc8dab1ddc36a85a294e3179447bc04f163118263048c2e8da310f4840429ba0ba3e9c14d90be8c13164460a8a71091e315c47b860918da1e6436880b9022a0b04068885d03da2d2421f82a71bce2c0e16f82e318d1182647b859118ae123c60a8a7101861d543a68b03087e10f439b83d71b7a28cc8d782a7055a0b043cc8c1d1ece379c3044b038eb62cac06548f78b22315c60a80c30eaa1d3447b8c6d0da20b0460f843f0e6e0c648bc91af172a090485890a91fde3fb42f78b8491ef164462b8c1514e2030c3aa874d18da1b4415c80b9022a0b04068885d03da2d2421e8737063245e48d78b0311ee2bec72e4b498eb62cac5a48bac98db164462b8c1514652e5683d8fe9211e17b45ca4c578eaa1d3418b87368da31d543a686d085430a8415a90368da31b441e88736983f307c857908d04823d2a60fcc1f1e36090c7904c1f84b2307a62ac85d23a1314626084d122dd048e1df8122989341842339064988b07cc1eb924e98830954120909c987f0aec3454c37824e4a0260acc15185f38640654bc5978a360c7184c158b224d5c53887550e9a374c39b83d1019636f41b88683017230545274c1fa06209348464c1d809a013c81644c981b6132492d4c1b805a04fc0484c15a6a608da600c8870d592fb600d823697b317a42f1908c8bd717942f585f122bd2f260189216975f1a4490b468b849a1a2a596c24116592e5626b8b85883a207c3d3813f00ce001c92d4b7d802631525b1c6910d552d261858b4896af01f40534b49869e0e4a596c04d16312c761608650963300bc8e791ca914b22940188de2962f2c5c8b084bf22ad2c5e25e84d322e12c0e7be82a520612bee027804d21552bce01d84df242d2bae09e8ff695cf0ee46174ae59b8a150a571c04f0be233c2538c74d0eb63dc4065460f94e2183a566c54d193129be1008211004d26c61e883ac91b72b34537461b9d36186c4d8460f91b6183a570c3bf07662d6a566c36314a923ee00a8021014d1f1647d87c4953b05742a68af295230c5c1384a8f8be619c2545c983139a24ac4df899313de1ac42ab88789513084c33849b195122bf247dc9b106c623ea544c51f15f12a1609f8ffa84fb335428d8b1c831309f493c8189163129fe93f8ecb24a129ee1df8b7c94f3103c206844094e3236c0ed81d5155105660ac872294df2d5c1aa8aac89534cec8ec92f282d705ac25447c58f8a2442535cdcb088129a6253858c916b3efc8a788b508ea11c48a847798ef2445a466c8cd25e529962b992d685b32b9463b82d9182929265338a8105b629223b1c5251179110e3b1876108864aac11c4a5981ee0c92506ca59141a0d8c1ae8a5294b329c450e835514b1023e09d808e94bb005401080a094b7165c7264a55953e0d5c54e4a4795d60d5c57049b191f60d5c47947c593620d544c3477982ca338c1d543f38ef20fca3e0c77507e503ae075811a889b391422687c5165d1136292851d19d908be523844d045e1f043e2c51916451136523844d1c361f12523ca47045e1f0428c8afb05b62b52117c5250a3a08ba523c44d0f8a146c60e4a418cc23562254c4a90a8528c63b98775191112a62a084a90b1928ae05b806093ff2b9c1ab8afe84af095c68d444380b6110a4fbc5630a922e1246dc1e311b526966448bb3187d252e06c878a91b7075c0ee8a9e90df32f49c8485d836638123e2c7c51669214e6488b67077a311a3e2cb0105b62b723e0cb2f15fa0b6c56c460f95fa07445b2422f845e306a244c4890c1e1102359c1d71d8d193e23286098bd21182221c7630eaa1d843a68442889b340c64582db184d08be67682db18f901ee03e807b0399032e226822f01961d346388420895b1bbc052444d889a0b9c16f83ef019607b411780870c1202e476f8df31276034491a8493095a1f045f3444d8926032c0f6822f010e193c17191150c1202e476f80d10d661f145e0844d1be51f1605c81ed01a21a0c3a6886f1bf911360f680b901a2021c76f86b305c611323afcb951e3518263a680cb045e1822327c0cb03da08bc043874d222a193c64789ff14022fb46fe83ff05a230a434180b923ae1acc3e2885d1d7d193e04380cb045e07b43af80b91dbe0344359864f022a3222327c74d010e032c117864f222a1d7c4298bf103da02e406886831bbe21be1ff87c51d7e421c42ec00f1d21214e05c81ed01a23b7c4a58be7246a12b43e0c51917bd1d7e3a686098c1236f2328c6510515193e0f691fb0c12034405c8dbc8c130e046fe45ff810a0732117c0cb045e17fc30482e505ce2a4c1c28fa919f22a0428a8a848c13032c2ff822f0e9a4b841c2860905d2318c7d48cf919821454534460981960e142ff874d25c2323c7d48cf918ee145463f45ff8e9a)) (q (ReplayFast.packedGroup 6 0x22d44dc41319ce22764098816713ae05942e180230ba2276c4dc8671051a19942a4913f05264352738c9db05ce3a6a4d0c9a105de276a2aac40f082202ac0568e70826304c44ec85551d37486c4d0455593724cac4eb8eb713c2155474d4eb782624b244ec4eab8a4a146c75589df0d7a2752748c40f0826047c0908e909d57146c753cf1f13a904c67538905265617542078eab13be146c4ea86bd02613aae753852512093aa68c192a29d4f079408781a29d3727842e185d1137219d41e08669227d3a6617e8ac89d2b119c4dc4e9192fe316c4ea4e7193921cfc4b04de786ee0fea5dcc3770d7e0d2c0d991f08e5b07a41ea81a28323379c738417197960b9c5dc4013802600440c881708e4f1cb439387649d1b07cc8f844b58d3212d273ec37524ed39e60eb854d149539de2b281d7253900d601a8f6b006e41ca01ac035007a3eea323c6470c921d92732ce651b792e7628c8b9c9ceb48643394e199c320ffa739c1b303864bf41ff4e658842032c6f14e598e9647ba72bd2350bb619348d5434186823ada726c6bf12851bb63be86ec98bf113417188469723191c32692ca96d30b7c1738be696b714945b4485390a62e445ad83c318bd2e461da8b909c9331f41fb8764972b2bfc5ca8c8898c70a0c34092ca97b3135461d45eb8bd62f6483d85df20f131360da91aa93371e144cd4a93989a318c5494e459c8a401c269900c9c8b135426b912a97bb4ca43cc4847908e2f725f0c51f0a262f8271dc4d509a6409271bc6130d7a10da718c2cd1c53021c8be4df38c9a37ca70dc5ed11f93186633851f18c138660da82cc9c130f5491e4e079c222a32702c0bb016a11726ffccbf014537de65f80a695f3285457c4df39ab60a2404182cc9bdb093c61dc5f11875019612780649bc702e41664ddf83ae15342d14ddb8c9a2db2358c3e30d6221da6e9c12b1d7936ee95680fc90e30ec41518db4818f1b24063484383de4b1a125c04d04963822411c4f521d9196e25f90f0885f015c8d540e381c61f22005c4f50c06101c36c84bf0d22210c0058007085e20943c68823110e21ec438865b0d49350e15d821c90871a4430185e709ea1b6424e8843108221f44488d42979b047c5e686b49b530e2c55a4d8382b60ef40c247158ab21c52362c7850d892cd62ce93048947128c50e82e91669128e59a81150945141e283843699b34a3c66c83fe9aff079c0d14d6b84ae2cd26acc3e3023e1f1a6a2c549088a35062d193130a69285650a8b1a9a370e0c1fd4a159a360ba450a4d318e0a426a691c36b07f1346e58d82d7022a2b4a68bc37f07f11a0e05c8d63235607343418ebc9a1f06ec0cf45ff850e020c2ff4d0580220a1a5e3c36b178d266e1bb86bf0dd924064ce899b004d23fe48088ff004d33f67ee8cf98db63f8267bcec3039933d625e84d31fa933ce2f98ce30cd933b633286691a11338e2e385bf0c7133862e585c30c71337e2e685c50c7133762e985c50cd930562e885c30cd90b3e10282ce96bf333460a8bc695931afc1a542ff85fe0d1a3c7c163033d08763c7822081d303a475582ad052e2d7c6b540e981d24a5c68b40e99a6239f494b821d1c5200ac0e281b707d60fb414a829101d2376c724831d062e36a40a48e65027a0cb45644ccba03a1354260915680e707f4039878a8fa333846dd8ccb19ba3a9c3e88ded1dd617b42698cdf062e39cc6918d4099bf1d5c3a78cde99c31f446f687570e9e0c7466fc7391d1a19cc1558ee699bb1f446f685fd009210e421f8d411d76000c1cb802d027e02a411d80911dd5335e21f800299ab000c669c4f519e91f463e882911c6d1f463e882a51afd1f467758cdd19963354669807f19be395c3e887e905f60e5466b47d1807217bc3e891cb04a2350266fc07f073e335e6ad8cd699bb33546dd82a51afe01fc01f8d0e99af0a9c7734cd585463a32665c0db01b2332a669c6930d22332e72b8dc11da9331e0b381eb0ae6068a660c1b323dd32f609681e502951c86990872098ef07cc1fc46c5871e07bc1fe46c18712053a22bc4a10d824d8c28587530d8a06ec09a85db08ae150a0b7c16f25c51c1e13b8c768e071c0c38385da8e77004439d4cb38082027a649c6df0c511eae3c083fa8c7b18f422944798f06497a06bc1e308f1035606b80d501b21eaa646c3eb0d7e1d9219ac6af0eb60cd410c82cc946f28dc15282911f21321e00a80210145320e8bf823898ff104c252929898fb0e8c99e4c7782b64cdc9794c73a042404c231901898e30b248d580bf046d1a6e3cc8c7108b91a6634d86990ec931c605e91aa88373f447ed8fc508363f52636c60d046d284e0e881d314252a761e18a9c8d771aec35c85da98af1e141c1925686fb1afc1be88ea94931e146fe406f8c5618c410b406d8d7a143a000c06f000201b216cc2d914912a063c185a6859f080c1674a6794ce0b9462b4a679502299a549c2e515252a061738a8098af330463b4c4d98c6323a447c1d3078a024c38a410387aa0e0458940fd8206001407e4481809e1a242ef825f1d9906b6222867b0ed619842aa86f50d1a223c404883d0a6a06b42404b91876e2e425c5ccf71a0a15645c54bd1805a2f425ecc5f117b126c638089b094631dc45184c1f8f023bba60ec6c31dd90c0636183008d6b0d7435a46c18d823aa237fc0311a89) (q (ReplayFast.packedGroup 6 0x316c1b889d512f714744ef48eb86664c9c3578ea6911f0e041c283c705be24fa158d2530cb6008c2e8888f120a23ac1e8828d056123ae18585d5004a104420988eb025605340f681ef13422352158c30b056228ca447c65b0762151475589d9111e0f5c96483d108360f1c492898f13ae26e48ee931f13d1223e2a285d5004a103c208841313c2223c4ef851d13aa316c475c30902de0f3c2c5488f9d56276418585d5004a104420988eb0d7e0c240b783cf0792124c4eb8925078e23544ed86630ede223a4abd04f1bda438a32dc65b09a612f42068413175a0c4c87b465b881a104c5d68313081a104c32d90ee929b045c277493782ca0e9a48fc3fd0f8913ae08b84ea922b1e149094901963e0f1a476c3b5078d233e0fb828a91370ec41f883c70f0a0fea417c01d0b96099411b48078bd239023a0c1f712b51b3e33e867b0b2f256c75d89b68ae31d4c3a486e88a67227c3a08dde89ff13dc29943c7878e26aa23bc11924a50f1e0fb82d712ad0bb643b84f709fe46cc29941f783ee0bb41e38115123e26d44d5857108ee262c37b899d0cc239dc24989a688ef15c41e381f705da04544da89ab1d76267c48f8025003a008c00b8411082605bc23b89a28ae307dc17683c7022a26d41e2891e88ef22ac48043c783ee045476a83c6883715c46af43c785da247c75d899f03ee02e401180170822104c4ce80a7013226ac3328fcf088a268c76b8ae485db07dc17680b900460f1c1128de325da1d548ad43c7a38207da176c2ed03ee045475d899f0b8617444d5841b133a19c433284110af2268c3878173133a11141719137081a10448a8840f22c6030c01185d10526434c1468f47072a013c01883c700d21e94403441b83ee04544d582ed12f6170c2e889b50cde24ec0fb81151d76267c331823b0ed619ec1f1859701861034207841108261b3c15483bb131605bc4d186f5083615144ce8445035a458c8a88477105e3d1c43980310d6e130a367c1f7022a3aec4cf80230ba21044209913711360a3496587551a6a1b3a44dcebb03ee04544cf8025003a008c00b8411082605bc76189a28d9f3b1c4d142ed83ee02e400e80230b960bb411b86b1879e4bb2176c0230ba20bb4295c3cf0519106e20886cf13390bb60fb81150822104c96587551a6a268c3a6875b13563aec4cf8609136a0bb429580ca85db009400e8023002e186475f41f7919e106c0fb82ed113514461e58ea885db1ac447689150d620f5462b813b065600742e5840f0826486c91e92a306fe1d2c11b8e730a222e1c176852514010bb617689410a322532476c6b1122a0f5454c890f247a0dfc17688ec922b0ba4497489b83ee233c20d86b1145e103c209893718b6226c1b58915125e279c62b851d140124561768e09122924de48c83d5247a0dfc49b82ed130928be46781f7145e24644798a9987aa0e0491e4a2f919e226c0fb841b0d6228bc48a82ed125d28be69188ce94070cfc11b49978cea28ca3b1c1e9085107de467841b0ec607da49ec5250a36274435e89ca919718dc53c486583de0dd40958e59069504b620784130b2a165c481812d139507de35881730046005c04f85451d76232c44d82e90b861744337809302e6104420989cf140626141e2886513e205bc0fb899713f21bdc73b8297095121961f180ad0b2e074c0ae81850f761ef43cd8865023e2a8c48792f113f1232e0b98023002e027c94a85c30ba219bc0118411082628cc146816f145e1dde0b985888ec7233c20d86b1183e3b62358c6b111ba1e1c3b18ac7117d1d8e90d876307ae23923b1c023002e05cc04f921b0b861744387866f079207de3c381f70046174466c828d252a28ca358c8e1127a22fc0eb85450eee168c43287bd0d62238c3c2876311962a641d88d1a9533104c208816f11b205742a28a988ec715143b148c38cc62d12358c6b111961ddc2a2893d117e075c2d188650f7a1d8e77681aa8d631ddc2a2893d117e075c75d88d30b4621ac33d85970ec60b8c461889b0d6223223b1c413082205bc46c86f50ec6239254cca991ddb0264468476399d21d8a49ecc57127a238a691c1e907aa348a20dc8cf08363bb429c88dd163e22f429088af11a93bb6471853911ba24f628c88d71d6e1d8a20dc8cf083624f2775ceeb13f61ddc5004eeb8ee21dcc4fc4b8793f6243428e89e48837106c377c40d08260464275429b8cc60a6a20dc3d91dd63a6c0f4801d0b961bbc11b91f108351bbe0f480230ba21bbc8f783f90e9a0f2c77646ef80461bbc0de81e90ba22b1c1ea8b870e9a460c776c28d05913bae74d81e907b210a420dc5c30046174420680170822104c05186751ce222d44de89c7138615443519173055a106a49ec8cf0046005c050893c9dcf1d241ff4ee58706487276cc2e123693b5e01185d10eaa1c0414691aa927b24f476ac5c30ba219c26afc4110826357a769c6f71ced24f6769840d082222d4170893c9da7103420882e91da6170c2e88c1f0ce93b4e45a89c09d9b1e041e6918524a13b2e765856b0aca2762765c9250aba24aa6c1c0951b05233e46789aa8ae715cc74d4ec7804a007401180171d8711144804ebf835a240275dc685081e1044060848a8d7b1af478f4eb7881e104c096c12d0a153a6e0b3932a826304c44924679881e104433c867b09162722738c40d0822) (ReplayFast.packedGroup 6 0x15d44c989bf13fa0ef429984ff08ce05fe89284f5224502ce059817f139a0b6e75d896d091e237416e89f882ff02cc0ae852d066600140bf883f13963aec4b282db13cd20fe00283330a5a0574059817f0a3620fc206841309de208c75d811711e120fe28d840d08260ae4277883f1045215e08b88bc907f0fbc41cc48f12e1208e08b8902901703dc92944ff881e104c7d684f51f6105fe0eb817303ee0f1c3f7851b101624444ba89d1091e07bc1f284ff015605fc927858882ff0d441ba817f130d202e36288f11206123c27f82dd121d1fbe0fb89651396123c3e0c8d705ba279a27fc8e30d8a22f20d7c593035e1f2443b885709fd02ce0ae852d02e60ccc00285450b1213e44fd89e5137e1de40fb83c712da1b1448681d101651de622283bf0a67103c2088413225a13d489944f982ba103420981d70a66253427c4535881a104c4a6447f8a6a14c43a284f508fd13e62ea8025003a170c01185d10b96005c48388ff088a02cc47881f70ef6168c6a088630e8a20dc42a847f09ea14c2059c44507ca33fc33f80b31072122442b84f90a6114ce0eb815d0b261034209851b13d626ec27780f70a6607dc1e38965070633fc0598e4d107e35644c0453383ae05743bd83bf14950cce0028545081e10442098c5b1e3e142c35e8eb70d5e1d2c3a9875b023a06ec0d981c30a86122c32d86b506661fdc3f7880b0ef224444f989d10f8224c40e8815d10c225d40fb8ba9140a208c4e189fb088a14ca3e0c6bd081e104c28581c308223c7c3ad848b13a206ec3a9854313e63adc48886af023a1ad419987f7107a21ac3d489fb138633fc4ba81f709260fbc54947a98a42077475585810f5228123bcc005081e104c75b850b036606ec3bc87c10a4a147c48287f326c2239a3f9c54502e60cda3e0c0050ef2103c2098eb70a1606cc0dd8545121a148c4ec9361066d1de678f86af081e104c62d86bd1d6e1d2c28581b30cb6047435a83330fee20243f983e3038610443ad848b03761d4c2a1854510461f0443388c90b1621d4482890b1226240c0af86a3088a1de447a4875881e104c28581c308223c7c3ad848b03761d4c2a186af0a46275c4e489e10b261bd43b488750cf6276a464c57d1252248c49985930dea1da443a867b125d219e75b888f10ce15f4490488f804a0074011801711fd219e29189b88f833c7c3a5840f0826142c0d986af18b61af475b865b023a1ad419987ef10161fdc0dd84110ea6150c0e1875b0f82103c208848b004a0074011801711fe26f44db81d102ba0d6c430895a904715ec15847c19e3e1d2c20784130a1606cc3578c5b0d7a3adc32d811d0d6a0ccc3f7880b0fee20f440481c308221d6c24581bb0ea6150c2a288231216244c3e089029047103c208848b0826150c0e8835b1046219c5d4921b078d219e4e98cff13e9208e4bc895d12d21f0622292088d6b103c2098eb70d7a316c47989870a4a260c249898511920bbc16e81f712a1196e1a8891e8a6721ac4048532866f0cdc20784130a16070c2088f1f0eb6122c0dd87530a86316c292892b130627bc4e681d102ba0f8c35a835d0b262f343f780b3101625b41adc1f7077e1f0219bc40f0826142c0e184111e3e1d6c24581bb0ea6150c08e86af1d6e1af462d84f3004a00740118017121623cc488890311ce243447f81d702ba1dcc22285a31a8a219c43187450fe620dc661833719fe11fc1ad836e8563103c209850b0386104478f875b091606ec3a98543023a3adc35e8c5b004a0074011801705620fcc48588f31222240c1f1851f121a4b24249890f11ce23fc45e867b02ba11140e980ad09110fce20784130a16070c2088f1f0eb6122c0dd87530a863adc35e8025002e148c29089f313a227ec9648493023624c44e188e301f202542228f568563103c209850b0376104478f87530a86070c75b86bd18b625fc4ef890513ae0f8c755859313b24b24249892511aa07440ae8555179908fe0b7898e83b71044209928903b626440b789e283b707540ae818280cb242c28d89ee800b196c1d885d50b86174420685cb0822076c07b819b0562208c1898319022e08fc4838927111e23ac002905121ea3e74878846700c900160ed819b0cb6208c18c823f076203dc15885d10b96045c2e185d5120e249c4478313081a001482582a51f2d00162f683f30d221aa490b8891000a20aa475c40d0826439486e8f9321c600dc5d7488f83a2151420684110a4a27942b7857b1376278c4f6815d0dea1da40ac8d890cb21b74728423f83b6196c0cd82b10a8a045c18c831301ee103420784110826316c35e823f1262239c48c835d21ba3e4c8708467124108fe35e840f0826316c475823f1f260a94823423f803a172c3e283ef07920f5c0fb8239111e1b748289097047e30ea475c6bd081e104c62d840d21ba43c43e286dd07920f5c447c911140a26640e8910690470c4c18c8823081e0fcc27a904d21be43cc01e86dd175d0fce20989568563009400b811b06260c641588eb713aa0fcc411c40d081e104c41190ee87e7103c209888f09ea41341f98f30911f413c79983f384aa30ea158c40f0826437c87184f51d6e27520edd25305620c941a8865b0762170c01185d1111e2414748898b12fe23ac3f7880b03b607dc1e3828b07ae265a0edc1db07e6276a4c5c40f0826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b746c480f7063d06160ae83c303aa10342088811101a1f0c44a818526720acc6244181878607543ba85450a4a0d8c4f28ba90ade204440689bb13c61f0c404889502ba0614904846d267102ee23b89270af6279415789ba80eb11dc49380050a8a103c20886cd00ea0f1c14e89ed0af615d44f289e3137613e43bd89cb0302235c05d860909150a7617983c3081a104c277832101ee0d440ed9311175101d63668477124e0fbc3c2807513da0ccc14e81b107060ff2199c76b13cd0a7623b89270d9a0fbc03a89ed03ee259400282f30a8a008c2e8828b078a0e9c14e89af132101d62a2857b0aea27944f184f90fdd00161998075000a249c352c4770d4a27544f6840d08261e1e4f38c1513761b563308b168d4b16044ea85d10b96170c2ea92c913ca1484483810f08a1053635285350edd0016002807506660a7c0a686d50edf009400e8023002e26fc28d88fe8dab1a9449081118222494a352c9bf0a2626e231ec51513f516de23f89d90a36241223fc5130a2e24321dbc9fd0a2627820a6c005066601d414f84110826106423f814d0972144c28b85150b0627ec4fe890d02de1b141db8992829b11fc002807506660a7c20c8533029a16ac28d863d13c216dc4ef463d800a01d4199829f08ee14ca2d5c47713b1053628e8519121a27644fe811103ca067c0dd8165029a264c1c083b7876e0f1a23fc00500ea0ccc14f85330b0211fc28a851913b111fe208800500ea0ccc14f85330af216042a282d90a26145c4fd89ef121a1264362847f088a273475d883888ff10342088413229a3f2c269849e85b3277c4ec89d70a36241436281e3878e078c4ed921510c620dc42a85ab05b22724969847e85b33aec24782d88b5711144e48ebb091e258416e88d48a6724ac289851b124a14d4473429f8a6613fc14f92c9124a239c28a893109261b1445f892f05de0f1a14fc533081a1044209829f126627842b989f5138e126460a848d13a611148a68fcb08e6109a14fc5330c7a1454492857313ae26e460a829f091a16aa31ec53309fe18f444789c31242190e0f88389021e343c9354641881a104c087928c8c7b14cc27f840d082618f449889df1222043c5d6463d883214cc27f8411082616d4473858b0d8a05bc1e383b7123516de48286c507820f1a2dac573081a104c2468c15053e16ac4eb890b13e219840878cca8b57103420984451392273c24c86611fa6119c8ab429f881a104420984270cc20a7c7e584732299109e20784110826109a27fc40f0822104c28b89250ae64b244eb89b9091a27844ed8c1509fe2722299c40f0822104c2be857b0ade24844948933091a24bc60a892309ff19842228427a2ce13d48b141838702487203ac0750306145400284ff083226e403a8183000a106428e842689ff01d40c1851d0a2a038c04c84fe8a5b124c46a44ff9372109e012801d0046005c29a88fe883314cc27f846702fd060e03a83330166279428f877313aa26ec4f281d702e615142088413055e27b42c4816f03062642157c1d70a8a15d44f1815d0302235c24789cb14f2351430c874513ce199436a41818aea278c0ae8545012a202c0c040b3855e279c16e82ef03ee259203ac333000a01d405989eb084e27542bd856f137627b44f1841909fb13dc4e588ab13cd13de75d84910f82259220cc3c30831109e4dd8453012a0abe24988d6816701d400280b3055e109c1df83c6893f1034208841322d2119c8ac447d881a103c25e84bf09ea452a229c40d082633d47de84bf1f89114620684131759109e90e838313be0e0428b8910855f02cc03a80050af60abc0fb83c7243a1e1c1c189752426280416e88e2855f0f0c4e380e30926025447240b380ea001429984ff02fe119c05989c30ade15ec206841309de03dc15784199dca0f1a157c9bd02ba271c37a854503aa1dbc1568158816705fc0598e950a6502ce20982ae80eb0ccc002841300ea02cc14c853309fe05fc23389b9055f12f4269913a853305cc2088413055e277c4ec8eab120a1b141e383b50532263a157c1730822104c289851713f6243436283c7076a0a644c940b382e615142ea85c30ba2172c208841313aa27ac4f28521120e1b141e380b3076a264414cc16f0b0902ce2e885cb0b86175429089070d8a0f1c3bd80b30532278c0ae8e788533075c208841302de26440ad8a4a8167103420984c109aa449203ac3330a8a104420980b300ea27944f181d702de15d44c889ed0307202c883407581660014296807509fe038e01185d10826038c27a8f6d077e0a640fb828b1f11038e01185d1081e3da414c83bf119e3e1a03ac18300ea0abc0714177a29a13d48a340e3881e1044209907d09ea421203ac0e309ea12e4206840f00ea0abc838407580ea103c01b84670832205c41084530b6a485c157908281c712e4207841301c60abc83f40e382f205dc0eb84fd078a103420980e3055e41d2071c0750b2a100c209803708ce106440b881b1042221c22984510b5616d42db842708fa1a943c58edd01c5060e0eb84b90a8a103c209853300ea05fc01b84670832205c40d88211082221c229863d0b5616d4320864303064a74352913a8307075c2ca84b90a8a13d427b849f1d02036c06f81830f7621cc898876d0d4905fe206840f082605fa296c40d081e104420989ef02de) (ReplayFast.packedGroup 6 0x2bc60a8125138e0014179849311a22704367876b035e26f437a85950a8a12e428a858b00ea1904949864312fa0ec435b92b1245906be05585950822104c0b7856f0ae626344dc892107c2056c37b851503a6270c949932312f902ae05680ab0b2d0496206840f082604941ab817708da0d8c7de4125881e104c0d7842708ce3f4c27a8fc8812f00d40578493000a0bcc2a292c9083615ec246812508aa025c29688d911a61114201445588aa114c4e44455806a0abc222845313ad04962ca89c111a226f449089b9136e074c0ae8515015a270c949897d07c604943e3885f116e263417783c7079a1b12201c1770822104c24c84d322d10d8e27a8fb886b7274c33089ce82ef10342078411082605da1abc47308ca0aba0d7c40d081e104c8ab84f52291057e4e4857d124502be2a28493091a02bc090815f0afa15ec2b78c150336271c49089c111a2284c4de89b70ed61bd40ae86cf015a06bc199c3df07ca1d020cdc19b06b6273a0cdc19b11b2238447284450cc2109a0cdc19b088a109c1578095125e198449942af881e10442098fc709ea3f2a0cdc36313e1057e09085170b2a151420884131372276c27f88d51392074c04a80ad0cf6057c4eb816f0836263c4f083e102b611546c1415f82ba11146b98488815f124c2468025003a008c00b8411082622f447f8903015e24140af92c90836239c4858095093211147e5415f920a007400b8025004623fc48784f3081a104c4898c150b6a198408d8cca815f007400b8025004623fc48784110afa15ec2b788e71226305448580950cc2397a03ac9c3140a30545008661091a109c22289d0806b01d435e8eb7006a04740578867138502be012801d0046005c05788fe823b103c78f84110826142c0dd87530a8605cc08e85891d6e009400e8023002e23fc35a81d1081e3c7c3ad84110826142c0e1848b03761d4c2a183e30d7a270c4de89b7138e164c0ae87690dea124c4e088d10d9e02b472a411d9d6e009400e8023002e04742bd88ff06ae26e208eceb7004a0074011801711fe1af405740b19d562762057c9bf0a4a270a01ac40f00ea3c7c3ad84110826142c0e1848b03761d4c2a186b507c6047475b86bd18b600142a28403081a02c4775819b02be0ccc0b981d10b120abc4fd89f313a2377c2228863006a215405742af82e61044209854305e614944e689f90cf62a0c545419b881e104c28581bb08223c7c3a985431d6e1af415740b180ea3adc206841301620d7c60a819b11ce243c489857d0cc22c5c482419b9e3e1d2c20784130a161d6c20881c3091606ec3a985430d6a0f8c35786bd0922066c24981ad23b624a4491892f126622fc2c984450ed619ec37a80ad10ee20f496841ad982a103c78f875b0822104c28581c3091606ec3a9854313ae27244ed89e1088a06b433086d922d9124660a840d0826148c50286d514010d7e75b92c90af6239c1ab8924816301d40b9800505e60cd41ab8f1f081e104c28581bb08221d4c2a1811d0d6a3adc35e8c5b0a8a0d7c05889f1092623641b1c2dd05de07dc4b4435f881e3c7c3ad84110826142c0e1848b139e124c1adc8d305ba0bbc0fb895c816307441f1849301610d5e20784130a1606ec2088f1f0ea6150c25c83f30b150cd60b9840f1e3e1d6c20884130a16070c24581bb0ea6150c35a83e30d5e3adc35e8545004a103400b89111216240c48787710cf621e447a83ab076222ac489857b120a046c5d640b1881a1044222803502ba164c20180af10b6217c41d88130f8e2cf405688c711c647341ad40af82ba07fc44f85310e8a03846258489109602bc058800c866707fc201840d08222434488890b120604b43b981d702ba11146ef803510c621543cd8531015e02c4070879318950abe25c858307e6243414ec51f1221057e2078f1f0eb61044209850b0386122c0dd87530a861ad41f1811d0d5e3adc35e854502be243447389051222242c481812d0ee6160422289130dea2aec3fb88770cfe23c40fb83570669057e179815f0a4a16ac495415f881e3c7c3ad84110826142c0e1848b03761d4c2a186bd0a8a27ec49889f313a21ea4431885502be416c4cc419b93be15f4498407580ea02cc4f2407580ea27540c2c5d50b8617442e585210a3e241c4f5890114f218dc05dc9e705d6250203ac075076202ec0c289eb053a0abc493819b24a50abe4f289ed0a8a104420981d70eee05bc4c889bb0dee4a7433089e6853b27b43b483b10a8a103420884130afa15bc49389bb13c61bd40ae81db11ae074c04a87150e42196436e84ef063239420edc9bb13da279c45584911395061603a80bb13da0ec40c289e50afa15bc49389bb09fa278a0c2c075076215142ea85c30ba210342e58413030a0f1c23b84ef124e03dc08b831903b6241c37587bd101a0d7c31b8940830b02ec4f685450baa170c2e885cb163e241c0ee83ef03ee25941d8840d08260f2462b8991124e13bc07b870681770ec42a2840d082616042bd857509de249c4f289e301ee075c0ae8a4b0ef60f5c1e34075817607dc4b283c700ea27ac00282f30baa170c2e885cb030a241c29289e509261f020c2c11707020c7a05dc9bb08ee249c03a89eb0eea02ec4f683c303aa00142a28411082606144f1816f0ade26444f286f725b106161e181d50eea0bcc0c28ba906a2)) (q (ReplayFast.packedGroup 6 0x1d6002883503ed00d600288af015d001603a80970156001404a89f9006a27ec28a89d914f23ea467040359196251c58f8034812b001453c809511962c7c49d4095812e02ac0028ce11f5202ea032c2370599001603a80970156009400e8023002e001428d890f02be123c04a806511fd057e48788bd05ba125475d88f0800b025c055807508fe0014011801702be16ac050415f80ea27e4247809502be019603a8097015616dc00285c30046174400b8665014e19c42138577088a01920afc075012e1dbc055412d921a14744fd4095939a24f4481407580ea025404b80ab000a008c20680170826124c0508173033215f49648c15175a276c4f08661084e1114246815e80eb01d404b80ab000a008c00b8493014215f42b989f30a2a275a03ac0050046005c096857d00e904b604a8097015600140118017092602840b9819d033215cc96484ff091a04b44ed89050d8a232c1e382eb127d04b660a840d0826332c1ad811d13ea19844f8411d8822104c24c844502ee135480b4095812e02ac002811d012a05cc0cc857d09fe1b04447411d812a025c055857d138614544dc4097881e104c2858c5b1e3e001404b819d03321d6c0e18a79023a0b3441790050651047678f874b000a025c0ce840f0826142c0d98c5b0d7a3adc3a9802314f2338476a865b0332175401285d105164d2c184888b04d20c9a055c6a5012f421c0024095800a008c00b807589260282002c5d50b8617442e58075012e025400285190a4a14d44834005812a025c03a800513d6146c29a8910800b025c002840d082613bc18d80aa812b3c7c3a984110826103c28581bb0a861af403a812d0a4a27cc3ad81c3091624f475b809518b61d2c0d9865b012e001420693611262047422284ef06360c541fe90ff0756499a096c40f1e3e1d6c20884130a16070c24586bd1d6e02540d987530376150c04b80750b42244448589030ee64d84473811d03ae1fcc0ae82f31a8a0eac37c88f4812f01d404b80bb01663adc07181258a420a72071ceab120902ee289851913bd02ce4ea851f13d5025e03a86bd012e02be2d085d50b8617442e585b713aa14844834097812a1b141e386cd00ea1684360810f14f218dc04b8513124a0a6420c89b8812f1af405d409580ea00142068413063a494c5d68eab120a3adc09289d480eb01d404a809713ca0014206841309de045c486851d063627ec055c6eb0c6e4a5204bc075012a00142a2840d081e10442098f1f0a161af475b86b50e961d4c3ad81bb0366070c4fd890d06ba150c24589ef139a26fc04b844513fa1604495833705e62a0c2778993063a0c6c87f83fd11d9025e3878075012a103c78f84110826142c3a981bb0a86025a04ac57d0af615bc04a80ab015e3adc0c1892713da278c1e383c303b6235c17789e6815f02ac04a856f0af615f400285d50b86174420685cb0822104c277831b243a0f1c05980af0d7a1e0c3748907124e26ec4f184f70d7e0f0c4e58981088a0d5487f40af8af602540028413081a13bc18d80ab243a02cc1e3857d0b8617442078411015d02ce2e185d1081a103c208841313da271c62d86bd0f8a038a057c0af18b61f1405980e38cda3942059c11d124102be2ea85c30ba2172c4838927030227aa055c005081a104c18e84ee812b14d4057407580ea02ac05980e3025a26e420c817f0836275c296848d012a272422282ae82ff05cc208841313c2162c1de823e825b02cc05581258b8617444dc8d4b0249038e05980ab0b86174449292c905b226e2059c0ab09e60014059829f01561454071849311c6270c04a845281c702ac05780e309a612f4002840d08260e241be86eb22362eb4229849f105e0c544be90ad065a43da071c0ab000a02cc206841302fe2eb423e831b11364422059c40d08260c745d640ab81563adc05940ab81561af405940ab881e104420980ab13aa24144ef8f1f0a161ad474887530eb606ec0e183e30926150c24588d513ae276c4e489b903b2155433c8445035a12240ae835e815702ac4f5891107e612444e140ab8baa009400e85c3004617442e58017081e10442098523120e3c7c28586b50d5e1d4c3ad81bb03860f8c48784930a86122c3b888bd1216240c09688ff088a02b433d92d110761d1c37a891305620d7c179833480eb276403a89e50d7a3adc4fd8523121901d600289d90a2a27ec2db840d08262eb453c831d0c6e1b144fc8947006b0bac1e34005881a104c01a80750156049407180050b6e276428a8c150e662eb420c8299021e24aa002c0e3006a01d4206841309de00144fd851d022e2432002c0e3006a02ac0928075000a0bcc17687330b0215d44f7892b05b60c844e683830ef20f1a176c0350156305409242d98cea0492071c0350a32144c055812500ea15142e185d1082619b439980e30a66160416c40e3815600d409285c30ba219b439984190a36146403a84f30a8a103420982990aea13bc1768857012a038a176c48f104613e408b890a85b3336c16c41f788ee16da0e9c3b107861b141e341af87be0f940fb896c829b19ec33e89cd1d7625b2055c075029a00d204bc4770b1101d601a8097182a04941998097006a02bc60a8125138e0014179849311a22704367876b035e26f437a80ab0b2a151403a89b90afa24840e9815d17be0bb203ac097006a) (q (ReplayFast.packedGroup 6 0x2522062c0c503e6345a063c2d7002903160628201040e0c82062c37f1182005600a8203040a358c00a80c7018a125207cc9b307762622071c9a907662652063c0c10d0a0b3a062c0151dbe08145d580c514ba080451985c50ba619c2062c74d25760804102857f19ba321c5194015802a2554173896e80c70804102801700433d9414a9036802f0a441528f82802b038c4778017126a00544b9837f0a4a4a3c4b54015802e24d4090894f00c6081c0108203002a1e141c686f1118a03145898917013e024c7bc8f9f065a3e52062c017126a1bc4462820312de04844a782070b8a00842e98015018a0f5c62b89770cde245c04f866301263df41968f9a818b080400b893512de1bc41c685c50042174c102801507ae315c4bb866f013e0a6a00bc0e311de04844a7811f00c6005c07c89531176080c1ac80c7020603141eb8c5712ee245c096811d188203dc0928110825b005c100905e82070e0c063c23b00c6031c08180c700c6080c1028291047a4242062c2070402080c102905321b642dc0629098818f038c477806307ae0f544bb80c7122d04861b582070406046e1a483470e963302071c2070406038c73e894e81c72c7c1c0811b122e03e44a98ce912ee1bdc4b9896f0ee2018c00b82010b8a174c101866f0cc61c7c45187ff0736038c818832d20b9038e0318973070225bc3b8801701f2254c67489770dee198c38f88a30ffe038c08dc2070402043c1ea831e81c703e44a9891705224bca062c27b04f20bdc17a820d0416086a00bc01700c703e44a983bb077225dc1ec8916802f005c48b82070402315c1ea8973064e04644af86a307b225da00bc2070402005c4bb80e311de0f5c190832706a20dfc1b580f7129e047c90c893511de03e44a988c500c634b40624103926a25cc100896f19be187483540e3802e33a44bb401781f2254c071811b11de074409080f7024a005c3e188a9020625ba092c5450aca14e44b541218706047610382010649046e58f80e282071dac46140e3840e08044b986a312be031c477811707020c92063c0c70ada2562063c1d112e61da407c89530dee056c1038201018e24d41bf832501ee05643348958818f25cc103820301c6253c063851d12c5038e07c895312e6038c1b282070402047c081811114b20fd41fb82010b8a174c102852512d6169c2498b150ce228ca088c1d10f6e005a081c97300c62314249852512d5038e1b281d101f2254c103820106420c9c1b580f701c6253c00b896b023e1efc3dc814700c6124c46240f9840e08141e483a703623b9c1d440e38aca075c07b82050632038c4aa8b0910221f0c00b8a9d12a6361c4b340e387060e044b9852511dd02ee0f5857d034102ce5ee8d628163001461b40af87560e9c329855a81570dfc70440a1a4f6140204bc6050bca090c312409580762de420e4075821e045c2c240358f0a0fec1888bb8804b1e0c77940239b8649c48a9846d1f8900762f18d1d0c061f2a00bc3bd250d00162068413000a005c75b801d004613a40714023803a005c75b86bd024900762078413002e142c0d980051e3e1d2c2d38eb70d7a103448689fb0a4613a40584017803a14d4002801d002e11e403a802513fa008c4fc402580ea001400e801708f22764012892b006a10342098d5f13de12642a9915509a645ba011c005003a005c23c8075029a2764012841108263b2c3b58389004627bc2b8853a804701d4002801d002e11e40d78025125600d42078413093233ec27d9164802f00d4012801d000a008c00b8411082614d404a81f10b4e498c249848d0e92028460a853b033639c428a89c2812b007429a8075006a18f44ec4075806a0074002840d0826144c28c807509d6277a03ac0350a26009400e80750a6a249203ac0350a26168400e800500ea0ec40e986c5078e0ed404b877d012a263c3808738812f00d400e8535076d01d60028413081a13a403a854d012e075c01a85130b420edc4ed8a411371025e01a8513003a00142078413012a232c49f8389128633a435f83c712fe0d4c88c84f52221025600288ae80eb00d4289801d000a14d41c489d7244e4caa01ac01d000a1034209803509d6275201ac025124e00740028411082606144f2853903e2169c1e38a810ece1d243bf81d513d614ec4f689e3078615ac3518c511b11009600e8005081a104c74d8111004a20d401a89e313aa27942a3807520364044260915480eb043c00e4035821e001441a8e9b081a104c01a8513203627bc24c900f09a2455201ac005022205cc09883db022226e40028e9b13ae20d44ec83b70a96078c3c28102804b00740888005004a02ec087845113b214b429c89a0804b0074002840d082602cc4ea89e524c61e1c4f6401d800a17542e185d10b9600d400e890713ca009441a86ef13d6148c4ea4025800a103420984e9006a007449385d10b96170c2ea8907000a009420680170826275408d80f92036404425d900e803b0014012801700ea025445785b7023614e43c18493091a0f1c2d381df07be06c40da932b003a145c090892513b6275c46a89c90cf215544dc815d14b50076012801d0046005c48589051206047447f4095825a001429c83c7012a14742498a0105de238a04ac0050a720f1c249890f05de22f203ac00500ea1bbc04a89050a2a244204ac51712f5) (ReplayFast.packedGroup 6 0xb9c5b082c70a322dd2163c38f128505f62a281c103720bb40d0859b0016050c2a68cab066e1d5c17382c718c9050e2a281c103720bb40d083370286002c2cc8cb116e205f40bd8d6907ae0d1a19bc00b0b32166c1948cb5195215645b8432986522ddc2a58b6e8287050c2a281c103720bb40d08103087e13c2176c2ed0b36002c2a2859903822ccc65c8337196a32a42ac8b710e5a0d1e1738c66866f15141768b330016325c3a7875d0a32146c19b854b19763ba458743378e9e1d742cd8cad1dd22c1a194c54d0aca32ba190c51b160d0c063ab8545058d0bb62a287570e9e19cc39c83db03f215142ce859b16fa12dc27681038016166c08182ed0abe2b32176cb6f0a8e2daa0fcc5cf0b8219c2005c5990b3e002c0fc832106023a8424a843d01863acc69c804f00620bb46d9813f00ce1e9c40f86ff1da10bb60058321060207e41768ecf0be60ca454385cf0ce10ca6190800b06023a842388d7703f210f4759874f0b3a06e42cd8ec909ea0ca41758549032e0ffc63d82e719cd0ca6190800b0b320c0475081f9087a3acc76484f5099a15142ce84e919a10c86231830103f210f474f84691d5a17cc2ce859b0ce2173c19084af1d4a14bc43f432183f211a423183011d5a17cc33885cf0a8a13c454384e8860310fc0fc42ff8be6353a0fcc00b060211ac23182ff03f20404699800304be1d840e5859d0b3e1104212929b089e0b3402693471c560aec1488d97064237720fcc2ff00160c0423581f906510cd62ce859b18422b5c28e8c188653000c22782190ec2072c21c8d371ae2013412682cd268e38bc14882bb1bc2365c190c39705ef0c843f041f980160c0417b84090006083c3a7875d0b36167c6a686e50bc21b640fc8d3d1bde37040a18d2503fe1a4c3ac88910f9e111c2258cc483f316742cd81f885ef0bfc005830100061d3c2cc875d0b3e0ca40a18397008e0bdc372849501860cd42ce859b1bf637a436c81f98a5e07e219ac04f04a600bc03484c30f4e13d44418aed1dc10ca60058301005a03dc001804f081215140e3874f0b3216740dc875d0b3604fc372814b00ba113437984ed0db218746e0829b1cc21e7c0ff80d90f1a1e2c224842c85ff002c180846308d2000c2a287570e9e3ab421c8d491d82360412f87351df20bfc2f086d91db61f746f7888102860c863d2829a8017166c2cf8d9900161162180c0030b32167c18082ed1d423b3c23885e31aee12540618d3904be0c84719934705721a2c2278ed1009e136467843218006097c2f18c3f0522113c6f2804f1da20e5c26e8cf086030c84180864d1c66174c2e785bf0b8e0ca44228d76865334e42cf8599092a072c0e3874f037200141488de5072e14dc932813f0296181a180c0031d9e10e469c8eb30d12097c180432180060c8419986891d9d0c8669c80030652379412c8321066717e43384329800617f412f867106430c0421c8eb28603000c76785df009e000c107862310f622043c687a519a60a6c1808ec8863f0134027844e860337bc0a142ff8b3216742cd852f09ea33ac2b08ce485ef17842f28dfa85eb1a4434982ef9d4a370472542ed88de11a4750400b8b8e166c2cf8deb23f2116c1768019241a0bbc23a8d711b1e35ec2f3843f0016000a177c8451b150bb61768ead08ea35b2176c46f08e2362a081c5990b36040c5bd8b710a9e2e0a081c5990b3620b40818c9a85d7229c442415582aa08941808211042604bc0ef829880df1df4937873500de2caa16ecc6b05ce32da16dc2db15a6149460b42db8a3e148456e40778be200f42638076808f1394023427d90362064443887d2345031e06388df05aa005202ec189166209f202cc05d00b10b66318862b03590b3e89a846922790b1e3c083d70e710226044865505150ac61d781cd057e22720b3c1670aee35fc272853e855f17e48f2429f953e2d6c5b2415780fa055a14ec6290b52189a14dc02d1ae900160028e5685330014996427b800a1c0a13cc00508ad09de002878e848700148fb4163800a058a037c00500dd08fe00286ba843700145374217800a21ba106c0050e49082e0028b0c83ef001447441eb800a4e42082c00502090426002810883c700148f041df800a48d20edc0051ab90766002917a83ab001490741d3800a085a0d7c0052331049e0028126826b001409a4027800a009a0d6c0050bb5066e33b8e20830b06048c64183854a0a9c7e14181854a0a9c7f0417f8056133c0e6417786e23a620afc7851bcd056e309850682b30dd4421412f825e0bfa0a6c6b91655051e03f8c7c8263001415c8015253101462c98050825b0b1c4d2412587de236a090c76d145904761e28d50820715a42ab40f984b229c2071c611088503161aa8bb280c7038c102801500c609dc10090370b8a174c338840080c7081c102806324fe0312071c0c701f2081c102806324fe0f6407140f981f20a4c1488102822324e400a40f9840e0814031927f018a081410080f9077240dc47d801681f3005416b892c80c70054031827701f2081466e81112191018e03180c5818a005416989888223081410080f9002a09dc153903680c7018c1038205074e059447d406380c603e608880c5040e08141e083c501f224dc48e4111802a031416989b2820700541008203040a40dc15d9028818b031c062801505a2)))) (q (q (ReplayFast.packedGroup 6 0x1d74372843f058d0d3e21f86e4866f1b343a7875d0dca10fc19b434780161f446f484e31b250cde02482c71792377401785ef0d5222643ec825123950cd61228eb0858f002c3e884cb058e3ac46e384bd09c63b82163c4cb00161f4426984bf1b56138c752424584a230ea0bec1b9038e05f407b81491a5201246ea82c7005e091473383350f461ec40818e6f01b6130407f410380161f443a785990b3a1d742708102866b00bc0358697111a0bce12c8cd6848b17c42648e6f1b8239ec70d8e4682fb05f46d14241805e090420b417d838e1d3c2cc859d03721d740a8810300161f442718e6f009237542cc859b09ce39ec733869100ee1c3c08c858880931d840e5874f0b3216740dc875d00920cd417982450dd205f41cb826523de0786166822e82fb01240be82f31cde091411d81e11a5212e401682c701b603fc3d787a1111a0a6c026869685e701240f0817d1cf6002c3e884e31b8213846d18e471cce0b1c70d4245809205f469483350e9e16642ce875d0dd2211c17982450eba01243a7817d1cde1ba40f083351a52002c3e8859d09ea0cdc59284e7058e368a179c75d00921d3c0be86e90b3a166419a884703c234a4651800305e639ac21f83379cde39ec25c8e6709de00c46678315102e0cdc72342f3884a0916123869682fb012419a817d048a1d743a786e90b32167412d8846848b1d74024874f0dd2353436e817d0b3a166419a8847038e06e48f788b1048a0d2c35382f30622037c69784f507e232020bec33500921d840e5874f0b3216743ae817d068e099416686e9045d0d1e024800319460e5c3ae80490e9e1b9c001817d04760cd40f084b900161f440e38347027a00b4580834f06c63a74188834b1cc22ba406c832d01fe113c3d787a108f50d8e1df83c1155a160459c434f80920e5c1a3813d005a000c11d85e124924c2422743478006083c109823b03c212e46a685e1068e113c20383631a4a07fc349834e86c7000c6a685e1041e08ec0f084b905e6037c3488beb06af46944494347800635342f0820f072e084c11d81e1097207ec1a380df08161a441a7cbeb0b7222443e7863b0cba19c46a443478d260cb4456883317d505f6024817c866b01246184179838e16642ce81b902f10c866a68d3d098e34ca17cc10f0b09078602481c70e9e16642ce81b90eba1ba40bcc15100b9050e125879f0f461e343d883210b6610f46d741018f4e0a6a024c101047609a41cb8263099e012400185e30076105410781cb0ec20b3418d82f902f20c7c0f084df028649b41b184af1b7237ac2e7855b1da20d3c72141799a9a137c0bc8d4d0bc6037c34988fd083e2bca17cc10104d20e5c13184cf0092000c2f1803b082a083c18d84b903c2353427784970db20be406f41798d22036c2f187f8809301240bc42f79a6206b2024c2f7009204040e5876104c60b343ab81b903820c5c186837f07562ae4143807f01a10bde080826304d2133c15d82f7066a0a5c6a443358202072c3b08263059a09a4001831b038e1d3c2cc859d03721d742cd859f1b2234e40a586e51a9a03c436c8335088a304a17bc10104d2098c26782bb00060e5c11d831f05ee365a024c1011a4209a41cb800304760c5c7218e2700920aac71f4049863e00b4024929f097204fc36c871c82f304041348003041e098c267839704760c6c3b087570382166c2cf83471a660c7c18b830d1c960eac06c81791b223a841a78df31c550d3e20481fb00f2350a0bcce7f05563ab2080c375072e0c6c0e381b90382166c2cf814b243e0d3c6c8831724ca04040cf83571cfe34cc75081790cd50d5e1a7926506ea487c08083170b3e166c6c8831b068e0e5c00185e309960d5c2338e871a7205e409f8dba86af0c6c0e381b902961d3c3ae86e506ad0d3e1ba874f0eba0c5c37287570e9e1cdc00587d10b32166c2c18589243e0c6c2ce859b069e36c4277434fa43e071c0dc831b02960dd43a7859d0eba167c220929b069e2b1c1c94375862e06e418d8375061a17dc3a783ff038e06e43ae814b072649d41a74375839606e41c1837123fa03443b081cb25160b341e942499a66485c6a641e184920dd206fc59d0b3634946d88d3c81bb3ac46a68aa7005e2d04902806b805e0134120806a815b3434348800b0b1e1f4c1a9804f24621274215852700ce1b5c06e80df015a078494185a286eb1fb4459436597a2481414d4363819201342f18c3f08c2119c4ee435f9432285c28c8a1c86b72f845f4435985020eb21a9cde909ea1f4a175d1bb102e1fa406c8693115a17b48dd82eb10360d744a24347868e00ec0188d14868f36ac0168d32837f37a40df8d92866f21042e4432189ea474a180c6910d2637a46e08dd085db036473042eba37600ec68342c7827e0504694424d843216ec1268d18828716742cd80d301b612c477041038dd20172005c143058e05cc0818117001616641758cb1068e0b1c0b98301066d0bae16381730016166c175854d06410b1e0a182c706a6046400585990b360bb46548cb50aa2326a1a9c353058d0d5e2cc859d01e10d4e2a28ca685db0bb42ae8547195d0bb664e854b19310b1e0a1800b02060b1c08b8aa0858f002c2cc8b710a3622120bec74f037247ba0a1c00b0a8a06e40e082ed0342050c175817d16e60b1c28d8aa0858f0cdc00582eb0eba) (ReplayFast.packedGroup 6 0x3d04125c14500020b941b4404b86363d04805914500960a6a124c241243e0924882831b070a0dfc1c38f41201604fc255424984820a747a082e905ce05140008369048b1fec3d142418db2451210bc043225e3d04017804f0c89012e025804f009a44bc852861704c6363411b41e989be21b49108cce833f07a40b283cb033d083e1b68216840f033c0814205840a051409f8fe4840b3c4c0a08f088007000c1584059800601620f1c0030c8d078600184b483ab000c39341cd800639220e5c0030681071e0018cf68383000c2ff41bf80061a0a03dc00300f506e600186988313000c641417d800632320bcc00319490546001860a8287000c9a641038006078a077c00301dd03fe00191b081ef000c92a40e58006482a070c00303a9037e00180e481bb000c3b240db80060732056c35b17b501de2c084f109da12dc157857880eb01d403b8bd70a362f5203bc521169101d655e8abf0a262b02028c23f0dd1012602f804100fe08146e480a7019e0334247803984864a6a005c5e106ae1aa2004cb890651000e001800900a234ca004c00300720d440e381b902a2002c3e8874f0b3216743ae84151a9a1ba436e805d0092138c0044051800600e41a881c7037205443a785990b3a1d746a686e901ba0172024c0031a9a34f4190869101c1000e01c804904aa002c3e880510972051461d80031d62139c6e3880519ad000e01c804904aa12e461d800b0fa217bc5598241000e0c7c0278c5900061d4421d84e71b5d01463ae803906a21d3c3748178809301240288d931a3200e41a881c70372054400587d10e9e16642ce875d0dd237ec02e8b3106021b742738bc91bb901460248d1901ee01d40288dc105b237ea028c0491a3200e40a2807500a2000c2658ddd005a03dc6f481bf01b613240a187ad0b5a0d4c4154075809234640168039028a0d440e381b902a2040c6f484c10b661eb43d7878d10821e84427824b015a37ea028cddd0bc613246f48dc11bf6386c6e8403982fa01d46a68051009234640e385990b3a06e403b8d150296135c01c8189164603fc349869101bd03fe0248d190bde1aa444c87d905c6472a03bc05100161f442718d3d0d2212fc03b80e10092346400587d110b2387c68882b31a9103860248d191a6600f4124407780161f442718d3d0d22012468c87570e9e16642ce859b03120c6408785870e1e1cdc03b8e1f1a6501460248d1900161f4425c8d4d0bde0374699803d1682205c40d87e9110e00242718d3d0d222d8c18c830f1a5e34941dd8dbe8013012468c84b901ba34cc01e8b411036221c40b87e9103e342c68a84ef092e037c3498e1b0492014400440dd809234642f784b900161f4427384e11a2a34f401c869101b6037424e84f51a6e1a9c21d8003041e1b64126884c81bb12e400587d10b32166c42588410f6a22448dc84c516c501d60be820701ba12e403a40dd80161f440e385990b3a06e42cd805d05f2052a03ac17d00ea012406e80e106323a741518dfa81c3081c070859d01fe070459240ff809203fc6fd81e1038304fc6e340ff80161f442708ee11bf6371c06d84f5005e04fc07f40dd82fa01d4024800b0fa2070428e80dd039613847708dfb1b8e036c27a802f01ff03fc55387af0f4201aa0e5c17d00ea070428e80dd0092091206ec04900161f4427184e71dc237ec27a80dc838303843ab85990b3a07040e58b21027e371c18c830f02323a741d58b810772313a0e5c04900161f4429281cb09ce13847708dfb1b8e036c01780ff0f5a10e421f878d19aa3b120e5c0e10092072c122cdfb03c33ac46e384ef0be2496c6e082ec83971d5c2ce81c106320c3c08c8e9d07562a941dc8aee81c3071c0dc935a80eb05f400587d10b32166c122807502fa0914187831901ee0b1c103804900161f442cc859d16620174273811903960d1c6e88ddd1bb2038401886ff242e17b440b881b0fd2210444382fb1896212428e85191551072e01781cb0006083c36c82591099072e2ce8599040e072c1288846839716642ce876103960dfc13381e0848b091416382070092071c2cc859d0372052c598805d09de0bbc01785ef05e608ec8e587d5110e1aa436c8cd685e7012416382450b32081c2ce81c70372052c598805d09de0bbc179884685df364c6f4802d027e036c0df87ad0f66210444b849d1af213d46f0843b00050b661778dd0848b002c3e8859d0b32081c0e381b909c6052c02e84e100920b6412282ef9b26377409f8e1a848b081c16c800b0fa2138c2ce8599038e06e40a5805d09c22cc4177813f04890bbe2cc82070b3a071c0dc814b16620bbc122c2451b550bbe2f785990b3a2cc406c825118b10b6600587d10b3a16640e381b909c6052c02e84e11662370424b80491ba2091417742c7840e012400587d1038e16642ce81b90b3616b434783010d261a4419a814b06c62cc402e813f04820b1c25b84e101a6496c17a42c7866a0d8c09f802f1ca6383c414830b06720b1c001825901210b1e3a781b904ce0ffc1c9420780921d5c3a781c10eba0dc41c382c7066e1b942d6868f06021a4c348862b066a0d8c09f824106ea394c70782070616344c64f82d900360d6418443758b3a166c6e084b717da38021b1c59d0b36188219ac00b0fa2138c1878e52858f0b1c0248ca11bf610fc19a42c78e9e)) (q (ReplayFast.packedGroup 6 0xa4c8208f11049e40ec0fe80430bf24c6433884b90c920cec023903f19a613d441284c30f2a00b46258fe301be40ca023c0471fc6306c82241fd858e04141308dbd04de093c2204079858e09846de826f043200ac11d829f091e29f40fc80cf019a4d1c061802f020a41ac78a903720ca07f4204807900be418c16c9061008617e498c86710972192419d82ed20ce334c27a882509861e540168c4b1fce412406fc0df06720c22176c0471fce306c83742d9809e178c01884c319e201a427984b90f3e1e2c069849b249a419a02fc219005636f4017810500c6017c30b8437269246dc1bc833d01de06a403d8027027e00fc7f342c7805e00849a28083053e03440f986731b7a0b1c137402180420a4c1548f60858f00bc08293450c9a0ac400c82890b7a359c53f42afa0c20a4c81c40f9809a181412f80310bc603e214fc1051572069e1bf8686805f0414017837f020a00bc0d3829f07ce0a9c14882a304c24324890855b0b8e16fc32980e50c710a7e15282a70546005c7da85f316860dfc90c8686834f00bc082837f034d098673a8259866202920d3c02f054e0a441518105034e09648648f412282156c03f85e50b8e0a1c34380c303e603340a98b2d2149054e0a9823502864d4a12cce750d0d069e15282a70546005c7da93450106069c34340f98fb6188c16a8e02805f0a9c14882a3020a36f411d802f04ce18d421f843d1572030c07c8261268e3d048948afb04b1098679290912182013412cc5f1163103e615282a705460a7c00b402f9b7a0a9c151810504b209bc55c80c3005e4d1c7a0914104c203e48974261a68e033410c802b1b7a0a9c151934900be0de4103863f035100be55c80cd019e124c24780c31b7a08ec14882a3218e3c942f2802f04c2430c0278603098601a43d388830c4a29dc17382d704db14646034261843200ac6de82910546018c9a4805f25360de419e833f0a1a06a403d80ef027e009c01f8ff2849f093c6de42599b7a0a9415382a3020a005c7da93450c9a0064042828904de0a7c33985bd1ace4942127c36d2691090636f8fb2820b09040448105049e096413680c3055e419478a826104e618d4158934720da10fc83084650bd2051445242b19a9e36d2157c26d048204141278259054e0a94130827304d618d45f1829f268e033421f9129055e2f6402d820720150abe1638f40853f353c7da426184c209b6120868704da09cc13586350c5e2ae491e83f90f5606c45a18db500fe46b4143800f055d09b63438241020a0a9c15282730c6a2ae491e87ab168602947da42558ab601fc2e38255050d090614f8105206e0a547b28dd7048209641368c7704e609ac78a862f019e033417781051e2a31dc16c825884db0a7c0829037052a09b47b2429f853e04141488e23002e090412c862f056231dc1358f25019e033417682ef828a06ec0d4812b03110bb679282c798ee0b62158c26d002d0a7e1398240820b0ac414f8c7705260a8c08282a91ec209641638dcd0c5e09ac78880cf05da05140dd81a923360622176cf1105b347440a281a8858f09cc158c261053f0aa414982a3020a3d84136cab9247a0292082c2b118ee04143268289268a00646de829f0ce61c043be86710b7a18cc043826d02fa08e214fc2b118ee04149a3864d055209641f882a305660a7c33842b398160b5c64742b1820a19349a382a90546096455c83fb0f561e14337819b053f17cc7b786db1ee50416082824184c21a1a082c87100fe0a1c2ad85c704b20a8c155871307e20414061826b1e360a7c007803f04723fa4195813d04810a7e4388255016e016c0678143014d09560318027047205a418380ae820b0ac4438807f050e156c2e382ab054637d412c806304d63c6c14f8105144e04f47f492db007e062c057805304aa0622082c2b3013e049c0b291c500a60412159c00f007e4b1c11c429f90e201fc143855b0b8e0aac1518df5036206cc0da80af01fe3fa409e8a2703ca46b4007829e856321c403f82870ab6171c91e83f9235a06c4007826b055f02bc14fc2fd0471096612c82a305260aac154903520ba4d1c7b1429b87d6079c04e809b019a06bc030816301b5098663b8dbc849f0964127825b1e2909668298291054e0a9485b9105268e3e7a12ac307050a009a0a8c72902a109360768138824b049414f424b84ae27fc6b542498bde34ea122c60907b9088609e825b114908760bc935283a306d4973412b87d604ac06d4175820e044c098416d83da02e406d415d82ba1dac1e2855926724b3c95a411f84fe05b497b91aa80e744148a286db062a43ac349804b2252134c5e4400d83fe0874006879705721f343f5863b05f60e54144405380b6015c06d40378bda00dc349840701b2137c8dd8e1b03d2205c40d81d1242e05d43f48887115a0bec355811f0dee1da439188cd112a01cc02987c881e7402c8978f4104c200b409e80912289012e90f823b009645041348f41220a03cc3f087df0f4a1fec12586dd228903ce90f823b009645047a08265214a01341349105028a17f4122832b065a43ac18a914520161b7426b802d05361e8c3d887fb10a216cc1b4852922720b4c27980f3044212cc6d88d870c02138496686550d390916026821f05aa0b4c120c001048a0d9a025c241049221ec44088830fd21e943ce804b220a) (q (ReplayFast.packedGroup 6 0x486465f83ed014e4d4c01f844125362ca407e80db074a0c9a07ec15b0a0a2cac277861a812b008401780950086017c05192b7014a32fc24a874d010e476c21140958042005c01780a502e60c3c080831f012a10f415782e505d20b841908dc900520bf41558f1b20f6420426a813f01fa223217ecf1520da41842f48006855f00bc0108101012a10f4187831f014a05cc00b82fd055e3724014830105563c6c83d908109aa04fc027806701fb1e8c3d880fc860341b4830866508ca19a42379065152a117c8344101814a00fc0cc80a31b9232fc95b874d1d5d025618785eb004202940b98017063e0c04170809505563c6c003907a812b17ac78a9061000f135409f8bd1012a207c0038100864300840528017005e4adc24a921b198e31bc63491f9190a1114832829320790c06187831f0bd600840528173002e0abc6e4802906420aac78d907b211a097c26a813f060233c2190cf1520da418483584810d12418c53a848508ca4192157c31f0042029400b802f256e0abc24a921b198e0c1c8fc8d9b1b4e1354533431f802e3fa41558fe6861f0084052802f00c60964339859103f2108465f8229014600fc18782bf000a17cc03bc1f90ce6349c05284412592121424a8579086212dc03b8bad14cd0c3e95b91ab092a06f40da857f03450c1e53a82e714c50c06003809481ff01fc07f92da85fb29d417382e314c628d4133923c85f704fc40a82f9a40a0002179ca25078a29ca151c75b0e9a1b9c065423da56e125210bc25f04c1025e30482cc80d7367c1df83c11695008600b8db50042193454780171b6a008403582a91ede3bf4154864d012e0ccc7b3409784be0aa4339870f04c23dca035c017004236d43268a8f002e00846da864d00d60ccc830406b9e2a41ac12f86730e1e0984837403d80d21e7c8cf8055087a44ba00bc03d012e0a9c151801700d610fc894406b81863d0436985f1087a23dc897403d812e0a9c1518291002e43241528fb5005e0ae410b90a5047a10fc8948f41007a10f4897805506de1f843d2881d00d6145c5a0421787da0afc7a086d3087e44a42f8843d225e013c05280ff06ca402a04bc2a70546005c01782b92282085c85282f301720b3406586cd1b5a467c43d809685e7005c15382a3042e42940179141052243241528fb50572017c8948f4105df03e4174868a842f0bcc15382a30522005c864802f2282094c1528fb500fe0bbc89491410bca10e489782170f4e45144418aec85df0afc8a0825307da0bba17ac03f040d0bbe067807f05ea02741778207840e055c02942f5814e00fc17742f3854e0a8c00b82a51f6a0a44864805f225200bc15f914104a60fb405280ff05df2f6480540ff80fe03fc0c9805b02050bb609c80da858f031452b427d8fb63c0a0d3c13f0001005e017827d0172005c32681a70493393c16641a7802e19345478017005e09f405c80c30c9a0a8c1f681a705da08ec1138671040e17742fc82c71e7644ac80382490fae2c643d9800722ed0b1e11d82c685db005c0d38ddb005e09f405c864d07da19cc06786710b7a0bb40dd8ebd03964942176c07f005e0fb40a180db014e0e9401f832685b308fc070427d802e1934547827d002e01fc0238ddb0546096433984211172029482c8273061e0e1c54982c7224e1b6489542c79c8a30ea14fc3f90f5606d4718427d802e193454781a7802e193415282a3034e0a8c1528fb304a619cc3878fb71e06098636c84d304fa1bfa0d3c3331f55059e5c88670820b011c8748cbe808f010c0514017805e005c5c88e4f2595005e1518017005e4adc339849525920292017c29f008e00bc082816703e60ffc37181a71b6a098414982ab2086156c1bf8ce2856317b42698cf084c300bc0d38db5020a011c0b3829f03e60ffc37180c31e2a41b414b90370112156c8328ce30476099c814804d087e193c83041a782ce39d414f4167853e030c023802f020a36f411d826702ce069c1558f1b2062013421f907b006201a4127c7a7103e1bfc84741a782ce011c017906d052e40dc0449065087e418423281fc82cf00bc14f8dbd008e18d40b3810504ce08ec0619347034e0a4c7889027009a10fc157803100d21e9c40f86ff208907f675c82e705ae2ff20d3c02f053e011c31a8167268e0414133823b01863c548149037009a0aec21f843d055e418c0188e5c82cf0ac40104153984a037e2928ada80bf010c6e44047805e011c6da810500be0a4c15590431bea3c6c846855b00fe0a1c2e381fd2436069c06680cf091e486406f80c3052600bc15590431b6a156c32985bf0b8e0224844825f00fe0a1c08281532062059c16b868b17322e5c5d38ba120f611141e285610086108c5cf8b3b0aee422a0b3c25f055636d45e98bcb17de03e422283c520f62f945a3804302ce108a0fec02f008e36d402f82930556410c2ad85c700fe0a1c6fa81051b7a09bc55c80cf06da01e202fc02f008e36d40828dd720d63c54836868904be0a5c81b855b00fe0a1c2e3805f034e033c90c8d7d01bf09bc1b98079847206240b2935280bf00bc0238db520da0a5c81b855b0b7e0224832906b0d123c546de826f1572030c06680cf091e017c75c906308ca11a4240906120d200b49598fe6808f0b1c9a3829f018600bc08280cd019e09846de81f9047609bc10c802b00f2) (ReplayFast.packedGroup 6 0x98c2fd86710c9a01e46e285c701da31dc10c802b031207b40d486eb031d01e67cf8295216d006e0768007012a03b40038041019e124c022826318ee072c2fe84391b963ea4375801b0096396c09182190056092c445807f0ab60a1c2e3807880374d1c339867103f21bf42e3833b0036048e666822e8037086401582390312006c0ab812281e703cc8a041cb800e098c0678041091e08640158063039608ac58881378d9204dc03d81ea83b343ec87f84632201072e07681c7a69211020c7c24b02df0b9c07e41618426083c0d687530eb6195a076c045000e03b424781a310d21e640b08007243e068c8eb816f055a3ecc7d58faf1e06097c232817082df3d048a091291f6a44dc12f846702e10586003804501da123c0d188690f3202e40618263044a4b748eb81610dd6012c1568fb31f3e1a241254161800e01f41568fb31f563e7c7d7868908ca2c2c6348355187901f67a09141220a44a47da913700e6119c2f18221201501ae01881e8808b001c15582a900d617dc132928b0c1a02a48fd800f008a08d493a85d7034604541b88f051f4e3f3412d83f1156d01ae10c802b000e01ac03e816102de31dc0f9818f1b8a014a0c7c26306d608c20b7c2ab05523f746de82631f4e0fc47f086db0dd60aca0b0c07d00d60aa4149800700c617ec3398671243219346de8dc504c649047c083f1025636dc0f3804502b7042c0fb80d08257056c16b812a80fb01ac003807d012b36f48fd8c770b7a0dac119407d819e0334035848f05560a4c10c802b000e098c63b809500fa026c0b781bb0316059493081c102c206a20b7c00700820aac14982190056018c06d8053026a049c0d782550352071c0b0cf2d15d6222a03ec1fd000e0104155829326a6029c12a807d0102222c86983f102b60b5c5ff8b4d025611141e28d872482308a0adc15b16cd04ae5fc83b916990256035800704c631dc06780cd0082124c03185fb03f219c49a385c70c920cec04a809b01c2062c0b181610456048e184832281fb0acc16b818e81d742f485c84632175038610c802b01b606bc0c44095800e01042fd86710b8e43a433982190056018c9a980a7047201f403d812b026e0d14070822e80d7001c0d180b9091e0aa41558293043200ac0768f8f1fba475c42e8dc501a23c143cc816d03ce097c7e78095243e05c40358fc3116a00c407e8fa707e22eec55b8b3f088a04f41dc8bbf1eb62ec40b78575008a03aa07ec31b1eb6487c7e1830d1f3649447f0812303d1025605c800701da03440f38219005621746e2816d23ae098c11482250556001c0d182a91f4e0a4c7c780d3012a03f43758b5c82871df439b40ed8172086401580630082033c0a18263044e040465f92cb014e009c07d816301b603b41914143808202e410c802b23f616f42df8087197e4b2c053828d0042016c0a141a38bf6059a0c7c35d17e5056e1e283b91922490462341019ebe032a07ec35d14aa0ee452340d3850200ba04ac09505ce2b9c5a9409595c230d2017c06304260bda010c23702c606bc06d401795ea0b9c5854007804200bc0038e0b002e010c05180b9059a1d6c3a6834f0195005e010802f000e382c00b809501a602940518173007e0c7c07e8f152052091c17e40fd804200bc0038e0b01a60254051803f1a4e0294994801707da0ae414982ab208641ec78d903105de423407e81bd036a0b0c0d184951b4e486c66385a514ce078466540fd859a1d3406586371a361082069c095005e001c00b82b9018602cc06982ab1e2a41848149065009a091c32740d3a0f63c6c818804d048e00c43458069211a1e7c8cf80550da102560038021005e018c04880a503f219cc1ec842104de17cc338864d03b1024605c8b910491001e0108017005e0fb404a80c30172001c03380911e2a41b414b903701f610fc21c831f20d6418c01684808123008401780b9002e0fb414982ab20863c6c07d843f08720c7c8469081005a097c09f8091211d019e5c88332800f00bc04a80b90186008400b83ed01fa001c78a906d20c20a5c2f4903700ce033c247849301f61e6418f906508ca201c6588221103e206482987a710fa034c8359005029604fc58540d384be0a74292800080cf17a400b8f150cca0b8c344846120d6013c21e9062800f03f401780950172030c010801707da0ae414982ab20863c6c83d803101a603ec18f8007087a420409f804f049e019a003c2ab20f617ac846800704be0efc17887e7103a2f42003d07b0bd6423412f800681f7033c17a40d3802e03f4155907b1e3600c40108293208601fc01780950172030c1f6806305c6056c0b981e7013a123c3cc8207063e040421e908105f6135409f8d9b111a063c3d180530f62009c06980fa82b70b8c00b80fd055641ec78d80210526410c03f80950186029c01f831f020210f484084d5009e33c42f6908e82030b8c83d85eb027e0be45e840fd805e025400b8b910ce619c438785f301fa3c54830906b042e41ba07ec021005e025405c85912356376c5c886710be616f43399219197e0fb403180cf091e124c0ad80a716fa4d4c080803f064e0e940e580db1d7a2dfc09c84410a0a03f42778bad14f5056e05c83ed013a059482c814303b6014c09a8127049904061738021012a123c24980cf005e02e42c891ab1bb62e4433885f30ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x18c00e8ab905724ca416682c9053206f40e191ad01ea01c407987990126076c6e5804b09c20ab4332866704fa0b3a049c30705ca0ba4634407185560aa47ee8fe11efa3c147ad85e11b2e013401687db0fc20ba46c2401d870e032c003830d070a0c6c1a8800b042208ec00280c31bc603540d4810710d2007408e8493014e07f430780710102047c6e5804b09720a5c72d80451e4a3894049411f840e45047a09129187e432208ed091052e4292083c0c3047600140038089015e07f400680f303b6372c02584b9055a011409f8f0281e73de415690a4801b0aac1548fdd1e0a3d6c7f08fcf1f363df4302804d005a03642f08693081201a4006879f00e216c2057c07f015e0a1a06acb571b89034e84882951ef1032677f813f1ea1024e026802d00d2432c863879103f6013401680690f3e1e9c441809321a242cc204894a8127467c016804d03f6181464a82230c460f9415e85af01aa1e2a012c64d268a37cc0428a830ce9002e0028271000a001c1c3830d0196002c55c82cd059206f46f992510075002e0058007061a0e1418d823b000a030c0d18dc5151219cc0d4864d0e1e00740128dcb006612e4048c045027e01f679282951e050096002802480170e1c0658007042200140058ab9235a0b22005c00704220c341c2831b047600140618091268e06a45ab801d0ce61c3c0128dcb097200cc022813f1e863cbc0058f3e808b40248068ff90017181434986d9001500ce78e813f1fd5009601980251e763d0c78586ad1e7d009609f9009004a3fca019d09f1e3a428c13090a6804b30fc803401d874e006e09582e715c10016003801b000a17dc132928b0842057c93a4005803600143438005004a006c0648045012621a416082bf000e001490f802502e6006c18d830d034a034c0198c5707b2067c1b58a430d2a48fc8ca801d09160ab46d3900b2252451426f8a388067001c90f80d300fa0ab48059129228a43ac01981e881a70aac1548f051f863f847ad806b1f35024e0038005004a006c04980c9a47a1082049c0d308410016012801b000e098c002820e806f1d241d54005800e0844113804504c600140458025247a006c031803704ee07940fb809303960ab4805813d1e81024e15582a91eb604f47824037808a00140038025044a098c045923d0036043c08f4005804a001c131923d0036001455c4025803600943438025008a006c064921b000e288401b87ab07f20fec34a81b50e9a1e141e291ab148600ec0458241078a0ab40498f412282096c36d8a3f023a28f201dc5fb168500de00380d310d200dc34a878107fe06c43c0830d06d62a0c39b8653051a004400c80a90b7a08da01bc03b000e0c6c90f830d07060dac5219195003a0ab404c900b22523a4c74b914521d644bc0bd8036803b3ecc7da8fab1eaa3edc7ca8fad0cbe101426f86a103fe007201dc0070636487c15582a91fba3f0c7ad85e300760dac7f091951e0a137c7e4825f1b4a22ca069d24b001e0044186838306d6032c11b88a10f023b341ff8d5b18990326012801b084101f67818fab00623ecc7818fab1eaa3edc7ca84df1c361a4c459813b242e205c36687e907260cac45640738c2a280a012c00704c6011400d8073004a022c55c880f0f0a091c0cd4025800e098c012807300362ae2039c00704c6011400d8229044e0014434808b057e034c91f807324362ad4407878500fa125439f8439046501f615582a91fba3c1436f814524e501ce022800510d2001c1148227057e034c91f8263011608940838143055a3d0403980c901e610e403e4143808a001c131808b0036047c7d48dcb0455047e37581e0820f086400d8045000e08940028263011621a41148227057e034c16082130056018c11a82210ca60a0c10d814303c2041c0a740d3823e034c10d4005800e098c00280258f5619ca002c227044a08a40038263008a006c00382110426018c0fc86710ce6001432681b5017a030403c820d092a078467780251c6e29aa0b4c1690435091e1238241055a450436d9144848f0aac1548cfc846b0aac15482211fba0b6467c8a928467022c003822b055a3d04064807c845708ec7d98fb51e063ebc7d585df0d12201c40c887d1925022e04582ab05523e9a110c3f105e60ba4429421785b219ba03cc07905260aa47c041699ab6034e0b480d2808b006c003804523f616f42df8087014a108491e830d0d0e10841b58511046e2db4217420fa47a2ae2103c2972182119486240739e8201cc8a041f783ee0b9c16241f794220ba457f41e184960ba45064045800e006c02280a501562ae20b8ca851e69048e7948f2b08c63c9a076c2e905ae288c1e28a50808b01040808dfe8037001c022801b0bee0994945860d0152487c8fd800f10ba08d493a81a323ae05dc434923f03b60256581817081173e7c1569104803703b400d808b1b7a07cc90c80d10ce602d405b8d3f10d1022e00d80ed008a001c1318c770116372c7d481a9012a012c1568f03028a3e7a04ac0070116098c6e586eb1f5210e463b849301da048c04a408b81da001c1318c7703fa006c022808b10d202240edcdcf055a37c2045c0070036123c2fd86710c9a192c045809483973c0c09e8f548117371403182110116034405a81ca8117018c0da808b0397083c0abc6c916210256022801b000e) (ReplayFast.packedGroup 6 0xce01985f900ce0412019c273000200cc1c680cb04b23594965403384de00040198167006e4adc58a803a806f059c01b403384de00040438033162a00dc95b803b8ce61cbc75780a4806f0fb415f80ff00ed00ce65f92cb1ab60f44339403187da049c0b6401b86ba2bf2006c1b5038605d40a4400b8d02077c1b0828c800f30245a68c0502ba3032002c18f035100060008007001600340029203002236f400d886905161a1c48a8ce28037000400680051b7a1a1c63b9219070633ca002c00b000e000490f804b001a002c0038001243e00149258011003500360058001000a001c019800d006221a401b83f907f606d497e4037a406004418683830196338c1668e19051a06f401b4033800e0014000800b243e00340258031853e0c341c180cb059a0b2470c81bd006e37ca006c0050002001c005800d084100be7808f771f4a00747d0400d80c602e4166808703be02a400892ed1b8a34c2005c001000e487c9328041240647ec2df8005001a156c0054025976a2e8c5a38be702422fba006c0870b7e018c70582cd05320b2414680b9060646b4288842080030004006923d000a001c03182110066009431b80cb005e2ae40f3815b006100be031802f02160a62019c00704220004006923d000a011401d80250c6e032c0198001001a48f400280630416378c0d4843d053605c40b782568077001c1088001001a48f4002803b008b3a2c55c403b85560a4c0128637019600cc000800d247a0014031820b1bc606a421e829b00763c8c9a39380807b04fc79c403b87e203f412b4033800e0844000800d247a0014031818b021e0c5408580330076009431b80cb053202bc0d4888b028a04f201dc0330002042c003810f03320464108800d247a00140319319004a18dc0658299157206a404d91e703fa19cc01381d9259210f414d8a2b04ae04d417382d7180609b415940338002042c00383150332064c0c58211001a48f4002806305260aac019873d04e218dc0658299157202bc04d90d9216a435484990bf1c7a009c196871b07e2016414d8c3880670a4c000810b000e0c5408781990232062c108800d247a00140319319004a18dc0658299015e06a48f381fd024605140754025801a0014138401ba68a0152006c00704d200040b9823b000a08441bf831b061a0e1c1c280cb001a0b2400d803110d2289c012929f097200ec048803280770a4c15480c8804b001407c804f0049006e1bf8005070e032c00682c900362ae2012cf1d213e42547f5806b214d006e0028387019600341648385000e0c3418d837f04d208ec0d4801b0016372c25c8005004a00cc022813f0279009614982ab065e3cb200dc005070e032c00682c900020dfc1c2800706360db4108826900c619cc54481f90b8e006c0dd8163145610d4249822e8037079c04d80cb000a018c6bf858126320094066801b01b605fc14980e91a5600747474025838a04d436581d48037036c0bf80e91c72007468f400d870e032c1c28007061a0c6c1bf8211042609a4000823b000a006c01780890062289c012804b1b9612e400680f3025604fc022400d80e20b5400640319b8a36da017c063059a0a640da9364803701fc00d80af02ca0a1a00dcde31b91000602686370002001c1348c77000a032c1fc81b5059a066c3d5801b03660fec3a5834d0e9206c46d4921b014a00bc4348079075a196401882d505d230ac5a78bfb1da63092017c001243636a4003804d04d231dc3d583f903620fec3a480050c6e032c0da82cd03661d2c1a6819b014a18bc0178287003200ea017c63701960b34317802f007a10f4030405581f2034c027c07d020e0a54863801d2181012e002804b025603cc08382ad22820074894404d800200141bf82708077001c13a803b011600f4017803105aa0ba46158b4f17f612a4612403180620b5c505835d148900be142802e807b086c9c6828680170014005811d027a04ec00e90c7052e4502018ca2914be2a3454a81211499006e076801b05aa30ac1e28b4e803728a41e28a9480170a4c155909321ae3cb400e90cc80030014003800b04d218bc31b80011572047c06582cd017e0b2404181b5000e018c108820d043605a409781e101150006002800b0c6e032c6f1862f000e09a42fb821101aa00040fe843f18aa06a400d803100f2051403e40318112353c0ed401b800e006c15482ab1a9e022c0a28f048003001c005821101aa001431b80cb1bc618bc134823b000201549c1804f014e10fc04081fd000a047409e804d011a030c09d8207006201a401e413d9e820a5c792413ba1820a5c89440558016001c31b80050196378c10880d50c5e4e0c00dc01b009f0eb4384802e8003035496193470ce626c400d843f0ce61c3c0fc81fd268e196404680c3000a013c03480011e6a3cec21e8f3d1e8601542f686dd09a630043ef4069800e082416b82d305762d9c62382b7218243143f284630f8606ac2498c88800301345be80c3087a04f43f087a5000201a4018813a827b015410f90fd06560cb418490e68277051487d404f9e3a427c21e90a1214e013c158412b9e820ab4781411f80824802083cfb3003a3eaa07cc29305523dd47c68eff003a3e12025c2ab05523c147ee8f7d1f86007617782d701f1002e0028271070e032c003830d0636002c108823b000a)) (q (ReplayFast.packedGroup 6 0x2f9a047c31d063209ca006c385001901e61e4800080c7314c94e405d86320002016c001063a0c5c0a7401b9866006c6454013802600b402e8001063a08440558101062e4b2c8d581bd017a074437581f7152601242918a67014602ea030d2cb0e9a37f202ec02d00f2004c15c801500020c741088101062e055496591ab036a02f40e8809f00ba10a406980c5055a0a5c7a88f911dfe018c7c6405da35607449658060805b000401683d500b90076047801d055a03648ba401d9f8a3f7c00e8f0681b342c48b0801d1e990176016805d00020dfc0098091863a053a02ec02d06fe09c4000802d079248fc1bf928f022a004c10891ad07ae084c188831d00f20ae400a8229044e1bac069805d0972031415680b10122128c8158aaf01b213842c4827b26dd036636f8fd6818b1bac66484a3015f05140a08f0c81231bac06980b10946024436e8022812302440578f9d01b23d7202ec0130422084c211805c81633f340a08efa80bb00b41bf86eb251e045424a844108620172057c09101620ab40578f4d204a35848ba40b19eba3f147838d611fbd024636d809101620ab405782eb21f102c67e082eb1f3102467ac82ad204500e60a681de805b000401c82b9002a004c18b815504220c7403c802d029e0242057d1610db6457a048c00107b646b418b831d00c31bac0f080d2809307dc0488a92805b0004009831704e20afc15c80150202084418e802d25ba32fc058402d809212e40008013062e00e41ed82b9002a0554080821106220c7403c84930dd6018405784e124de37dc42e80d30872092c092850f005a03c2057c00100260c5c375821305720054138822903a6055408083ed015e1cc422080dd03720312057c001063a13c2030c0490002004c18b86eb092600e41ed821101aa12e410982b9002a09c411481d3044e05540808311063a01e41f680af0e96018442e80f5091e086c63181ad166a4a6c07880d304960494016c66501323f847e48f9b1eb63c147ee802d1389034e10a84a301930304156938081833f3478040498072004c10982b9002a000418b82710452074c08083ed00921cc406e822707a20f6c0aa8211018206e421186eb0882031628186ca8183124c108936f0b0901861088df6809300e4009821305720054000831704e208a40e980790e6a1dfc3be83d1247e08441f684230882012445a8060815f084406a82130572005434f81ad0506086c07a8b7d10b9023e85882ad1efd01de1d0818d07b900e60008013062e1bac0008013020200e40478077062e01e40578a9280ef01dc17282e71529023e18b8271057e089c11486eb011d02be049866919910246292803a811f084c188831d057200541f684931b8a21746ca878907ba0a0413f81ad043606e407a408b8116023c26d84dd221d023e88584df2239022e0738ffd09b23ffa01cc00100260c5c1388227020232fc10d8211063a372465f8271057e089c1f68039014e372c06780ef033a13b2042c0e72002400c7ff86890e2e310c59b8c91018a342203ec07d1e4604fc14a8f008107135426b84d122b901f67a982951fe101e603c86eb00260844000831100f209c4112822905460c7403e91ab037a070c09880f50ce60ae400a83ed0e521cbc06e81b90d9631fc2818a6a80fb004c2fd8d4e80f3004c18b800080e31b1c36181ac8027004c139404f889a0ba4047835e80270dfc00940479e2e0a447954033952e209a009c0130066011c8d7804f04e5017e28f8a66809f000418c8385004e04fc0fb40478002004c1378273044a089c02380a5033a0e44038804f106a017c11e404f800202940ce818d07da20d42208d27092a030421882ec808f09bc1398013008d013615384f114ce12c46654047819632fc54982250432000418c838503ee013402780a5033a0f6c023807704324dec3f8889500020ec404986690ace13c4533407794e60ba4648407180260654000403b8e220b9c01d406ba2260a9c82b40698306398a009c115020209cc05c80330026355c8d792dd00020e1c18c8185004e018e36c813f0945009e47c8f4f055a3fa2009ccbf2596004c137822705720054021802704e6000418c80b907da033c5be80ef079e06745b684ed1b3900de597812d1a05004e139800100660e1418c8387197e09bc113823b057200542498039004e110404e80290bd6000496581470172030c1f680cf091e121494d8067006e13c427785050942036c1d08012806f0004031858d0e6203742818bad006e31e457c852518e9019e15391cb0fae1e940338e3b1875019e7a281a72025018e6cd806185ba0a841738c608073110465f80b9057200541f680cf091e00e45be40559be60b22027ca5305d230d201dc2e914d900ce01985f904de08a40008067007619cc397873300aa0a3c0274055857200541f6864d0582085a01dc0cb00ce0004339872f0e6600ec027d2b7235606d42d38494809b00041d882e505ce0b1a01dc5f91a9d00ce019826f044e0894139800100760e2c1c680cb238e14e402691c70a7211041fa83ed2356193402580db009e04e4339801f1aa9013e2188494809b030424a404b874202146ad40458742036a01dc001006609cc1c281f7070e2a4c18c8001238e13c42918a66806700cc05c80d103ea475c96e8001238e09cc18c838709e2186c01bc2e71d45) (q (ReplayFast.packedGroup 6 0x185422e8493019a03bc29e870d01ba1bac3c4400f802636f40008007062e023c0a7800107ba004c6de8a61003e2ae4003804116ae0ebc38586730e921c2418b87530dce09c410982010e0a06b411684930b12086404783b1035200140428f23052e00f2003c0131b7a09bc00f8ab904e6001c00780390002023c1c2804b0065003e10c802b0406004c00087290e5e03dc02382391006003c00c80b703ce06340704047843200ac19f837b0196037201cc75f054e3a0a003c0131b7a09bc10c802b040609cc00f8ab900020ec4047836d070a0e1c9a481a90ce600cc01c80430926033c066813f03fa38b4117818901b616f430a81350846142404d9363092e13840238b89006e40ac17382d7000d00e60098dbd04de09cc1b681c6803f004c55c8dbd0072124c42e801f000218241e88a61011e016c18b828705124a0413880190b8e194c11c8073237a08ba01cc01f0026000403f83d1050d00c606780cd01b5007e0098dbd003e3e8c01c80131b7a098c00f8ab9000200c4249885d14c2023c56491bd250208ba01cc013000236f400f805b006301fc143803100823a12018c36d04e5007e0098dbd000200e40098ab91b7a00c40fe801f00020194047805b04c6004c55c885d250206a43758005042a0304159809905a62d42032cbe31b8a36540f38da10b8e062202dc01f235e004c6de82730002023c1c28027009704fc0d44031802636f4000803100732a4413740318026156c2e3800100ee385c55c823900b6087200fc0131b7a00043269345252e0a2400c83a31a9e19cc2de85fb010e1cbc137827301ba0cfc11c40138026007c1eb8000803f004c018899b0ce6007c06591ab038606d49658031002600041ea836b23de1d2c1a583111061004e018801f00261084965875b0e9a3b8c06540318002004c01c801f00962c7c06591ab006202f40e181ef00ca015c51987190295015e000806f0f021ca402b406587da02e46b181ed00ca4b7201cc01f0096019c01c405787da0b248d58057015501be4508e2918e1019e5db81b5160a46aa01cc0010026007c025806701960b248d5805707ae08dc52188a1007201d451940398002012c1ea801f0002032c8d580bd0026012c03382c9232a00e404f406787da02e46b181f323ae019616581bf001e063406a404b8026108400f8013057200541f6800101724b2c6b182cb0eaa021c007805b03be012c1228179031a3652025c04b02ca0352025c305075d00a602582e105c6286a00fc029000201bc00f88650626056200fc02900de2c7c00980cb0002007c18e8031079234041668129046e16f42e38b270151007e014801f00de2c7c009806523ae290c6ab86d903090196000807f00ce1c640a3802900de2c7c06581ef00260fb406c83cb031a2db42e385cf197a1b2c06e81cd1002074403240d980ce0292069c2e105c63832037c02900de475c00f801301a60e0c37540d38002290c0698075862e4a3c03a82e105c638444d6407580020c5c94780751485034e52180011aae46bc12f804b00ea4a3c04bc319027e009a03ac04b0a4a028a037c02900ce02941ea800080cf0454014403182ea0c5c0e840298026108405c802925ba004c210802903da000403f8031014e4d4c021803f00de46a4033406f802610840f680b907da000470982cd021a0ad2018c2b9002a063404e803080cf004c8ca807f014e00e602184408053004c21080b90052365403f80290072004c21080b90d62000201cc07f00261084014809d057200540f383ed017200040c680db035e3af42e3852a805301d401c80bb005201d401c801f0026108405c80d103ea0ae400a8001076218241668067243e355c8d7806f0dd6097c2a283510632031406b8a3b004d019e8ca84408073004c01c921f003e00a406c80cb1cca108403a809507da00042478799116a1cac398815701b900e6009801f0052036421080b901a207d401c8439199a317a01cc029003e355c8d7825f0026108403a870f012a01a42478799032209840c0402980ea0ae400a8001028e4d4c04b802900e6021c01c4029800201d41e8923f0026108473280cb26a601fc05380410052010c01f8097028e025400f848f088217ac06183ed00024a6c36480dd0e62366c153806704a2094c7a540978002051c03f8013084202e41f680d30efa02ac04b40d38026000473282370b8e354a03ac0d300020f741d18013084202e41f680d110ba07d403a817701961e2406e86c918bd01d600984210172034c06881f5003e036403a9195051e0b3203ac075243e110203ac4211aae46bc12f86cd10ba030c000806d00ea12e4375818506321e440d3802681b3108404a839311621d0c90f93591ca1034e00083dd07460e8413f8013084202e41f680a726a60104021803f01a6033c06d80d906e235ba06cc01308420fb40658e65068a0374249878881a7004c21080b901a60b341478e6481a7004c8d340bb8d7e0dc437640738efa05f2038c371067a1e240fa80da809728241748ac2803f0004025801307da19cc1e883d70842353c304801f0b7a02ec6f9401f80020f446ad80112496007c00c923f00961ca4399854107b61cbc32682b9002a0fb43048df301ba03dc11b834300e61b2403886c3064a17e425b84e90e7503165b48bc08177374c0b640ab81ee08da051ca3d05d2) (ReplayFast.packedGroup 6 0x234000867300de0f24015c05900560b5c56c8adf1596075c2b28663073100c6000800f000a0f2479b82650622046c1ea80411bfa1d249478c450de20f9c1d8843f0ce60354247803126a62df4053813901024b7c2c484f100ce012c02d808b1429019e0338b8d05ae0b6a025cea305ae0b6c025409f8056027c02d835d015e2d643318b54813f2d4416b8066810b023c16b80010762021456e8c2d184e05043594085810a012a047cea3094a1132025c04b15b1021600083d50792149428f851900b2285416b84a515a900ae02c82d71535003e0078385001e31540078385001e07b40008085063a09ac10c802b011e089c05c8103185e4b2a047c00f00020014042831d04d6183400a4085829e003a03dc60d031101ae089820c802b466c0f691d1244e09ac0e28188801f005400285f302ce003a00ac0050c6e0054007800500d646bc0658de304ce1d0c03cc145094601d636e818480d709946f186370195006e58d82e715f1005600286370029005e1328e0b04350056249800f0196378c1138225000a099c1328cbf259602e41f680150476030c00083b1087e033c07d806f002e128c21e848f003601ac03a82e7165e113406b82430ac62aaa03acaff15fa199428f905d221a2b8c79c401b894628c400080cb259609d404680050c320ec412582e70cca006c57b867b0d1a22243f182b70dba147c61d916080df081415380af2701003e00286370352124c037800f0a4a37e2023cd6f07b9005600a82d7008d01be73482e705ae301a033cd03171e31746848121185101665558af115b62cbc0908b3680970d745fa4047802a0b4c4d4403d807a42fc148905c807b0a9c2fa401da35a01fc1e58286802703340704009836e07240684005800200141ea801d00120014009800107ae0dac339928f007a1a1c30f8a61006a21948de804e807b0dac00083c907ce07cc42e8dfd03821d2c5e78a32805f121c02c402597960b44607401d800a004c00e868706fe09c49a4928f0c3e11046e586eb1f52011a00ec00500020f5c33983c900120f9c00981f310ba03445db81c1016e28cc01e8317251e012c118921f003a00bc12e86db004a0b5c5d2402f805e0a5415690be809700246e2800503e60f9c42e890900020f5c3398013079207045198317251e37f43a4831d1a020c4406880b5016e2edc10d827101ea4d240c485c71c0a05ac2208dcb094a012a031ce6d05d20b5c505405994ae0b545fb4047808e066a01ec03d030e3f7201ec295055a435a004c00500023a240098009000a0dac6fe874b1d1a00f4000831100c607cc8a183d500824d4c1f381370e92123c02c4063a3f616f40994059800a00241b58001007a0c441a4929b22860f549a9804103d602041eb8673019601fc32b831d02b24a3c1e48213045a06b434f84411b96129c025c067089900f6002800906d6004c30f8b5f0079002600080090095007e1c5814e801300140f9801f00862edc00483810df600f490f85fd1f52108a01ec005251e00041ea83c907ae004c30f8bf1004a0b5c5d28b9d1741002600281f3176e00041ea83c907ae007c02183e7002619cc47d935316fa029c03d81390926123c21c803d0bfa0c5c6e5827900ce016400482a100ea00041d88063166e2aac0908af080c707742928d0919da018a004c0091715019e339801300020ec416b806f00ce01d68158cc9171901be5678adf15362b5c4558ad080cf07742928c11185a2904610403d800200141ea83c907ae187c01e4059984a037c614401f8002007c025ce890009011e0238e0705aa054a023c2e905ae3ad200fc001000a0f5c000801f0082001471683e70062124c0f983d5176e0c7418b935316fa029c6fe80810e92011c0a78001063a00141ea801302724b7c2c484410a0a13c45d68b9a808f000418b8013008d007e0028013003e187c343401f800a00041eb801e806f0284056401f8ce6007c00281f307ce004c0008493091e033401b803d013602740c68197050e036c0258bc5088200e40198059027e019465e81270b9a10da032cab11585012e0298230807b004c00083b126a608c45e2802505ae2e4c59d8ba1174e2e5c37b81d725b100de03c8004803f187c002400781961e2406e400580262ae4003848f1b7a371442e801f0002298404780051b2a079c1ed81a1016e02d43398a330402084418b821b04e203d45628037183a08b41f48160806f004c00380051b7a000400f83db0ce628cc18b8046800b00040098dbd011e298455c800709262174002836d237a2b24974822e800b00040098dbd011e2ae4003801f006e4ba40d486eb000a01f201bc013157236f400381fd091e124c6e2801f00020ec41a88317070a0e1c1378a330352086433987290e5e1ccc01580f7047200646a38541001e00dc29289f701ae0aca007c2e705ae120c1594007802636f401e800f15720004530808f000e02ec8de8493019e4b1c11740078002003c1ed9353002636f40038213011e00f4138801f0472171c30a86710dda012c6e58fa90352001402dcf23052e4e02025c0131b7a00f4023c1c704e100f60008317000d003e00380410402004c55c8dbd00020c5c13882190056003c04d818d007a06bc018403d802600046de8ab9000e0c5c0078271031a086401581e700a6026c10d848f079e067407181890b8e)))) (q (q (ReplayFast.packedGroup 6 0x146718003000200845b64027800e000c210400f801e0b941708ab6801f000c50882df1411002e00380030d0d001e0028637001e0e140058003000e003c9788a930002024400dc0750e85002e003800f03e2032c0058003000a000465f87190296070c1668267029d003e0038bc3001e000c00081f7002e006c012c743003b025c8d7401b800601d4549401780020c5c00d400f8002000c065800b197e1c640038005001e005c13382cd26520b240e18e350002051c0018005087a024c3cc8d27014a2c5453292bb0e96143c21f8003009a366a00bc003251e01bc0fb400f84ca010401240078196002c0018005000e099c16681b5038602f405f800f07162a4c01d8003018e052c28f810914cd003e007837f000f005c01381ef000e0074002843f000a18d4005826b044e183403491af0e8628cc00180c7029e01ac0c282830dba134c0d6868f1791009e003801d0e86002c03c91ae804b372416440218796029200ec00100063a2400bc00f000600ec54980031f52017a007c0030091001e0008003001600141328007002e032c16681b523de1e0405e82c904ea0c740e880bf0386384c1ea83110792086c07a800f00060074174808e803b287c5038a190952283a00bc3d5023d001e0028001063a002c0658265059a074400181f7001e000c01d8a93000a000418e80cb04ca0b3405e82c918fa02fc0e18e1307da031c020811f002e0c441e783db025e03d45b680070f1206e42e3851f0d9631fc533401580062ae40cd806306ba00bc5e3804e8017000c55c800b071a2c7c0318021002a00840018ab900162c7c031838d003900860018ab900162c7c03180050c660e343b1862d00020084135806f0e320c4c00c8bb9047100860018ab90f0a031c65981cf01021ba42b8875b0cae08fa005c00315720dfc0018ab9000a002c010802384d607bc1f391df244e01ea010c00b01220002005c00b0006018c00a800300c6002c00ec00100370c74007400b80062ae41bf80030336000c55c83e7000a000400d806303de053c8ef9227063a002a00dc003000a000400d826500de1c6403f8039028a00f200dc00315720004135801b0082007200dc00315720004135831d0622016c08d835d005d00568d781450e85003e01880c8801701ec1354003800a000400780030012002c00d8dbc80170f9c52487850dc2009a004c5f319e649d43978e6507ce002a001c0150006003c002885d1b8a002401080b923ae05b406881f5087a01b401f40218006002400a800f000a00046de81f31492034418b86e1016a28cc32881cc802b000c007800519c600840f680d101720052010c005001e338c0658003018610fc21e848f004202e416691d70d3649d404a85dd0bee008c0c891af00d20a9c152825109a638747e44021800a003c001849310ba338c6de81f301a2368451985f70c7210cc62f401583da000c00080d11b4228cc18b831d03a1002e0128cf28007002c00183810029000e00581ed002a001400780011b7a0e241f680cb19c639949658b6d0c1a40140a383a1073e000a005c0050016008400dcb91151d002e0008005001e0054010800b003600ac3048036807f00fc16f82e3172900fe01f80c4806f0fb4965814701c900ae0658ce3259632fc6a9400b9dbe02e41f6800a8037008408a935300423b7c05c8015000a003c8fe8001012a0c2c18c80370dc20dc463682cd1c1602cc3aa808703be029c34f8493008600ac2788d9b054e31cc041801b027e3d1c7a484631e8900fe01f82e7170900fe55b851b177900de05c83ed019639941c992cb067e051c03b807101b900ae5348588804f078c547402582a248ca010c00f1b7a005400291fd011a00041c1831907aa0f241eb8f3719e600cc0108065027e00e2010c2e305a22fec0128c2b15b62d3c61487690cd2176200ac00f000a000400a83e703e637f4524874d19c6008401380b900c20b3465f828d0c1a374c0224027800a003c00a802103e61bec5248ce3188a33cc94791fd0ab600f401c825b029e045c01b4021802a04540028015001e29246718c4519e647f42ad803d0072007e12d814500c9005600a80b907da003c088800500020084005c1e70136063404e801f059a358c043800a8043005405c800f0222033c9a9802125961d3404380cb0d020142010c3ed000a47f4000814700fe040c010860d163a08dc0138073008d009e002800119c635bc14640219ade293a00fc60d00a6008200ac00f1b79004e00291fd0066050401e400f801e0174009400f801e31140f9801523ae004c42e867307ce000418e83c9038228ca00ac013001e0014000831d003e0e2c135860d022a005200fc00100260c640078013007e00040cb81150626001418e808d03e60f9c6fe8c45251e1d9c3a580d504d6014c03d834b0386040c33983c9007a00e40a2802a8027003c009801f07164ba200fc493001e0dfc002800f0de2004c8eb81f3047637f462287670e9619cc42e8dc501a210fc21e80b7016a143c00f8a33004e01a404480f117b2064200fc00504ca0d3400f403181620ab4057401f8ce60f9c00083c907aa0c4410d81c1013e03d400083d5079203c404c802b010a0302009c00f003e003c1bf800f022a003c0f980050002464c018826b0c1a012c04d818d013a004a025c031001e37f43b3928f188a) (ReplayFast.packedGroup 4 0x440018001157207dc00791ab059202f4133822503c21fd438c800a80271ff41e68ab88023000c0028001062e099418e800f0c6e032c164806315724a3c00a807d0002000c7448ab8801f001c17f800480173c8c1488204800f001c005800308420e04008800f000e000c0058421163e006c5214011800a001c005800308422c7c0658687000232fc38c81ef029e052c0e190050599003e016800b801e005c1c1800f002e001c00080050026004400587430006007c01440118f0a0c5c90191ef079200d400881b525164bb200bc0170016001c00180010052290c292801d001e002c0038003251e1d0c06980a2802f001c0058003002e00a2007c019000e003c0058001004a0064003800f0016007e0a291ae8033001c007800b002d004e003839d0016004c00b8a3280270014001800707a600040098001000e002c00c8743235e025c1ce40198016001c00f91ae8027480c1e48d048017001c0018005000247f4010800b00260c6400c8033007204fc01440198002000c00283ed00fe051c07282c1058612b421040138056001c00180010042002c013878523de00a40da83ed003201fc705801305960c4c5dc402b800e000c0008005005247f438c806e8043032c002800723fa000c0008027001632fc38c8029004200e409f80328043)) (q (ReplayFast.packedGroup 2 0x46005800500062ae41c58023005a002e00280070be6000431b80cb001600440098267059201541e68b428027002c00880050c6e032c00791ab036a47bc3c08673000d0046005837f0002000c00380050be6004c31b819b0016004400a87f50dba28da00ac00100063a22009c0131685002e00286370196) (q (ReplayFast.packedGroup 1 0x1a1c2108009001e00341bb90e900ad0036007800b00060004002800700121084343878523de06d470a91aa8017001431b8011001e002c065800d2355) (ReplayFast.packedGroup 0 0x1000a000c00385f30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35106 : (runProg 6 (evenMask 217) (s35106,get4 s35106 0) p35106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h68 h86 h88 h90 h100 h102 h104 h108 h120 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,Z7115,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4724 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1657 u88 88),Z5457,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2594,Z6244,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3799,Z7263,(R u65 Z227 65)⟩,⟨Z1064,(R Z4886 u120 120),Z1064,Z1064⟩,⟨(R Z2001 u40 40),Z5741,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),Z6497,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4088 u102 102),Z7639,(R Z484 u26 26)⟩,⟨(R u90 Z1265 90),Z5010,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2215,Z5868,Z2215,Z2215⟩,⟨(R u127 Z3154 127),(R Z6719 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4448,Z693,Z693⟩,⟨(R u90 Z1432 90),Z5179,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2393,Z6090,Z2393,Z2393⟩,⟨(R u127 Z3294 127),Z6934,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7168,(R u65 Z29 65)⟩,⟨Z940,Z4751,Z940,Z940⟩,⟨(R u100 Z1752 100),Z5501,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2669,Z6302,Z2669,Z2669⟩⟩,⟨⟨(R Z295 u102 102),Z3868,Z7344,(R Z295 u102 102)⟩,⟨(R u22 Z1086 22),(R Z4912 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2110,(R Z5803 u102 102),Z2110,Z2110⟩,⟨Z2966,Z6540,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),(R Z4156 u102 102),(R Z7687 u122 122),(R u15 Z519 15)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5043,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u44 Z2255 44),(R Z5972 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3200,(R Z6777 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z719,Z4528,Z719,Z719⟩,⟨Z1481,Z5218,Z1481,Z1481⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨Z3352,Z6972,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3697,Z7199,(R u65 Z67 65)⟩,⟨Z973,Z4782,Z973,Z973⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5650 u120 120),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u49 Z2712 49),(R Z6346 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3982,Z7434,(R u79 Z346 79)⟩,⟨Z1168,Z4933,Z1168,Z1168⟩,⟨(R u44 Z2140 44),(R Z5825 u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3056 127),Z6596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4232,Z7730,(R u44 Z581 44)⟩,⟨Z1381,Z5065,Z1381,Z1381⟩,⟨Z2345,(R Z6016 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6837 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4612 u102 102) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u22 Z1515 22),Z5264,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2527 113),Z6162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z6998,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3756,Z7238,(R Z139 u68 68)⟩,⟨Z990,Z4847,Z990,Z990⟩,⟨Z1923,(R Z5718 u102 102),Z1923,Z1923⟩,⟨Z2767,(R Z6448 u122 122),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z426 1),(R Z4040 u120 120),Z7570,(R u1 Z426 1)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z4979,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨Z2167,(R Z5850 u120 120),Z2167,Z2167⟩,⟨Z3106,(R Z6672 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z645 79),Z4344,(R Z7768 u122 122),(R u79 Z645 79)⟩,⟨Z1412,(R Z5139 u102 102),Z1412,Z1412⟩,⟨Z2362,Z6052,Z2362,Z2362⟩,⟨(R u127 Z3260 127),Z6902,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4672,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5301,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6200,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,(R Z7036 u122 122),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7125,(R u1 Z12 1)⟩,⟨Z864,Z4734,Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5461 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6254,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,Z7270,(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z4894,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2009 104),(R Z5747 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u24 Z2872 24),Z6510,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z489,Z4100,Z7646,Z489⟩,⟨Z1287,(R Z5025 u102 102),Z1287,Z1287⟩,⟨(R Z2236 u108 108),(R Z5872 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6731 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4470,Z697,Z697⟩,⟨(R u90 Z1436 90),Z5186,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2398 u102 102),Z6095,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R Z3316 u120 120),Z6940,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7177,Z35⟩,⟨Z950,(R Z4765 u120 120),Z950,Z950⟩,⟨Z1784,(R Z5506 u120 120),Z1784,Z1784⟩,⟨(R Z2673 u36 36),Z6310,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3878,Z7360,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4917,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2116,(R Z5807 u102 102),Z2116,Z2116⟩,⟨(R Z2989 u26 26),Z6560,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z4172,Z7695,(R u79 Z543 79)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5048 u120 120),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5984 u68 68),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3212,(R Z6785 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z726 15),(R Z4542 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1495,Z5236,Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6130,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z6981 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3704,Z7216,(R u65 Z71 65)⟩,⟨(R u24 Z977 24),Z4806,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1875,Z5661,Z1875,Z1875⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4000,Z7442,(R u24 Z365 24)⟩,⟨(R Z1177 u88 88),Z4953,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2145,Z5833,Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4242 u120 120),Z7739,(R Z612 u68 68)⟩,⟨Z1389,Z5071,Z1389,Z1389⟩,⟨Z2350,(R Z6024 u68 68),Z2350,Z2350⟩,⟨(R u127 Z3248 127),(R Z6879 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4624,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u90 Z1527 90),(R Z5281 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2531 113),Z6170,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7007,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3761,Z7244,(R Z164 u36 36)⟩,⟨Z1011,Z4853,Z1011,Z1011⟩,⟨Z1932,(R (R Z5722 u102 102) u120 120),Z1932,Z1932⟩,⟨(R u22 Z2773 22),Z6458,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z440 65),Z4053,Z7585,(R u65 Z440 65)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z4989,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5855,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6698 u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,(R Z7807 u122 122),(R u79 Z656 79)⟩,⟨(R Z1420 u26 26),Z5146,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2366,Z6060,Z2366,Z2366⟩,⟨(R u63 Z3265 63),Z6908,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4685,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5308,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6212,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7051,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7133,(R u65 Z20 65)⟩,⟨(R u90 Z904 90),Z4740,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5479 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z256,Z3842,Z7296,Z256⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4900,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨(R u104 Z2065 104),(R Z5751 u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2920 49),Z6524,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z498,Z4116,Z7656,Z498⟩,⟨(R u90 Z1319 90),Z5030,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2241,(R Z5956 u68 68),Z2241,Z2241⟩,⟨Z3183,(R Z6749 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z707,Z4492,Z707,Z707⟩,⟨Z1440,(R Z5191 u120 120),Z1440,Z1440⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6102,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z6945 u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,Z7186,(R u1 Z39 1)⟩,⟨Z964,Z4772,Z964,Z964⟩,⟨(R u100 Z1796 100),Z5596,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2687 100),Z6318,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R Z7397 u122 122),(R u15 Z318 15)⟩,⟨(R u22 Z1094 22),Z4922,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2131,(R (R Z5811 u102 102) u120 120),Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R Z6568 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4184,(R Z7704 u122 122),(R u79 Z551 79)⟩,⟨Z1363,Z5052,Z1363,Z1363⟩,⟨Z2317,(R Z5990 u68 68),Z2317,Z2317⟩,⟨Z3219,(R Z6809 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z742 79),Z4548,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6138,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z6986,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R Z7226 u122 122),(R u1 Z100 1)⟩,⟨(R u24 Z982 24),Z4812,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1893,(R Z5695 u120 120),Z1893,Z1893⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4016 u102 102),Z7465,(R (R Z400 u68 68) u88 88)⟩,⟨(R u24 (R u22 Z1183 22) 24),Z4958,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R u44 Z2149 44),Z5839,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3079 44),(R Z6628 u122 122),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4320,Z7746,(R (R Z616 u68 68) u108 108)⟩,⟨Z1394,Z5100,Z1394,Z1394⟩,⟨Z2354,Z6032,Z2354,Z2354⟩,⟨(R u127 Z3252 127),Z6886,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4644,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u90 Z1533 90),Z5288,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),Z6184,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z7015 u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3765,Z7248,Z194⟩,⟨(R (R Z1021 u68 68) u88 88),Z4857,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1942,Z5730,Z1942,Z1942⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6478,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4064,(R Z7596 u122 122),(R u65 Z450 65)⟩,⟨(R u24 Z1207 24),(R Z4999 u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5859,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3125 63),Z6704,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R Z4360 u120 120),(R Z7842 u122 122),Z669⟩,⟨(R u90 Z1424 90),(R Z5161 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2377,Z6068,Z2377,Z2377⟩,⟨(R u63 Z3269 63),Z6915,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4700 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u24 Z1617 24),Z5312,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2551 49),Z6224,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3574,Z7070,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7150,(R u65 Z24 65)⟩,⟨Z917,Z4747,Z917,Z917⟩,⟨(R Z1734 u36 36),Z5494,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2647,Z6288,Z2647,Z2647⟩⟩,⟨⟨(R u22 Z267 22),Z3849,Z7332,(R u22 Z267 22)⟩,⟨(R u22 Z1081 22),Z4904,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2084,(R Z5797 u102 102),Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6528,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4140,Z7674,(R u90 Z504 90)⟩,⟨(R u90 Z1326 90),Z5038,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2248 44),(R Z5964 u68 68),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3195,(R Z6761 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z715,Z4508,Z715,Z715⟩,⟨Z1468,Z5214,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6110,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,Z6968,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,Z7192,(R u1 Z43 1)⟩,⟨Z969,Z4777,Z969,Z969⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5607,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2695 u120 120),Z6338,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),Z3886,Z7424,(R u79 Z334 79)⟩,⟨Z1129,(R Z4928 u102 102),Z1129,Z1129⟩,⟨Z2136,(R (R Z5815 u102 102) u120 120),Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6586,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,Z4210,Z7721,Z562⟩,⟨Z1369,Z5056,Z1369,Z1369⟩,⟨Z2330,(R Z6000 u68 68),Z2330,Z2330⟩,⟨(R Z3226 u122 122),(R Z6827 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4596 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u22 Z1508 22),(R Z5259 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2521 49),Z6154,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3434,Z6992,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,Z7230,(R u65 Z127 65)⟩,⟨Z986,Z4836,Z986,Z986⟩,⟨(R Z1918 u102 102),Z5703,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,Z6438,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R Z7488 u122 122),(R u1 Z414 1)⟩,⟨(R u24 Z1190 24),Z4962,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2153,Z5845,Z2153,Z2153⟩,⟨(R u44 Z3085 44),Z6664,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4334 u102 102),(R Z7758 u122 122),(R u15 Z620 15)⟩,⟨Z1402,Z5126,Z1402,Z1402⟩,⟨Z2358,Z6040,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6898,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4660,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1542,(R Z5295 u120 120),Z1542,Z1542⟩,⟨(R u113 Z2539 113),Z6192,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3496,Z7032,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3774,Z7254,(R u1 Z213 1)⟩,⟨(R u22 Z1031 22),Z4879,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z1950 u40 40),Z5736,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2806,(R Z6490 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z472,Z4079,Z7630,Z472⟩,⟨(R Z1259 u26 26),Z5005,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2193 44),Z5864,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3140 63),(R Z6712 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4368,Z688,Z688⟩,⟨Z1428,Z5166,Z1428,Z1428⟩,⟨Z2384,Z6078,Z2384,Z2384⟩,⟨(R u63 Z3273 63),Z6921,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4712 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),Z5443,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2573 113),(R Z6230 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7116,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4728 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6246,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z7264 u122 122),(R u65 Z232 65)⟩,⟨Z1065,Z4890,Z1065,Z1065⟩,⟨(R Z2002 u40 40),Z5743,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z6498,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4092,Z7640,(R Z485 u26 26)⟩,⟨(R u90 Z1267 90),Z5011,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2229,(R Z5869 u120 120),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z6720 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4456,Z694,Z694⟩,⟨(R u90 Z1433 90),Z5183,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2395 u102 102),Z6092,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3296 127),Z6935,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7170,(R u65 Z30 65)⟩,⟨Z941,Z4753,Z941,Z941⟩,⟨(R Z1763 u102 102),Z5502,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2670 u36 36),Z6306,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3873,Z7350,(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4913,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2112,(R (R Z5804 u102 102) u120 120),Z2112,Z2112⟩,⟨Z2977,Z6546,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z524 15),Z4160,Z7688,(R u15 Z524 15)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5044 u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2258 44),(R Z5978 u68 68),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3201,(R Z6781 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z720,Z4536,Z720,Z720⟩,⟨Z1482,(R Z5219 u120 120),Z1482,Z1482⟩,⟨(R Z2478 u40 40),Z6124,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3355,Z6974,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,Z7200,(R u65 Z68 65)⟩,⟨Z974,Z4783,Z974,Z974⟩,⟨Z1871,(R Z5651 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R Z6348 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z353,Z3984,Z7435,Z353⟩,⟨Z1171,(R Z4934 u120 120),Z1171,Z1171⟩,⟨Z2141,Z5826,Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6598 u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u44 Z583 44),Z4237,(R Z7731 u122 122),(R u44 Z583 44)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨Z2347,(R Z6018 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R (R Z6838 u68 68) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4616 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1516,(R Z5265 u120 120),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6164,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z6999,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z7239,Z158⟩,⟨Z998,(R Z4850 u102 102),Z998,Z998⟩,⟨Z1929,(R Z5719 u102 102),Z1929,Z1929⟩,⟨(R u22 Z2768 22),Z6450,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z429,Z4044,Z7572,Z429⟩,⟨(R u24 (R u22 Z1195 22) 24),Z4980,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2169,Z5852,Z2169,Z2169⟩,⟨Z3115,Z6690,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),Z4346,Z7774,(R u79 Z646 79)⟩,⟨Z1413,Z5142,Z1413,Z1413⟩,⟨Z2363,Z6054,Z2363,Z2363⟩,⟨(R u127 Z3261 127),Z6905,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4676,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5303,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6202,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,Z7038,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7126,(R u1 Z15 1)⟩,⟨(R u22 Z876 22),Z4736,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5462,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z244,Z3829,Z7288,Z244⟩,⟨(R Z1072 u86 86),(R Z4895 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,Z5748,Z2029,Z2029⟩,⟨(R u24 Z2877 24),Z6512,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u90 Z491 90),Z4104,Z7648,(R u90 Z491 90)⟩,⟨(R u90 Z1315 90),(R (R Z5026 u102 102) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2237 u108 108),(R Z5874 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6737 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4472,Z702,Z702⟩,⟨Z1437,(R Z5187 u120 120),Z1437,Z1437⟩,⟨(R Z2399 u102 102),Z6096,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7178,(R u1 Z36 1)⟩,⟨Z951,Z4766,Z951,Z951⟩,⟨(R Z1787 u36 36),(R Z5507 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2681 100),Z6312,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3879,Z7368,(R u15 Z308 15)⟩,⟨(R u24 (R u22 Z1091 22) 24),(R Z4918 u120 120),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2121,(R (R Z5808 u102 102) u120 120),Z2121,Z2121⟩,⟨(R Z2990 u26 26),Z6562,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),Z4176,(R Z7696 u122 122),(R u79 Z544 79)⟩,⟨Z1341,Z5049,Z1341,Z1341⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5986 u68 68),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3213,(R Z6789 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),(R Z4544 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1496,Z5243,Z1496,Z1496⟩,⟨(R u49 Z2510 49),Z6132,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3403,Z6982,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3706,Z7217,Z88⟩,⟨Z978,Z4809,Z978,Z978⟩,⟨Z1879,(R Z5678 u102 102),Z1879,Z1879⟩,⟨(R u113 Z2732 113),Z6412,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4004,(R Z7443 u122 122),(R Z375 u40 40)⟩,⟨(R Z1179 u88 88),Z4954,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z5835 u120 120),Z2146,Z2146⟩,⟨Z3068,Z6620,Z3068,Z3068⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4244 u120 120),(R Z7740 u122 122),(R (R Z613 u68 68) u108 108)⟩,⟨Z1390,Z5072,Z1390,Z1390⟩,⟨Z2351,(R (R Z6026 u68 68) u122 122),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z6881 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4628,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1529,(R (R Z5282 u102 102) u120 120),Z1529,Z1529⟩,⟨(R u113 Z2532 113),Z6172,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z7010,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3762,Z7245,(R Z165 u36 36)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4854,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1933,(R Z5723 u102 102),Z1933,Z1933⟩,⟨Z2774,Z6460,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z4055,Z7586,(R u65 Z441 65)⟩,⟨(R u24 Z1200 24),Z4991,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2184 u108 108),Z5856,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6700 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4354,Z7813,(R u79 Z657 79)⟩,⟨(R u90 Z1421 90),(R Z5158 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2367,Z6062,Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z6909,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4688,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5309,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),Z6218,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3560,Z7057,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7135,(R u65 Z21 65)⟩,⟨(R u90 Z905 90),(R Z4742 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5486,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6282,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3843,Z7305,(R u22 Z261 22)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R Z4901 u120 120),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5752,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u49 Z2921 49),Z6525,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z499 90),Z4120,Z7658,(R u90 Z499 90)⟩,⟨(R u90 Z1320 90),Z5032,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2243 44),(R Z5958 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3184,(R Z6752 u68 68),Z3184,Z3184⟩⟩,⟨⟨Z708,Z4500,Z708,Z708⟩,⟨Z1445,Z5210,Z1445,Z1445⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6104,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,Z6959,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3675,Z7189,(R u1 Z40 1)⟩,⟨Z965,Z4773,Z965,Z965⟩,⟨(R u100 Z1799 100),Z5604,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2688,Z6320,Z2688,Z2688⟩⟩,⟨⟨(R u15 Z320 15),Z3883,Z7420,(R u15 Z320 15)⟩,⟨(R u22 Z1095 22),Z4924,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2133,(R Z5812 u102 102),Z2133,Z2133⟩,⟨(R u63 Z3031 63),Z6572,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4188,Z7706,(R u79 Z555 79)⟩,⟨Z1364,Z5053,Z1364,Z1364⟩,⟨Z2318,(R Z5992 u68 68),Z2318,Z2318⟩,⟨Z3223,(R Z6812 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z743 79),Z4550,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u22 Z1502 22),Z5254,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z6989,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3730,Z7227,(R u1 Z101 1)⟩,⟨(R u24 Z983 24),Z4827,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1896,Z5700,Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6428,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z4020,Z7466,Z406⟩,⟨(R u24 (R u22 Z1184 22) 24),Z4959,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R u44 Z2150 44),(R Z5840 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3080,Z6658,Z3080,Z3080⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4322,(R Z7747 u122 122),(R (R Z617 u68 68) u108 108)⟩,⟨Z1399,Z5116,Z1399,Z1399⟩,⟨Z2355,Z6034,Z2355,Z2355⟩,⟨(R u127 Z3253 127),Z6889,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4648,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1536,(R Z5289 u120 120),Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z6186,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z7025,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3767,Z7249,(R u1 Z200 1)⟩,⟨(R (R Z1022 u68 68) u88 88),Z4858,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1943,Z5732,Z1943,Z1943⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6480,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4072,(R Z7604 u122 122),(R u65 Z452 65)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z2189,(R Z5860 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z6706 u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,Z4362,(R Z7851 u122 122),Z671⟩,⟨Z1425,(R (R Z5162 u102 102) u120 120),Z1425,Z1425⟩,⟨Z2378,Z6069,Z2378,Z2378⟩,⟨(R u63 Z3270 63),(R Z6916 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4704,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1629,Z5432,Z1629,Z1629⟩,⟨(R u113 Z2568 113),Z6225,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3575,Z7071,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7159,(R u65 Z25 65)⟩,⟨Z925,(R Z4748 u120 120),Z925,Z925⟩,⟨(R Z1735 u36 36),Z5495,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2652,(R Z6290 u122 122),Z2652,Z2652⟩⟩,⟨⟨Z275,Z3854,Z7341,Z275⟩,⟨(R u22 Z1082 22),Z4906,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2087,(R Z5798 u102 102),Z2087,Z2087⟩,⟨(R u113 Z2955 113),(R Z6530 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z507,Z4144,(R Z7677 u122 122),Z507⟩,⟨(R u90 Z1328 90),(R Z5039 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2249 44),(R Z5966 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3196,(R Z6762 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z716,(R Z4518 u102 102),Z716,Z716⟩,⟨Z1470,Z5215,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6112,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7193,(R u1 Z44 1)⟩,⟨Z970,Z4779,Z970,Z970⟩,⟨(R u100 Z1847 100),(R Z5619 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2700,Z6340,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z335 79),Z3915,Z7426,(R u79 Z335 79)⟩,⟨(R u24 Z1130 24),Z4929,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u44 Z2137 44),(R Z5816 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,Z4212,(R Z7722 u122 122),Z565⟩,⟨Z1370,Z5058,Z1370,Z1370⟩,⟨Z2342,(R Z6006 u68 68),Z2342,Z2342⟩,⟨Z3227,(R Z6829 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z747 79),(R Z4600 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u22 Z1509 22),Z5260,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z6993,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7235,(R u65 Z128 65)⟩,⟨(R u24 Z987 24),Z4838,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1919 u102 102),Z5704,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2755,Z6440,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z4034,Z7567,(R u1 Z415 1)⟩,⟨(R u24 Z1191 24),(R Z4963 u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2154,Z5846,Z2154,Z2154⟩,⟨Z3086,Z6668,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),(R Z4336 u102 102),Z7764,(R u15 Z621 15)⟩,⟨Z1403,(R Z5135 u120 120),Z1403,Z1403⟩,⟨Z2359,Z6042,Z2359,Z2359⟩,⟨(R u127 Z3257 127),Z6899,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4664 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u90 Z1545 90),Z5296,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2540 113),Z6194,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z7033 u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3793,Z7255,(R u65 Z221 65)⟩,⟨(R u22 Z1032 22),(R Z4880 u120 120),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6492 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z481,Z4080,Z7633,Z481⟩,⟨(R Z1260 u26 26),Z5006,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2197 44),Z5865,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3151 127),(R Z6713 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4428,Z689,Z689⟩,⟨Z1429,Z5174,Z1429,Z1429⟩,⟨Z2386,Z6080,Z2386,Z2386⟩,⟨(R u63 Z3274 63),Z6929,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4716,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),(R Z5451 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2574 113),(R Z6232 u122 122),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3585,Z7107,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7117 u122 122),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4732,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6248,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,Z7266,(R u65 Z237 65)⟩,⟨Z1069,(R Z4891 u120 120),Z1069,Z1069⟩,⟨(R u104 Z2004 104),(R Z5744 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),Z6500,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z486,Z4096,Z7641,Z486⟩,⟨(R u90 Z1268 90),(R Z5023 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2230,(R Z5870 u120 120),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R Z6729 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4460 u120 120),Z695,Z695⟩,⟨(R u90 Z1434 90),(R Z5184 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2396 u102 102),Z6093,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3297 127),Z6936,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7172 u122 122),(R u65 Z32 65)⟩,⟨Z948,Z4757,Z948,Z948⟩,⟨Z1765,(R Z5503 u120 120),Z1765,Z1765⟩,⟨(R Z2671 u36 36),Z6307,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3874,Z7351,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4915,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2113,(R Z5805 u102 102),Z2113,Z2113⟩,⟨Z2986,Z6548,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z4164,Z7691,(R u15 Z531 15)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5045,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2261 44),(R Z5980 u68 68),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3203,(R Z6782 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z722,Z4538,Z722,Z722⟩,⟨Z1490,Z5220,Z1490,Z1490⟩,⟨(R u104 Z2494 104),Z6126,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3701,(R Z7201 u122 122),(R u65 Z69 65)⟩,⟨(R u24 Z975 24),Z4800,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1873,Z5659,Z1873,Z1873⟩,⟨(R u49 Z2719 49),Z6402,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3990,Z7436,(R u24 Z356 24)⟩,⟨Z1174,Z4935,Z1174,Z1174⟩,⟨Z2142,Z5830,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6600 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4239,(R Z7732 u122 122),(R u44 Z585 44)⟩,⟨Z1387,Z5069,Z1387,Z1387⟩,⟨Z2348,(R Z6020 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z6846 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4617 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u22 Z1520 22),Z5266,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2529 113),(R Z6166 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7000 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3759,Z7240,Z162⟩,⟨Z1000,Z4851,Z1000,Z1000⟩,⟨Z1930,(R Z5720 u102 102),Z1930,Z1930⟩,⟨(R u22 Z2769 22),Z6454,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z7577 u122 122),(R u65 Z434 65)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z4982 u102 102),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2171,Z5853,Z2171,Z2171⟩,⟨(R (R Z3118 u108 108) u122 122),Z6692,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4348,Z7783,(R u79 Z647 79)⟩,⟨Z1414,Z5144,Z1414,Z1414⟩,⟨Z2364,Z6056,Z2364,Z2364⟩,⟨(R u127 Z3263 127),Z6906,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4680,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5304 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2545 49),Z6204,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3533,Z7041,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7127 u122 122),(R u1 Z18 1)⟩,⟨(R u22 Z877 22),Z4738,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5463,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6264,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3830,Z7290,Z247⟩,⟨(R Z1074 u86 86),(R Z4898 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5749,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2880 u40 40),Z6520,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z496,Z4108,Z7650,Z496⟩,⟨(R u90 Z1316 90),(R Z5027 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2238 u108 108),Z5886,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R Z6746 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z705,(R Z4480 u102 102),Z705,Z705⟩,⟨Z1438,Z5188,Z1438,Z1438⟩,⟨(R Z2400 u102 102),(R Z6098 u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3318,Z6943,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7179,(R u1 Z37 1)⟩,⟨Z952,Z4769,Z952,Z952⟩,⟨(R Z1788 u36 36),Z5508,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2682,Z6314,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R Z7387 u122 122),(R u15 Z309 15)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4919,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2125,(R Z5809 u102 102),Z2125,Z2125⟩,⟨(R Z2991 u26 26),Z6564,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4178 u120 120),Z7697,(R u79 Z545 79)⟩,⟨Z1343,Z5050,Z1343,Z1343⟩,⟨Z2295,(R Z5987 u68 68),Z2295,Z2295⟩,⟨Z3217,(R Z6791 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z732 15),Z4545,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1497,(R Z5244 u120 120),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z6134,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,Z6983,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7218,(R u1 Z91 1)⟩,⟨Z980,(R Z4810 u120 120),Z980,Z980⟩,⟨Z1880,(R Z5679 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4006,Z7451,(R u104 Z383 104)⟩,⟨(R Z1180 u88 88),Z4955,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2147 44),Z5837,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,Z6622,Z3071,Z3071⟩⟩,⟨⟨(R Z614 u108 108),Z4248,Z7742,(R Z614 u108 108)⟩,⟨Z1392,Z5091,Z1392,Z1392⟩,⟨Z2352,(R (R Z6028 u68 68) u122 122),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4636,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1530,(R Z5283 u102 102),Z1530,Z1530⟩,⟨(R u113 Z2533 113),Z6174,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7012,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3763,Z7246,(R Z166 u36 36)⟩,⟨(R Z1018 u88 88),Z4855,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1934,Z5728,Z1934,Z1934⟩,⟨(R (R Z2800 u102 102) u120 120),Z6470,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4056,Z7588,(R u65 Z446 65)⟩,⟨(R u24 Z1201 24),(R Z4993 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5857 u120 120),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3122 u108 108),Z6701,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R Z7817 u122 122),(R u79 Z658 79)⟩,⟨(R u90 Z1422 90),(R Z5159 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2368,Z6064,Z2368,Z2368⟩,⟨(R u63 Z3267 63),Z6911,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z789 79),Z4692,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5310 u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6220,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3561,Z7058,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7136 u122 122),(R u65 Z22 65)⟩,⟨(R u90 Z910 90),Z4744,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1712,(R Z5491 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6284,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3847,Z7321,Z262⟩,⟨(R u24 (R u22 Z1079 22) 24),(R Z4902 u120 120),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z5790 u102 102),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u49 Z2930 49),Z6526,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z500,Z4124,Z7665,Z500⟩,⟨(R u90 Z1322 90),Z5034,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2245 44),(R Z5960 u68 68),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3190,(R Z6753 u68 68),Z3190,Z3190⟩⟩,⟨⟨Z711,(R Z4502 u120 120),Z711,Z711⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6106,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z6960,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,Z7190,(R u1 Z41 1)⟩,⟨Z966,(R Z4775 u102 102),Z966,Z966⟩,⟨(R u100 Z1800 100),(R Z5605 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2689 100),Z6326,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3884,Z7421,(R u79 Z328 79)⟩,⟨(R u22 Z1096 22),Z4925,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2134,(R Z5813 u102 102),Z2134,Z2134⟩,⟨(R u63 Z3036 63),Z6578,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4194,Z7709,(R u79 Z556 79)⟩,⟨Z1366,(R Z5054 u120 120),Z1366,Z1366⟩,⟨Z2319,(R Z5994 u68 68),Z2319,Z2319⟩,⟨(R Z3224 u122 122),(R Z6818 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z744 79),Z4552,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1503,(R Z5255 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z6146,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,Z6990,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7228,(R u1 Z104 1)⟩,⟨Z984,Z4834,Z984,Z984⟩,⟨Z1897,Z5701,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6434,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4024,Z7484,(R u1 Z408 1)⟩,⟨(R u24 (R u22 Z1185 22) 24),Z4960,(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨(R u44 Z2151 44),Z5841,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3082,Z6660,Z3082,Z3082⟩⟩,⟨⟨Z618,Z4326,Z7755,Z618⟩,⟨Z1400,(R Z5124 u120 120),Z1400,Z1400⟩,⟨Z2356,Z6036,Z2356,Z2356⟩,⟨(R u127 Z3254 127),Z6890,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4652,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u90 Z1538 90),Z5292,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2537 113),Z6188,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z7026 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3769,Z7251,(R u1 Z201 1)⟩,⟨Z1023,(R (R Z4873 u102 102) u120 120),Z1023,Z1023⟩,⟨Z1944,Z5734,Z1944,Z1944⟩,⟨(R (R Z2804 u86 86) u102 102),Z6482,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z455,Z4076,(R Z7611 u122 122),Z455⟩,⟨Z1247,(R Z5003 u102 102),Z1247,Z1247⟩,⟨(R u44 Z2191 44),Z5862,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),(R Z6708 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,Z4364,(R Z7852 u122 122),Z676⟩,⟨Z1426,(R Z5163 u102 102),Z1426,Z1426⟩,⟨Z2380,Z6070,Z2380,Z2380⟩,⟨(R u63 Z3271 63),Z6917,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4708,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1644,Z5439,Z1644,Z1644⟩,⟨(R u113 Z2570 113),Z6226,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3577,Z7078,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z7161,(R u65 Z27 65)⟩,⟨Z926,Z4749,Z926,Z926⟩,⟨(R Z1736 u36 36),Z5497,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,(R Z6292 u122 122),Z2665,Z2665⟩⟩,⟨⟨Z284,Z3861,(R Z7342 u122 122),Z284⟩,⟨(R u22 Z1083 22),Z4908,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2107,(R Z5801 u102 102),Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6532 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4146,(R Z7684 u122 122),Z512⟩,⟨(R u90 Z1331 90),Z5040,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2252 44),(R Z5968 u68 68),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3197,(R Z6768 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z717,(R Z4520 u102 102),Z717,Z717⟩,⟨Z1471,Z5216,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6118,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R Z6970 u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,Z7194,(R u1 Z45 1)⟩,⟨(R u24 Z971 24),Z4780,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5622 u102 102) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2706 49),Z6342,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3976,Z7430,(R u79 Z340 79)⟩,⟨(R u24 Z1135 24),Z4930,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u44 Z2138 44),Z5821,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3050 127),Z6590,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z579,(R Z4220 u102 102),Z7727,Z579⟩,⟨Z1375,Z5061,Z1375,Z1375⟩,⟨Z2343,(R Z6008 u68 68),Z2343,Z2343⟩,⟨(R Z3228 u122 122),(R Z6830 u68 68),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4604 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,Z5262,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6158,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z6995,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,Z7236,(R u65 Z129 65)⟩,⟨(R u24 Z988 24),Z4845,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1920 u102 102),(R Z5705 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2757 22),Z6442,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u1 Z421 1),Z4036,Z7568,(R u1 Z421 1)⟩,⟨(R u24 Z1192 24),Z4964,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2155,(R Z5847 u120 120),Z2155,Z2155⟩,⟨(R u44 Z3087 44),(R Z6669 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4340,(R Z7765 u122 122),(R u15 Z622 15)⟩,⟨Z1404,Z5136,Z1404,Z1404⟩,⟨Z2360,Z6044,Z2360,Z2360⟩,⟨(R u127 Z3258 127),(R Z6900 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4665,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1550 u86 86),Z5299,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,Z6196,Z2541,Z2541⟩,⟨Z3500,Z7034,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3794,Z7257,(R u65 Z225 65)⟩,⟨Z1037,Z4883,Z1037,Z1037⟩,⟨Z1990,Z5739,Z1990,Z1990⟩,⟨(R u63 Z2815 63),Z6494,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4085 u102 102),Z7634,(R Z482 u26 26)⟩,⟨(R u90 Z1262 90),Z5008,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2198 44),(R Z5866 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3152 127),(R Z6714 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4436 u102 102),Z690,Z690⟩,⟨Z1430,(R Z5175 u120 120),Z1430,Z1430⟩,⟨Z2387,Z6086,Z2387,Z2387⟩,⟨(R u127 Z3291 127),Z6930,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4720,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1655,(R Z5455 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2577 113),Z6234,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3587,Z7108,Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3603,Z7118,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4733,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6250,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,Z7268,(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z4892,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2006 104),Z5745,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2855 u120 120),Z6504,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u90 Z488 90),Z4098,Z7644,(R u90 Z488 90)⟩,⟨Z1273,(R Z5024 u102 102),Z1273,Z1273⟩,⟨Z2235,Z5871,Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R (R Z6730 u68 68) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4464,Z696,Z696⟩,⟨(R u90 Z1435 90),Z5185,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2397,Z6094,Z2397,Z2397⟩,⟨(R u127 Z3300 127),Z6937,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7173,(R u65 Z34 65)⟩,⟨Z949,Z4764,Z949,Z949⟩,⟨Z1783,Z5504,Z1783,Z1783⟩,⟨(R Z2672 u36 36),Z6308,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3875,(R Z7352 u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4916,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2115,(R Z5806 u102 102),Z2115,Z2115⟩,⟨(R Z2987 u26 26),Z6556,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z4168,Z7694,(R u79 Z539 79)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5047,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5982 u68 68),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3211,(R Z6783 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z723,Z4540,Z723,Z723⟩,⟨Z1494,Z5221,Z1494,Z1494⟩,⟨(R Z2503 u108 108),Z6128,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,Z7215,(R u65 Z70 65)⟩,⟨(R u24 Z976 24),Z4802,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1874,(R Z5660 u120 120),Z1874,Z1874⟩,⟨(R u113 Z2727 113),Z6404,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3992,Z7441,(R u24 Z359 24)⟩,⟨(R Z1176 u88 88),Z4936,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2144,(R Z5832 u120 120),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6606,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,Z4240,Z7733,Z586⟩,⟨Z1388,(R Z5070 u120 120),Z1388,Z1388⟩,⟨Z2349,(R Z6022 u68 68),Z2349,Z2349⟩,⟨(R u63 Z3247 63),(R Z6861 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4620 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1523 u26 26),Z5267,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6168 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7001,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3760,Z7242,(R Z163 u36 36)⟩,⟨Z1005,Z4852,Z1005,Z1005⟩,⟨Z1931,(R Z5721 u102 102),Z1931,Z1931⟩,⟨(R u22 Z2772 22),Z6456,(R u22 Z2772 22),(R u22 Z2772 22)⟩⟩,⟨⟨(R u65 Z437 65),Z4052,Z7579,(R u65 Z437 65)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z4988 u120 120),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2180,(R Z5854 u120 120),Z2180,Z2180⟩,⟨(R Z3119 u122 122),Z6696,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4350,Z7806,(R u79 Z648 79)⟩,⟨(R Z1415 u26 26),(R Z5145 u120 120),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2365,Z6058,Z2365,Z2365⟩,⟨Z3264,Z6907,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z786 79),(R Z4684 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5307 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6210,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3550,Z7042,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7131,(R u65 Z19 65)⟩,⟨(R Z888 u26 26),Z4739,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5478 u102 102) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z251,Z3831,(R Z7292 u122 122),Z251⟩,⟨Z1075,Z4899,Z1075,Z1075⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5750 u120 120),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2912,Z6522,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z497 90),(R Z4112 u120 120),(R Z7651 u122 122),(R u90 Z497 90)⟩,⟨(R u90 Z1317 90),(R Z5028 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2240 u108 108),(R Z5954 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z6748 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z706,Z4488,Z706,Z706⟩,⟨Z1439,(R Z5190 u120 120),Z1439,Z1439⟩,⟨Z2401,(R Z6100 u122 122),Z2401,Z2401⟩,⟨Z3319,Z6944,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3671,Z7185,(R u1 Z38 1)⟩,⟨Z960,Z4771,Z960,Z960⟩,⟨(R Z1789 u36 36),Z5587,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),Z6316,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,Z7395,(R u15 Z315 15)⟩,⟨(R u22 Z1093 22),Z4920,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2130,(R Z5810 u102 102),Z2130,Z2130⟩,⟨Z3018,(R Z6566 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R Z4180 u120 120),Z7703,(R u79 Z550 79)⟩,⟨Z1356,(R Z5051 u120 120),Z1356,Z1356⟩,⟨Z2300,(R Z5988 u68 68),Z2300,Z2300⟩,⟨Z3218,(R Z6807 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),Z4547,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1499,Z5245,Z1499,Z1499⟩,⟨(R u49 Z2512 49),Z6136,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3413,Z6984,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7221,(R u1 Z92 1)⟩,⟨(R u24 Z981 24),Z4811,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1885,Z5694,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6416,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4008,Z7459,(R u104 Z394 104)⟩,⟨Z1181,(R Z4957 u102 102),Z1181,Z1181⟩,⟨(R u44 Z2148 44),Z5838,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3075,Z6624,Z3075,Z3075⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4318,Z7744,(R (R Z615 u68 68) u108 108)⟩,⟨Z1393,(R Z5099 u120 120),Z1393,Z1393⟩,⟨Z2353,Z6030,Z2353,Z2353⟩,⟨(R u127 Z3251 127),Z6884,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R Z4640 u120 120),Z758,Z758⟩,⟨(R u90 Z1532 90),(R Z5284 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),Z6182,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,Z7014,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3764,(R Z7247 u122 122),(R Z167 u36 36)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4856 u120 120),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1941,(R Z5729 u120 120),Z1941,Z1941⟩,⟨(R (R Z2801 u86 86) u120 120),Z6472,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4062,Z7591,(R u65 Z447 65)⟩,⟨(R u24 Z1202 24),Z4996,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5858,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6703,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4358 u120 120),(R Z7839 u122 122),(R u79 Z660 79)⟩,⟨(R u90 Z1423 90),(R Z5160 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2375,Z6066,Z2375,Z2375⟩,⟨(R u63 Z3268 63),Z6914,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z790 79),Z4696,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1606,(R Z5311 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2550 49),Z6222,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,Z7066,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7146,(R u65 Z23 65)⟩,⟨(R Z913 u86 86),Z4745,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1733 u36 36),Z5492,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2636 113),Z6286,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3848,(R Z7331 u122 122),(R u22 Z263 22)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4903,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2083,(R Z5796 u102 102),Z2083,Z2083⟩,⟨(R u49 Z2932 49),Z6527,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z501 90),Z4130,(R Z7666 u122 122),(R u90 Z501 90)⟩,⟨(R u90 Z1325 90),Z5036,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2246 44),(R Z5962 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3194,(R Z6760 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z714,(R Z4504 u120 120),Z714,Z714⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6108,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z6961,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7191,(R u1 Z42 1)⟩,⟨Z967,Z4776,Z967,Z967⟩,⟨Z1817,Z5606,Z1817,Z1817⟩,⟨(R u100 Z2693 100),Z6336,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3885,Z7423,(R u79 Z331 79)⟩,⟨(R u22 Z1101 22),Z4926,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2135,(R (R Z5814 u102 102) u120 120),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4204,Z7710,(R u79 Z557 79)⟩,⟨Z1367,(R Z5055 u120 120),Z1367,Z1367⟩,⟨Z2326,(R Z5996 u68 68),Z2326,Z2326⟩,⟨(R Z3225 u122 122),(R Z6826 u68 68),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4592 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1504,Z5256,Z1504,Z1504⟩,⟨(R u49 Z2520 49),Z6148,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3433,(R Z6991 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7229,(R u65 Z126 65)⟩,⟨Z985,(R Z4835 u120 120),Z985,Z985⟩,⟨Z1917,(R Z5702 u120 120),Z1917,Z1917⟩,⟨Z2750,Z6436,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z411 1),Z4028,Z7486,(R u1 Z411 1)⟩,⟨(R u24 (R u22 Z1186 22) 24),Z4961,(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u44 Z2152 44),Z5843,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3083 44),Z6662,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4328,Z7757,(R u15 Z619 15)⟩,⟨Z1401,Z5125,Z1401,Z1401⟩,⟨Z2357,Z6038,Z2357,Z2357⟩,⟨(R u127 Z3255 127),Z6893,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4656,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u90 Z1539 90),Z5294,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2538 113),Z6190,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,Z7031,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3773,Z7253,(R u1 Z206 1)⟩,⟨(R u22 Z1025 22),(R Z4874 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1948 u40 40),(R Z5735 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6488,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z459,Z4077,(R Z7622 u122 122),Z459⟩,⟨Z1248,Z5004,Z1248,Z1248⟩,⟨(R u44 Z2192 44),(R Z5863 u120 120),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3128 63),(R Z6710 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z679,Z4366,Z679,Z679⟩,⟨Z1427,(R Z5164 u102 102),Z1427,Z1427⟩,⟨Z2381,Z6072,Z2381,Z2381⟩,⟨(R u63 Z3272 63),Z6920,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4710 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1645,(R Z5440 u120 120),Z1645,Z1645⟩,⟨(R u113 Z2571 113),Z6227,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3578,Z7080,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7162 u122 122),(R u65 Z28 65)⟩,⟨Z938,Z4750,Z938,Z938⟩,⟨Z1737,(R Z5500 u120 120),Z1737,Z1737⟩,⟨(R Z2668 u36 36),Z6298,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3866,Z7343,(R Z294 u86 86)⟩,⟨(R u22 Z1085 22),Z4910,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2108,(R Z5802 u102 102),Z2108,Z2108⟩,⟨(R Z2961 u122 122),Z6536,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z518 15),Z4148,Z7685,(R u15 Z518 15)⟩,⟨(R u90 Z1335 90),Z5042,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2254 44),(R Z5970 u68 68),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3199,(R Z6776 u68 68),Z3199,Z3199⟩⟩,⟨⟨Z718,Z4524,Z718,Z718⟩,⟨Z1478,Z5217,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,Z7196,(R u65 Z66 65)⟩,⟨Z972,(R Z4781 u120 120),Z972,Z972⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5647 u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u49 Z2707 49),Z6344,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3980,Z7432,(R u79 Z343 79)⟩,⟨Z1167,Z4931,Z1167,Z1167⟩,⟨(R u44 Z2139 44),Z5824,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3051 127),Z6592,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4228,Z7728,(R u44 Z580 44)⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨Z2344,(R Z6014 u68 68),Z2344,Z2344⟩,⟨(R Z3229 u122 122),(R Z6836 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4608 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u22 Z1514 22),Z5263,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2526 113),Z6160,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,Z6997,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7237 u122 122),(R u65 Z130 65)⟩,⟨(R u24 Z989 24),(R Z4846 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1922 u102 102),(R Z5706 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u22 Z2762 22),(R Z6446 u122 122),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4038 u120 120),Z7569,(R u1 Z424 1)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z4965,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨Z2156,Z5848,Z2156,Z2156⟩,⟨(R u44 Z3091 44),(R Z6670 u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4342,Z7766,(R u15 Z634 15)⟩,⟨Z1411,Z5137,Z1411,Z1411⟩,⟨Z2361,Z6050,Z2361,Z2361⟩,⟨(R u127 Z3259 127),Z6901,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4668,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5300 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6198,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3503,(R Z7035 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3797,Z7259,(R u65 Z226 65)⟩,⟨Z1063,Z4885,Z1063,Z1063⟩,⟨(R Z1998 u40 40),(R Z5740 u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),Z6496,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4086 u102 102),Z7635,(R Z483 u26 26)⟩,⟨(R u90 Z1264 90),(R Z5009 u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2199 44),(R Z5867 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3153 127),(R Z6716 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,Z4444,Z692,Z692⟩,⟨(R u90 Z1431 90),Z5178,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2390,Z6088,Z2390,Z2390⟩,⟨(R u127 Z3293 127),(R Z6931 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4722 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),Z5456,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2593 u122 122),Z6242,(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3589,Z7114,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35106 ok35106)
