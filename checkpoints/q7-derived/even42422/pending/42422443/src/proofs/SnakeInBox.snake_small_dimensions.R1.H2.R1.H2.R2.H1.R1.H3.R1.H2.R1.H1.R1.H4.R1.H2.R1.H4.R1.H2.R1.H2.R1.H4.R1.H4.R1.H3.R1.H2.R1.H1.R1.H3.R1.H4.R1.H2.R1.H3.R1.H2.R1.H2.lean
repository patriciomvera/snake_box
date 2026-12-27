import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s18076 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8053588008) (lf 155653) (lf 155653)) (node (lf 16980091037) (lf 945866978798223434) (lf 16980091037) (lf 16980091037)) (node (lf 66527500509225) (lf 1098981670956531760) (lf 66527500509225) (lf 66527500509225)) (lf 3309923)) (node (node (lf 13892706443) (lf 131948912312392) (lf 13892706443) (lf 13892706443)) (node (lf 892941) (lf 7248052232) (lf 892941) (lf 892941)) (node (lf 2007157) (lf 9003056054142271029322) (lf 2007157) (lf 2007157)) (lf 13086818344)) (node (node (lf 4362346525) (lf 909832137485139980) (lf 4362346525) (lf 4362346525)) (node (lf 6241820693) (lf 7674755338759085572108) (lf 6241820693) (lf 6241820693)) (lf 974959) (lf 1080980471888609364)) (node (node (lf 855780147877691534) (lf 860280998456541222) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778319) (lf 936839987327189028) (lf 778319) (lf 778319)) (lf 3227943) (lf 117654187327504))) (node (node (node (lf 1597587) (lf 131949449314344) (lf 1597587) (lf 1597587)) (node (lf 1459221260487163908) (lf 114362027966544) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 15772246187) (lf 1098992666072973360) (lf 15772246187) (lf 15772246187)) (lf 3424633)) (node (node (lf 5570207763) (lf 12818571284) (lf 5570207763) (lf 5570207763)) (node (lf 8781650092566125265038) (lf 7248150536) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577880279) (lf 981891932828155950)) (node (node (lf 1315106069256880132) (lf 12818186260) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1761493) (lf 111055640756244) (lf 1761493) (lf 1761493)) (lf 2105473) (lf 1135039060579942512)) (node (node (lf 1466419) (lf 945860936517435434) (lf 1466419) (lf 1466419)) (node (lf 1925349) (lf 97863783039012) (lf 1925349) (lf 1925349)) (lf 3506491) (lf 85769960357916))) (node (node (node (lf 13355835527) (lf 954858786567913518) (lf 13355835527) (lf 13355835527)) (node (lf 7047028807) (lf 1098999268176199772) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 8117477222917199183932) (lf 16040911055) (lf 16040911055)) (lf 116561319460899)) (node (node (lf 3959660571) (lf 105014500835336) (lf 3959660571) (lf 3959660571)) (node (lf 7584096337) (lf 936859778536783880) (lf 7584096337) (lf 7584096337)) (lf 16980599003) (lf 927848738104918074)) (node (node (lf 57727112241189) (lf 127556167467028) (lf 57727112241189) (lf 57727112241189)) (node (lf 9224371956933029609626) (lf 120952453464084) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3482023) (lf 6442778640)) (node (node (lf 11437512784544503578646) (lf 891817741525762098) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258149) (lf 1044956066809085988) (lf 7047258149) (lf 7047258149)) (lf 3293511) (lf 981870487116922908))) (node (node (node (lf 13624254603) (lf 138546787188800) (lf 13624254603) (lf 13624254603)) (node (lf 981897982089117834) (lf 103358119706632) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541456) (lf 9003002008747719229510) (lf 140753663541456) (lf 140753663541456)) (lf 107212853018652)) (node (node (lf 121506572230797) (lf 120952655151112) (lf 121506572230797) (lf 121506572230797)) (node (lf 12470404365078758055954) (lf 1099005860212703240) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 114852675792889672658419772) (lf 119859854393416)) (node (node (lf 15772115115) (lf 111057050353700) (lf 15772115115) (lf 15772115115)) (node (lf 8389369941) (lf 1098989367538040852) (lf 8389369941) (lf 8389369941)) (lf 3391773) (lf 4832362512)) (node (node (lf 35738222026781) (lf 105015977803836) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 8560226090190170095654) (lf 16577798375) (lf 16577798375)) (lf 3473751) (lf 117653515976744)))) (node (node (node (node (lf 1106053) (lf 138546787188776) (lf 1106053) (lf 1106053)) (node (lf 516151) (lf 1044946171204460618) (lf 516151) (lf 516151)) (node (lf 131957033582820) (lf 1044943972181000240) (lf 131957033582820) (lf 131957033582820)) (lf 3285391)) (node (node (lf 927837190347636870) (lf 1080977167783559246) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 100949364644900102929465358) (lf 936839987327189000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724936101522781798484) (lf 9002956978249003581520) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 10939531304)) (node (node (lf 6510092321) (lf 990868890211549196) (lf 6510092321) (lf 6510092321)) (node (lf 16443416787) (lf 7748569336651822268428) (lf 16443416787) (lf 16443416787)) (lf 2105591) (lf 1080981571400237142)) (node (node (lf 8781505959233624260750) (lf 909832139229970470) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450695248) (lf 93461709930532) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359023) (lf 131949449314320))) (node (node (node (lf 1409359877) (lf 95661807026222) (lf 1409359877) (lf 1409359877)) (node (lf 12027664488512367419398) (lf 990907379560972370) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 8389533805) (lf 120953527566384) (lf 8389533805) (lf 8389533805)) (lf 3187075)) (node (node (lf 14161240211) (lf 105015977697340) (lf 14161240211) (lf 14161240211)) (node (lf 6510223439) (lf 936852081955274760) (lf 6510223439) (lf 6510223439)) (lf 13872528070710259515496) (lf 1135002774548742190)) (node (node (lf 30239724199943) (lf 108864469516308) (lf 30239724199943) (lf 30239724199943)) (node (lf 104576584825608357357895706) (lf 7248052244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034801) (lf 85766202163216)) (node (node (lf 11289920815357025861650) (lf 105015306240048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 108858899480612) (lf 1925351) (lf 1925351)) (lf 3408193) (lf 7822203199355556839452))) (node (node (node (lf 40134926016521) (lf 102262634922038) (lf 40134926016521) (lf 40134926016521)) (node (lf 5436416009) (lf 127558314983528) (lf 5436416009) (lf 5436416009)) (node (lf 62129856913457) (lf 8560235109484052758588) (lf 62129856913457) (lf 62129856913457)) (lf 107214866432016)) (node (node (lf 10537361547) (lf 105015306240008) (lf 10537361547) (lf 10537361547)) (node (lf 53331750363153) (lf 1098989367538040840) (lf 53331750363153) (lf 53331750363153)) (lf 16846250203) (lf 107214866743354)) (node (node (lf 26940786647049) (lf 14966161428) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510321755) (lf 990889780730806292) (lf 6510321755) (lf 6510321755)) (lf 3457291) (lf 95661135872016)) (node (node (lf 32439015923739) (lf 1004417078058942514) (lf 32439015923739) (lf 32439015923739)) (node (lf 958565) (lf 134148204101668) (lf 958565) (lf 958565)) (lf 3162443) (lf 95661135872040))) (node (node (node (lf 13624500363) (lf 116556286296128) (lf 13624500363) (lf 13624500363)) (node (lf 663627) (lf 120952453234696) (lf 663627) (lf 663627)) (node (lf 7852679251) (lf 8117504252211544850506) (lf 7852679251) (lf 7852679251)) (lf 107212853280796)) (node (node (lf 120958896808076) (lf 134153237331976) (lf 120958896808076) (lf 120958896808076)) (node (lf 133605092909203) (lf 1098955282677137420) (lf 133605092909203) (lf 133605092909203)) (lf 141304224719069) (lf 13087211592)) (node (node (lf 1540266) (lf 122609505796132) (lf 1540266) (lf 1540266)) (node (lf 139103053766869) (lf 114356457701396) (lf 139103053766869) (lf 139103053766869)) (lf 3440927) (lf 131948912050192)) (node (node (lf 1423205656265465914) (lf 936857580520210502) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16040911015) (lf 1044926380263669798) (lf 16040911015) (lf 16040911015)) (lf 3318163) (lf 954865381221548072)))) (node (node (node (node (lf 1597573) (lf 1135023662652096552) (lf 1597573) (lf 1597573)) (node (lf 11806492703664705601568) (lf 122609103372362) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 945866977925742640) (lf 1925227) (lf 1925227)) (lf 3506545)) (node (node (lf 82209907429028706310520840) (lf 981901273442500692) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 114912858300559) (lf 990885382684229640) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549845) (lf 9003056057440805912656) (lf 16980549845) (lf 16980549845)) (lf 138551552344104)) (node (node (lf 417827) (lf 76973062479884) (lf 417827) (lf 417827)) (node (lf 1761367) (lf 9002947933666353479692) (lf 1761367) (lf 1761367)) (lf 2056439) (lf 1080983770423492698)) (node (node (lf 35737416622097) (lf 1044940128051331110) (lf 35737416622097) (lf 35737416622097)) (node (lf 12987084341976450596896) (lf 108856349163556) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3195187) (lf 85765531172892))) (node (node (node (lf 2483200005) (lf 95662343979054) (lf 2483200005) (lf 2483200005)) (node (lf 127008023109831) (lf 115455969452114) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 134148204101680) (lf 7584210991) (lf 7584210991)) (lf 3441021)) (node (node (lf 1243039678521843730) (lf 76972189384712) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 62127843434569) (lf 103361341259784) (lf 62127843434569) (lf 62127843434569)) (lf 1693423836756607080) (lf 113262784528438)) (node (node (lf 88859811120682653817520134) (lf 111057050353684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139083) (lf 1098969576328445972) (lf 138003542139083) (lf 138003542139083)) (lf 8657969217) (lf 1080949679992307728)) (node (node (lf 1089973376418857106) (lf 111063492804656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990891) (lf 1044946171204288548) (lf 1990891) (lf 1990891)) (lf 3522881) (lf 85766739329052))) (node (node (node (lf 1138699) (lf 1135009369000837178) (lf 1138699) (lf 1138699)) (node (lf 1663051) (lf 76968229961736) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991999184976) (lf 9003056046445689634876) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 116561319460880)) (node (node (lf 14698373275) (lf 111063492804616) (lf 14698373275) (lf 14698373275)) (node (lf 1712334) (lf 1098992666072973320) (lf 1712334) (lf 1712334)) (lf 2072701) (lf 116561319460928)) (node (node (lf 1400875) (lf 105014769303588) (lf 1400875) (lf 1400875)) (node (lf 8389369947) (lf 103361341259796) (lf 8389369947) (lf 8389369947)) (lf 3522833) (lf 95663954444304)) (node (node (lf 138001394393259) (lf 105015306715186) (lf 138001394393259) (lf 138001394393259)) (node (lf 16376463589) (lf 945847186716229670) (lf 16376463589) (lf 16376463589)) (lf 3162451) (lf 954858784151683112))) (node (node (node (lf 10537246853) (lf 138546787385408) (lf 10537246853) (lf 10537246853)) (node (lf 614413) (lf 91262015537160) (lf 614413) (lf 614413)) (node (lf 7718199347) (lf 8117513259410799607882) (lf 7718199347) (lf 7718199347)) (lf 107212853477404)) (node (node (lf 778263) (lf 122604941901836) (lf 778263) (lf 778263)) (node (lf 8929206032956583854226) (lf 909804095509233676) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1153060609606779068) (lf 113260637192270)) (node (node (lf 1433647) (lf 120952655151140) (lf 1433647) (lf 1433647)) (node (lf 138553297944788) (lf 1098993765584617492) (lf 138553297944788) (lf 138553297944788)) (lf 3178789) (lf 116553870278672)) (node (node (lf 12685107357) (lf 1044943972181205062) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 936842188229836842) (lf 1908841) (lf 1908841)) (lf 3473761) (lf 1135009369000722472)))) (node (node (node (node (lf 1204363) (lf 1135026961187029032) (lf 1204363) (lf 1204363)) (node (lf 1663171) (lf 1004418179583852624) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 945870276460675120) (lf 16040943819) (lf 16040943819)) (lf 3309941)) (node (node (lf 1204243) (lf 1080983764853325914) (lf 1204243) (lf 1204243)) (node (lf 113813078204559) (lf 114354578391048) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 9003056058540317540434) (lf 8121147479) (lf 8121147479)) (lf 95668450885678)) (node (node (lf 1315073083908046852) (lf 12818087956) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16577650899) (lf 1044912086612508684) (lf 16577650899) (lf 16577650899)) (lf 2023615) (lf 131954482479200)) (node (node (lf 62126769446953) (lf 860285396771553322) (lf 62126769446953) (lf 62126769446953)) (node (lf 942183) (lf 120952453464100) (lf 942183) (lf 942183)) (lf 3424567) (lf 954848888546983964))) (node (node (node (lf 2617319431) (lf 95665565204526) (lf 2617319431) (lf 2617319431)) (node (lf 1035941177349128326) (lf 1044956066809110620) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 7674737350748855124028) (lf 16175194319) (lf 16175194319)) (lf 3408255)) (node (node (lf 3691175955) (lf 14965440520) (lf 3691175955) (lf 3691175955)) (node (lf 62127843434513) (lf 990900775847247880) (lf 62127843434513) (lf 62127843434513)) (lf 8389615675) (lf 13087014966)) (node (node (lf 1035923583015338118) (lf 115461539381268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 138003407790235) (lf 103358119936020) (lf 138003407790235) (lf 138003407790235)) (lf 3187075) (lf 4295294992)) (node (node (lf 16376103090) (lf 127556167467056) (lf 16376103090) (lf 16376103090)) (node (lf 1876069) (lf 1044949469739221028) (lf 1876069) (lf 1876069)) (lf 3293509) (lf 85768350007324))) (node (node (node (lf 80396297311661228071944203) (lf 116553870278720) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7181262859) (lf 1044912086343319560) (lf 7181262859) (lf 7181262859)) (node (lf 141303419314385) (lf 8560226107782356140102) (lf 141303419314385) (lf 141303419314385)) (lf 131952334995472)) (node (node (lf 51131384569877) (lf 115461539381256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728595) (lf 1044956066809085960) (lf 1728595) (lf 1728595)) (lf 68727329366077) (lf 13087211584)) (node (node (lf 10994736881380117200906) (lf 108864469516324) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332555767837) (lf 936859778536783892) (lf 53332555767837) (lf 53332555767837)) (lf 3293461) (lf 4295409680)) (node (node (lf 9224227824150620029098) (lf 936853738470637628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449927719) (lf 8117414160427787976742) (lf 7449927719) (lf 7449927719)) (lf 3342675) (lf 95665565057064))) (node (node (node (lf 5301739535) (lf 981901273039798344) (lf 5301739535) (lf 5301739535)) (node (lf 663565) (lf 111055640756232) (lf 663565) (lf 663565)) (node (lf 16443662515) (lf 8560280153176907939914) (lf 16443662515) (lf 16443662515)) (lf 107214061027368)) (node (node (lf 1826971) (lf 860280996711710732) (lf 1826971) (lf 1826971)) (node (lf 7852433491) (lf 8560136003903971360780) (lf 7852433491) (lf 7852433491)) (lf 1056879) (lf 1135020368882270286)) (node (node (lf 61026049810471) (lf 7248535588) (lf 61026049810471) (lf 61026049810471)) (node (lf 1826911) (lf 127550597431316) (lf 1826911) (lf 1826911)) (lf 3309861) (lf 113256140750864)) (node (node (lf 139100906021021) (lf 1099000917913403462) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500738633) (lf 990889780730806320) (lf 66527500738633) (lf 66527500738633)) (lf 3162467) (lf 117653516058664))))) (node (node (node (node (node (lf 155655) (lf 138546787123240) (lf 155655) (lf 155655)) (node (lf 1564735) (lf 990902975072010314) (lf 1564735) (lf 1564735)) (node (lf 108807456308923179341512744) (lf 936857579513495600) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342691)) (node (node (lf 11745222791) (lf 138546787385416) (lf 11745222791) (lf 11745222791)) (node (lf 7315628045) (lf 134148203511816) (lf 7315628045) (lf 7315628045)) (node (lf 66528306159701) (lf 1098989367538319434) (lf 66528306159701) (lf 66528306159701)) (lf 113262784528424)) (node (node (lf 6509830173) (lf 909804096918732812) (lf 6509830173) (lf 6509830173)) (node (lf 64327672045589) (lf 7748542315054057996300) (lf 64327672045589) (lf 64327672045589)) (lf 974943) (lf 116561319755860)) (node (node (lf 1071961176664260774) (lf 860285396503117862) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827035) (lf 990883183660941348) (lf 1827035) (lf 1827035)) (lf 3162411) (lf 119853210615824))) (node (node (node (lf 7158066364012550996100) (lf 1135039055815114792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1630279) (lf 114356457824336) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 115455969345584) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3449251)) (node (node (lf 5570224147) (lf 12818571300) (lf 5570224147) (lf 5570224147)) (node (lf 8781650092016033906830) (lf 134148203610120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781975) (lf 95668451147822)) (node (node (lf 1368103) (lf 105015306240020) (lf 1368103) (lf 1368103)) (node (lf 1753300) (lf 114354578292756) (lf 1753300) (lf 1753300)) (lf 8658067577) (lf 138551552344184)) (node (node (lf 63225878470707) (lf 990896932791222314) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990885) (lf 1044938474622779428) (lf 1990885) (lf 1990885)) (lf 3244349) (lf 1134992876326158364))) (node (node (node (lf 13356032135) (lf 981880382721572910) (lf 13356032135) (lf 13356032135)) (node (lf 4899528713) (lf 1098999263142862940) (lf 4899528713) (lf 4899528713)) (node (lf 16040911023) (lf 909830486070214716) (lf 16040911023) (lf 16040911023)) (lf 13086556176)) (node (node (lf 6107144219) (lf 91265840758792) (lf 6107144219) (lf 6107144219)) (node (lf 6510223377) (lf 990902974870536200) (lf 6510223377) (lf 6510223377)) (lf 16980598971) (lf 954870335869190202)) (node (node (lf 26940786663433) (lf 127550328922132) (lf 26940786663433) (lf 26940786663433)) (node (lf 9224371956382669815962) (lf 127550328537108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3383707) (lf 131948911853584)) (node (node (lf 11437512784544503480342) (lf 1004411580500721714) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852630117) (lf 120953527566372) (lf 7852630117) (lf 7852630117)) (lf 3342663) (lf 9298140883638609985564))) (node (node (node (lf 13624270987) (lf 113256140750912) (lf 13624270987) (lf 13624270987)) (node (lf 1053955576127045770) (lf 108856348934152) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731804368) (lf 1044943972449714246) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 783715955829489692)) (node (node (lf 121508719730829) (lf 127550328922120) (lf 121508719730829) (lf 121508719730829)) (node (lf 12470512451469814947858) (lf 134148204101640) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 114852675792889672658288700) (lf 10939531336)) (node (node (lf 8633913991695749628042) (lf 122609103093796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241820701) (lf 945870276460675092) (lf 6241820701) (lf 6241820701)) (lf 3490077) (lf 116553870213136)) (node (node (lf 68723839311931) (lf 1098983325056270396) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 936839989206581286) (lf 15638257863) (lf 15638257863)) (lf 3359067) (lf 131948911968296)))) (node (node (node (node (lf 1138821) (lf 113257751363624) (lf 1138821) (lf 1138821)) (node (lf 516143) (lf 1044957722653294666) (lf 516143) (lf 516143)) (node (lf 15638249700) (lf 108858899480624) (lf 15638249700) (lf 15638249700)) (lf 3375473)) (node (node (lf 26939175837705) (lf 113257751511118) (lf 26939175837705) (lf 26939175837705)) (node (lf 100949364644900102929432590) (lf 990883183660941320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549875) (lf 8560280156475442823248) (lf 16980549875) (lf 16980549875)) (lf 13087014952)) (node (node (lf 303139) (lf 1004423672578670604) (lf 303139) (lf 303139)) (node (lf 134705007206611) (lf 8117504218126684389388) (lf 134705007206611) (lf 134705007206611)) (lf 2105583) (lf 1135024766928781398)) (node (node (lf 35737416622121) (lf 945860936248999974) (lf 35737416622121) (lf 35737416622121)) (node (lf 12986944728738600452128) (lf 936842186350477348) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211569) (lf 1135039055815114768))) (node (node (node (lf 2483101701) (lf 837765192497971246) (lf 2483101701) (lf 2483101701)) (node (lf 12027736546106405347334) (lf 990907373118521426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13429788193594314408036) (lf 1098999263142838320) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3219847)) (node (node (lf 14161436819) (lf 114362027860048) (lf 14161436819) (lf 14161436819)) (node (lf 7583965263) (lf 945859281344233480) (lf 7583965263) (lf 7583965263)) (lf 1693423836756623476) (lf 1135014320159031342)) (node (node (lf 56628540203047) (lf 108858027065364) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510733439179) (lf 134148203511828) (lf 121510733439179) (lf 121510733439179)) (lf 8658034785) (lf 85766739034128)) (node (node (lf 12550824083) (lf 105015977410608) (lf 12550824083) (lf 12550824083)) (node (lf 1990887) (lf 936859778536783908) (lf 1990887) (lf 1990887)) (lf 3440961) (lf 837755296490635292))) (node (node (node (lf 9740061023700435124228) (lf 116553870213174) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7047028745) (lf 1099005865245966440) (lf 7047028745) (lf 7047028745)) (node (lf 62129722695761) (lf 8560280145480326545468) (lf 62129722695761) (lf 62129722695761)) (lf 13086752784)) (node (node (lf 12550643867) (lf 108864469516296) (lf 12550643867) (lf 12550643867)) (node (lf 62127843385361) (lf 990906273405468680) (lf 62127843385361) (lf 62127843385361)) (lf 16846250171) (lf 1135014320964337722)) (node (node (lf 57727649128485) (lf 134153237331988) (lf 57727649128485) (lf 57727649128485)) (node (lf 68725987057755) (lf 891816085010481172) (lf 68725987057755) (lf 68725987057755)) (lf 3440913) (lf 95661806960656)) (node (node (lf 67623924949035) (lf 945860937054306354) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 846767993437683750) (lf 7852564517) (lf 7852564517)) (lf 3359055) (lf 837765192095219752))) (node (node (node (lf 1155085) (lf 119853210615872) (lf 1155085) (lf 1155085)) (node (lf 7315529803) (lf 127550328307720) (lf 7315529803) (lf 7315529803)) (node (lf 7852679219) (lf 8560226109981379395658) (lf 7852679219) (lf 7852679219)) (lf 927848736091652124)) (node (node (lf 270359) (lf 134155384815624) (lf 270359) (lf 270359)) (node (lf 8929206034056162730178) (lf 909804095509135372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 139104664395965) (lf 138551552344136)) (node (node (lf 1392780) (lf 115461539381284) (lf 1392780) (lf 1392780)) (node (lf 121510733455517) (lf 1098992666072973332) (lf 121510733455517) (lf 121510733455517)) (lf 3473695) (lf 8053587984)) (node (node (lf 1423205656064114716) (lf 945864779774967878) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781927) (lf 8117459198623085019178) (lf 16577781927) (lf 16577781927)) (lf 3375457) (lf 102261024309288)))) (node (node (node (node (lf 1138823) (lf 119853210615848) (lf 1138823) (lf 1138823)) (node (lf 96718788228421268288176160) (lf 1098989372571549770) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 990902974870536240) (lf 7315742795) (lf 7315742795)) (lf 3539313)) (node (node (lf 82209907429036952849072140) (lf 1080980466318442580) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131405666967751) (lf 103358119936008) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135041812513980628) (lf 1098992666073202768) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 107214061092910)) (node (node (lf 1368227) (lf 122604942622732) (lf 1368227) (lf 1368227)) (node (lf 12618104422856248672278) (lf 8117513225325939146764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056431) (lf 119859854639194)) (node (node (lf 62126769446959) (lf 105014501408806) (lf 62126769446959) (lf 62126769446959)) (node (lf 843877) (lf 111055640854564) (lf 843877) (lf 843877)) (lf 3309875) (lf 837755296490520604))) (node (node (node (lf 172037) (lf 954858784151830574) (lf 172037) (lf 172037)) (node (lf 118211393151111) (lf 1098993770618060882) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 8117513246216660074546) (lf 7449731119) (lf 7449731119)) (lf 3506557)) (node (node (lf 1243039678052057092) (lf 122604941836296) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 44535523123217) (lf 1098981670956531720) (lf 44535523123217) (lf 44535523123217)) (lf 2056315) (lf 116561319460918)) (node (node (lf 127005338427527) (lf 122609103093780) (lf 127005338427527) (lf 127005338427527)) (node (lf 121510733373595) (lf 990885382684229652) (lf 121510733373595) (lf 121510733373595)) (lf 8657838145) (lf 95660598951952)) (node (node (lf 1548467) (lf 122609103093808) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 111057922768932) (lf 1925315) (lf 1925315)) (lf 3547567) (lf 85768349941788))) (node (node (node (lf 2885787659) (lf 954865382027067450) (lf 2885787659) (lf 2885787659)) (node (lf 6107553867) (lf 891789696731021320) (lf 6107553867) (lf 6107553867)) (node (lf 111225898279995991998988336) (lf 7674755370644922777670) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 119859854393360)) (node (node (lf 1286173) (lf 111057050353672) (lf 1286173) (lf 1286173)) (node (lf 16107839694) (lf 1044950569250865160) (lf 16107839694) (lf 16107839694)) (lf 68727732084845) (lf 119859854393408)) (node (node (lf 10994520702000933650442) (lf 12818186276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241869853) (lf 936857579513495572) (lf 6241869853) (lf 6241869853)) (lf 3178773) (lf 1080959575597105168)) (node (node (lf 102816351084699) (lf 1098983324385181746) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 990883183661023270) (lf 1892455) (lf 1892455)) (lf 3195219) (lf 963865983540641832))) (node (node (node (lf 85771370446980) (lf 131949449314368) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315480589) (lf 3221520392) (lf 7315480589) (lf 7315480589)) (node (lf 16577896691) (lf 8560235117180634153034) (lf 16577896691) (lf 16577896691)) (lf 1080971123422527516)) (node (node (lf 86441664369572614215221262) (lf 105012755988492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206034056095482002) (lf 990868890009862156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1139548161054572732) (lf 113262784675918)) (node (node (lf 26941189349415) (lf 127556167467044) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510666338460) (lf 1044956066809085972) (lf 121510666338460) (lf 121510666338460)) (lf 3195173) (lf 6443040784)) (node (node (lf 16980091067) (lf 108864469827654) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755017) (lf 9002947950159027896362) (lf 66527500755017) (lf 66527500755017)) (lf 3490145) (lf 4832362536)))) (node (node (node (node (lf 1335435) (lf 131948912312360) (lf 1335435) (lf 1335435)) (node (lf 1728707) (lf 990906273606893648) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 990906273405468720) (lf 16040943787) (lf 16040943787)) (lf 3252619)) (node (node (lf 1543675923) (lf 119854821277786) (lf 1543675923) (lf 1543675923)) (node (lf 131405532717199) (lf 115454224236552) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 1044956067077619804) (lf 8121147447) (lf 8121147447)) (lf 107214061174830)) (node (node (lf 1315106069458231330) (lf 6375637012) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16577650887) (lf 91262015537172) (lf 16577650887) (lf 16577650887)) (lf 1958111) (lf 13087211616)) (node (node (lf 62125695639569) (lf 891817740988891178) (lf 62125695639569) (lf 62125695639569)) (node (lf 942187) (lf 127550328537124) (lf 942187) (lf 942187)) (lf 3359035) (lf 981870486713860124))) (node (node (node (lf 4764803079) (lf 1135002771931004974) (lf 4764803079) (lf 4764803079)) (node (lf 1035945575395639430) (lf 120959097733212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 8560181066288524214332) (lf 16175194287) (lf 16175194287)) (lf 3473791)) (node (node (lf 5838921751) (lf 12818087944) (lf 5838921751) (lf 5838921751)) (node (lf 6510223433) (lf 1044943972181000200) (lf 6510223433) (lf 6510223433)) (lf 8255135803) (lf 138551552344118)) (node (node (lf 126455045701766) (lf 115455096930324) (lf 126455045701766) (lf 126455045701766)) (node (lf 9224371956933029675210) (lf 111055640854548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847) (lf 4832165904)) (node (node (lf 30239992635415) (lf 127550328922160) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315726437) (lf 114356457701412) (lf 7315726437) (lf 7315726437)) (lf 3342661) (lf 1134992876326420508))) (node (node (node (lf 9597722763) (lf 6443040832) (lf 9597722763) (lf 9597722763)) (node (lf 12175328519692063694858) (lf 76973061799944) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1153054011731804368) (lf 936857581392625734) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 131954482479120)) (node (node (lf 85837127663781805736280076) (lf 115455096930312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033618231379) (lf 120953527566344) (lf 50033618231379) (lf 50033618231379)) (lf 68727329235005) (lf 138551552344128)) (node (node (lf 12550791339) (lf 108858027065380) (lf 12550791339) (lf 12550791339)) (node (lf 8389402717) (lf 990902974870536212) (lf 8389402717) (lf 8389402717)) (lf 3326229) (lf 138546787041296)) (node (node (lf 9224227824150620029082) (lf 936852082962071612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986798631) (lf 7674737338654227218470) (lf 7986798631) (lf 7986798631)) (lf 3359063) (lf 1135002771930857512))) (node (node (node (lf 3154239499) (lf 116554675683400) (lf 3154239499) (lf 3154239499)) (node (lf 7315628113) (lf 114354578292744) (lf 7315628113) (lf 7315628113)) (node (lf 16577880243) (lf 990902975944425546) (lf 16577880243) (lf 16577880243)) (lf 13086670888)) (node (node (lf 1564815) (lf 860285394758287372) (lf 1564815) (lf 1564815)) (node (lf 5704933397) (lf 846753703007846412) (lf 5704933397) (lf 5704933397)) (lf 1056863) (lf 981901280086278228)) (node (node (lf 91277957943850287122169870) (lf 14966161444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 794719) (lf 1099005860212703252) (lf 794719) (lf 794719)) (lf 3326245) (lf 116554675683344)) (node (node (lf 1548445) (lf 936859779543466058) (lf 1548445) (lf 1548445)) (node (lf 66528037642313) (lf 990895278289027120) (lf 66528037642313) (lf 66528037642313)) (lf 3195235) (lf 119852807749672))))) (node (node (node (node (node (lf 155659) (lf 6443040808) (lf 155659) (lf 155659)) (node (lf 532543) (lf 1004423676739420234) (lf 532543) (lf 532543)) (node (lf 108807751456828358694338600) (lf 945864778902454320) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625)) (node (node (lf 13892706439) (lf 954876377143345230) (lf 13892706439) (lf 13892706439)) (node (lf 1695823) (lf 91262686642184) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 8117513262709334491216) (lf 68727597867093) (lf 68727597867093)) (lf 117660831105064)) (node (node (lf 4362346513) (lf 936825694683004940) (lf 4362346513) (lf 4362346513)) (node (lf 7852433429) (lf 8117477196528920117260) (lf 7852433429) (lf 7852433429)) (lf 115457138689183988937637950) (lf 1135023667417153620)) (node (node (lf 1071961176664260750) (lf 1004400584578973734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827031) (lf 1044926379994693668) (lf 1827031) (lf 1827031)) (lf 3244331) (lf 131948912312336))) (node (node (node (lf 1089541) (lf 138546787581992) (lf 1089541) (lf 1089541)) (node (lf 47834058006599) (lf 1098992666073096272) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194667) (lf 1098993765584617520) (lf 7584194667) (lf 7584194667)) (lf 3506553)) (node (node (lf 5570453523) (lf 105014769737770) (lf 5570453523) (lf 5570453523)) (node (lf 1712209) (lf 891816085010481160) (lf 1712209) (lf 1712209)) (lf 135805928259798) (lf 107214061436974)) (node (node (lf 30239724216359) (lf 97862910623764) (lf 30239724216359) (lf 30239724216359)) (node (lf 1794139) (lf 115454224138260) (lf 1794139) (lf 1794139)) (lf 8658067553) (lf 85764591550480)) (node (node (lf 11289668611578869858322) (lf 105014769844266) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1876163) (lf 936857579513495588) (lf 1876163) (lf 1876163)) (lf 3277117) (lf 6862972507520915324956))) (node (node (node (lf 108862792384647) (lf 102258876825654) (lf 108862792384647) (lf 108862792384647)) (node (lf 57729259986953) (lf 127556167499880) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040714415) (lf 8560226102284798001212) (lf 16040714415) (lf 16040714415)) (lf 107214061027344)) (node (node (lf 6107389979) (lf 122606686879752) (lf 6107389979) (lf 6107389979)) (node (lf 7583965201) (lf 1044946171204288520) (lf 7583965201) (lf 7583965201)) (lf 16846315739) (lf 963877535123947578)) (node (node (lf 57727649128487) (lf 12818677780) (lf 57727649128487) (lf 57727649128487)) (node (lf 1810525) (lf 7248150548) (lf 1810525) (lf 1810525)) (lf 3211529) (lf 8053391376)) (node (node (lf 1531963) (lf 909832140035276850) (lf 1531963) (lf 1531963)) (node (lf 893029) (lf 127550597431332) (lf 893029) (lf 893029)) (lf 3457353) (lf 1134992876326617116))) (node (node (node (lf 11476885643) (lf 116554675683392) (lf 11476885643) (lf 11476885643)) (node (lf 1053962173196812426) (lf 114354578161672) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753663492304) (lf 9003056051943247773766) (lf 140753663492304) (lf 140753663492304)) (lf 878304192388087836)) (node (node (lf 103364630364300) (lf 12818677768) (lf 103364630364300) (lf 103364630364300)) (node (lf 12470512453668838203410) (lf 909804095509004300) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 114852675792889672121417788) (lf 13087014984)) (node (node (lf 12684976269) (lf 114362027737124) (lf 12684976269) (lf 12684976269)) (node (lf 68725718556701) (lf 990906273405468692) (lf 68725718556701) (lf 68725718556701)) (lf 3522845) (lf 117653516058640)) (node (node (lf 68723570860061) (lf 909835982755938374) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 9002956955159259398182) (lf 15638257831) (lf 15638257831)) (lf 3391835) (lf 102258876825640)))) (node (node (node (node (lf 1204357) (lf 116554675683368) (lf 1204357) (lf 1204357)) (node (lf 1564859) (lf 111063493083210) (lf 1564859) (lf 1564859)) (node (lf 16108036326) (lf 1098987168514752560) (lf 16108036326) (lf 16108036326)) (lf 3457393)) (node (node (lf 44533509398537) (lf 1135020364117311566) (lf 44533509398537) (lf 44533509398537)) (node (lf 114912858300615) (lf 1044926379994693640) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461525) (lf 990906274479308880) (lf 139104664461525) (lf 139104664461525)) (lf 10939727912)) (node (node (lf 319523) (lf 1044957718492545036) (lf 319523) (lf 319523)) (node (lf 16443482325) (lf 8560226075896518934540) (lf 16443482325) (lf 16443482325)) (lf 2105567) (lf 119857706958938)) (node (node (lf 26941189333009) (lf 1004418176765280294) (lf 26941189333009) (lf 26941189333009)) (node (lf 12987084341976450695200) (lf 97859890708516) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244337) (lf 138546787581968))) (node (node (node (lf 73733) (lf 7822257252446690033710) (lf 73733) (lf 73733)) (node (lf 12027736550504451858438) (lf 1044950575089516626) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1957999) (lf 127550597431344) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 115460667555987) (lf 115461539487826) (lf 115460667555987) (lf 115460667555987)) (node (lf 5436465169) (lf 990895278289027080) (lf 5436465169) (lf 5436465169)) (lf 1693419988264583272) (lf 13086752822)) (node (node (lf 88859811120685952419553314) (lf 122608834625556) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138003542139091) (lf 91262686642196) (lf 138003542139091) (lf 138003542139091)) (lf 8658034753) (lf 954848888546885648)) (node (node (lf 16308986035) (lf 108864469516336) (lf 16308986035) (lf 16308986035)) (node (lf 1892547) (lf 945866977925742628) (lf 1892547) (lf 1892547)) (lf 3473729) (lf 85766202376220))) (node (node (node (lf 79791760605864921497911300) (lf 119853210615862) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57729796874249) (lf 134153237332076) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695729) (lf 990895279363031100) (lf 62129722695729) (lf 62129722695729)) (lf 13086818320)) (node (node (lf 14698127515) (lf 108858027065352) (lf 14698127515) (lf 14698127515)) (node (lf 62128917192721) (lf 1044949469739221000) (lf 62128917192721) (lf 62128917192721)) (lf 16846119099) (lf 13086818368)) (node (node (lf 57727112224777) (lf 105014500835364) (lf 57727112224777) (lf 57727112224777)) (node (lf 53332555816989) (lf 909830483788398612) (lf 53332555816989) (lf 53332555816989)) (lf 3457297) (lf 95662343831568)) (node (node (lf 94905178124558541550600218) (lf 990896933328093234) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827429) (lf 891803990382477350) (lf 827429) (lf 827429)) (lf 3408207) (lf 95661806960680))) (node (node (node (lf 1946296333) (lf 131948912312384) (lf 1946296333) (lf 1946296333)) (node (lf 761931) (lf 7247921160) (lf 761931) (lf 761931)) (node (lf 7986896947) (lf 936859780415881290) (lf 7986896947) (lf 7986896947)) (lf 954870333855924252)) (node (node (lf 270351) (lf 105012755857420) (lf 270351) (lf 270351)) (node (lf 8043744303020015894674) (lf 936825693676011532) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153060609606975708) (lf 954876383787122766)) (node (node (lf 12617859212) (lf 115455096930340) (lf 12617859212) (lf 12617859212)) (node (lf 139103053766813) (lf 990907372917112852) (lf 139103053766813) (lf 139103053766813)) (lf 3490079) (lf 138546787123216)) (node (node (lf 1423205656265465884) (lf 1004418178912763974) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15503777959) (lf 7748569353144496685098) (lf 15503777959) (lf 15503777959)) (lf 3408225) (lf 1080966172666970152)))) (node (node (node (node (lf 1204359) (lf 1080983764853276712) (lf 1204359) (lf 1204359)) (node (lf 11806492703664705503264) (lf 1098989367538212938) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315742763) (lf 111057922768944) (lf 7315742763) (lf 7315742763)) (lf 3178869)) (node (node (lf 82209907429036952849072136) (lf 116556286394452) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 114912858267791) (lf 108856349163528) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 990907373990936658) (lf 2023543) (lf 2023543)) (lf 837765199141748782)) (node (node (lf 1400995) (lf 1098983321835044876) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248573974) (lf 990868891083964428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056383) (lf 1135026965952036954)) (node (node (lf 62125695688721) (lf 1098983323579875366) (lf 62125695688721) (lf 62125695688721)) (node (lf 942181) (lf 114354578391076) (lf 942181) (lf 942181)) (lf 3326259) (lf 85766202261532))) (node (node (node (lf 303109) (lf 95663954591790) (lf 303109) (lf 303109)) (node (lf 1035945575865442498) (lf 1098993765584724050) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 990889781804892210) (lf 16175194347) (lf 16175194347)) (lf 3359103)) (node (node (lf 10182981046450943836164) (lf 12817956872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62128917192783) (lf 909835981346619400) (lf 62128917192783) (lf 62128917192783)) (lf 8389615731) (lf 117660831105078)) (node (node (lf 95668720124038) (lf 114355585286164) (lf 95668720124038) (lf 95668720124038)) (node (lf 138003407855819) (lf 1098971775351734292) (lf 138003407855819) (lf 138003407855819)) (lf 17249050865) (lf 3624206352)) (node (node (lf 2007219) (lf 115461539381296) (lf 2007219) (lf 2007219)) (node (lf 1990851) (lf 945870276460675108) (lf 1990851) (lf 1990851)) (lf 3178821) (lf 1080949679992602652))) (node (node (node (lf 2885902347) (lf 981886979791339578) (lf 2885902347) (lf 2885902347)) (node (lf 7181295691) (lf 909804095508938760) (lf 7181295691) (lf 7181295691)) (node (lf 111225898279995991730552880) (lf 8560199086184591867974) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 10939531280)) (node (node (lf 33537051025429) (lf 122609103093768) (lf 33537051025429) (lf 33537051025429)) (node (lf 16107839694) (lf 115455969345544) (lf 16107839694) (lf 16107839694)) (lf 70926889558125) (lf 13087014976)) (node (node (lf 10994736881380318601250) (lf 105015306240036) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510321749) (lf 990900775847247892) (lf 6510321749) (lf 6510321749)) (lf 3227925) (lf 95665565057040)) (node (node (lf 138001260109995) (lf 891817742196850748) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274567) (lf 1044926379994775590) (lf 7047274567) (lf 7047274567)) (lf 3277139) (lf 95663954444328))) (node (node (node (lf 1171471) (lf 1135039055815114816) (lf 1171471) (lf 1171471)) (node (lf 761937) (lf 103358119837704) (lf 761937) (lf 761937)) (node (lf 16846332147) (lf 945866979670638666) (lf 16846332147) (lf 16846332147)) (lf 107212853674012)) (node (node (lf 1269903) (lf 76972189581324) (lf 1269903) (lf 1269903)) (node (lf 1744981) (lf 76973062094860) (lf 1744981) (lf 1744981)) (lf 1153060609204125884) (lf 1080977171206242382)) (node (node (lf 61026184060971) (lf 127550328922148) (lf 61026184060971) (lf 61026184060971)) (node (lf 138553297944732) (lf 120953527566356) (lf 138553297944732) (lf 138553297944732)) (lf 3227941) (lf 131948912115728)) (node (node (lf 12685107357) (lf 108858899685446) (lf 12685107357) (lf 12685107357)) (node (lf 66527500754985) (lf 9003001993354556440618) (lf 66527500754985) (lf 66527500754985)) (lf 3514795) (lf 113254932676648)))) (node (node (node (node (lf 1597579) (lf 8053850152) (lf 1597579) (lf 1597579)) (node (lf 696393) (lf 1044949475577888848) (lf 696393) (lf 696393)) (node (lf 16846250187) (lf 1044949469739221040) (lf 16846250187) (lf 16846250187)) (lf 3375481)) (node (node (lf 1812111379) (lf 1135026961187078234) (lf 1812111379) (lf 1812111379)) (node (lf 8781650092566125297862) (lf 120952453464072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896951) (lf 1098999263142969436) (lf 7986896951) (lf 7986896951)) (lf 927848737299611694)) (node (node (lf 10773348921001831055364) (lf 105014500835348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 135804116164807) (lf 3221520404) (lf 135804116164807) (lf 135804116164807)) (lf 1958079) (lf 138551552344160)) (node (node (lf 62126769446929) (lf 909832139498405930) (lf 62126769446929) (lf 62126769446929)) (node (lf 13060808272824844976162) (lf 7248150564) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3391803) (lf 85768349745180))) (node (node (node (lf 4765048839) (lf 954858784151896110) (lf 4765048839) (lf 4765048839)) (node (lf 8486466157489704943750) (lf 120953527591004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 7674755365147364638780) (lf 16040943823) (lf 16040943823)) (lf 3506559)) (node (node (lf 10256777044238822162438) (lf 6375637000) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7583965257) (lf 108858899480584) (lf 7583965257) (lf 7583965257)) (lf 16980599027) (lf 107214866481210)) (node (node (lf 26940786663461) (lf 120959097602068) (lf 26940786663461) (lf 26940786663461)) (node (lf 8191345281055680184474) (lf 114354578391060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3285391) (lf 116553870016528)) (node (node (lf 65424633258023) (lf 134153237332016) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852597349) (lf 1098992666072973348) (lf 7852597349) (lf 7852597349)) (lf 3162439) (lf 954848889352650780))) (node (node (node (lf 10403029131) (lf 131948912115776) (lf 10403029131) (lf 10403029131)) (node (lf 129207314800843) (lf 2416082952) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 9002947965552190685254) (lf 140753663541480) (lf 140753663541480)) (lf 13087211536)) (node (node (lf 85837127663780156267462668) (lf 122609640030216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 63228026200147) (lf 1098999263142838280) (lf 63228026200147) (lf 63228026200147)) (lf 68726792364093) (lf 113262784528456)) (node (node (lf 11745452171) (lf 122608834625572) (lf 11745452171) (lf 11745452171)) (node (lf 6510321693) (lf 1044946171204288532) (lf 6510321693) (lf 6510321693)) (lf 3293463) (lf 102258876825616)) (node (node (lf 9224227824150619963546) (lf 945860937725395004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 7748569350945473429542) (lf 6912794663) (lf 6912794663)) (lf 3408215) (lf 102258474139688))) (node (node (node (lf 5301985295) (lf 117654187327560) (lf 5301985295) (lf 5301985295)) (node (lf 893021) (lf 120952453365768) (lf 893021) (lf 893021)) (node (lf 16846315699) (lf 9003002010946742485066) (lf 16846315699) (lf 16846315699)) (lf 10939269160)) (node (node (lf 122058542629006) (lf 860290892316508172) (lf 122058542629006) (lf 122058542629006)) (node (lf 64327135158293) (lf 7674737324360576057356) (lf 64327135158293) (lf 64327135158293)) (lf 1007727) (lf 116559172075604)) (node (node (lf 91277957943850287122137102) (lf 134153237332004) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 778331) (lf 134148204101652) (lf 778331) (lf 778331)) (lf 3162407) (lf 1080980466318344208)) (node (node (lf 2072765) (lf 1004417079669555274) (lf 2072765) (lf 2072765)) (node (lf 66528037642281) (lf 1044938474622779440) (lf 66528037642281) (lf 66528037642281)) (lf 3228003) (lf 6442975272))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 131948912115752) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 516155) (lf 1044946177043005514) (lf 516155) (lf 516155)) (node (lf 131957033582820) (lf 990900775847247920) (lf 131957033582820) (lf 131957033582820)) (lf 3244397)) (node (node (lf 13892968591) (lf 963883576398102606) (lf 13892968591) (lf 13892968591)) (node (lf 100948774286038799349235726) (lf 891803990382395400) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724918087124272316500) (lf 945870278205522000) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 119859854393384)) (node (node (lf 6509830161) (lf 945832893937762316) (lf 6509830161) (lf 6509830161)) (node (lf 14832804051) (lf 909804097791148044) (lf 14832804051) (lf 14832804051)) (lf 2105595) (lf 117660831187030)) (node (node (lf 1071961176664227982) (lf 860290894061338662) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827023) (lf 91266713174052) (lf 1827023) (lf 1827023)) (lf 3309867) (lf 138546787385360))) (node (node (node (lf 872488965) (lf 837765192095285294) (lf 872488965) (lf 872488965)) (node (lf 12027736550504854519879) (lf 1099000918584492112) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 8389501035) (lf 1044956066809086000) (lf 8389501035) (lf 8389501035)) (lf 3539321)) (node (node (lf 12013756563) (lf 105015306608690) (lf 12013756563) (lf 12013756563)) (node (lf 5436465225) (lf 909830483788398600) (lf 5436465225) (lf 5436465225)) (lf 13872528070710259515496) (lf 1080971124630487086)) (node (node (lf 56628540153895) (lf 105015977410580) (lf 56628540153895) (lf 56628540153895)) (node (lf 104576584825608357357961242) (lf 120952453365780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067521) (lf 783712100156669968)) (node (node (lf 11289920813158002606098) (lf 1098983323848310826) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 1044943972181000228) (lf 1876131) (lf 1876131)) (lf 3350935) (lf 783712101364776988))) (node (node (node (lf 40133315338247) (lf 954865381221548086) (lf 40133315338247) (lf 40133315338247)) (node (lf 7047094345) (lf 127550597431391) (lf 7047094345) (lf 7047094345)) (node (lf 1974385) (lf 936852083834486844) (lf 1974385) (lf 1974385)) (lf 13086670864)) (node (node (lf 10537361555) (lf 105014769303560) (lf 10537361555) (lf 10537361555)) (node (lf 62128917192777) (lf 111057922768904) (lf 62128917192777) (lf 62128917192777)) (lf 16846315707) (lf 981891933633462330)) (node (node (lf 57727112241161) (lf 7248535572) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332555817045) (lf 134148203610132) (lf 53332555817045) (lf 53332555817045)) (lf 3293449) (lf 138546786926608)) (node (node (lf 33539064487979) (lf 936846585403932722) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 1099005860212703268) (lf 7315693605) (lf 7315693605)) (lf 3539273) (lf 1080949680529866780))) (node (node (node (lf 13624369291) (lf 1080980466318344256) (lf 13624369291) (lf 13624369291)) (node (lf 8634058124478159274122) (lf 115454224007176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 7748569370736682729546) (lf 1990771) (lf 1990771)) (lf 107212853215260)) (node (node (lf 120958896808090) (lf 7248535560) (lf 120958896808090) (lf 120958896808090)) (node (lf 12470512453668972421138) (lf 936825693675880460) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 139105067245789) (lf 131954482479176)) (node (node (lf 12617859212) (lf 114355585286180) (lf 12617859212) (lf 12617859212)) (node (lf 8389369885) (lf 1044949469739221012) (lf 8389369885) (lf 8389369885)) (lf 3359007) (lf 6442975248)) (node (node (lf 68723839311901) (lf 1004413780866187334) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 8560280133385698639910) (lf 16040911047) (lf 16040911047)) (lf 3473755) (lf 102259413696552)))) (node (node (node (node (lf 1335429) (lf 1080980466318344232) (lf 1335429) (lf 1335429)) (node (lf 1564847) (lf 111057922941002) (lf 1564847) (lf 1564847)) (node (lf 16108036324) (lf 936859778536783920) (lf 16108036324) (lf 16108036324)) (lf 3482023)) (node (node (lf 82209907356971112272592904) (lf 963886874932985940) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 131405666967755) (lf 91266713174024) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980549861) (lf 1044949470007853136) (lf 16980549861) (lf 16980549861)) (lf 13087211560)) (node (node (lf 352291) (lf 105012756578316) (lf 352291) (lf 352291)) (node (lf 134155184283858) (lf 936825695555420172) (lf 134155184283858) (lf 134155184283858)) (lf 2105535) (lf 119859854442586)) (node (node (lf 62125695688745) (lf 990896932522786854) (lf 62125695688745) (lf 62125695688745)) (node (lf 106390194929471084095471648) (lf 103358119936036) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162419) (lf 783712100156768284))) (node (node (node (lf 106501) (lf 837765196256067630) (lf 106501) (lf 106501)) (node (lf 12027736550504854511622) (lf 115461539594322) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584211023) (lf 1099005860212703280) (lf 7584211023) (lf 7584211023)) (lf 3416479)) (node (node (lf 1243008891726479364) (lf 12818677855) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 53331750412361) (lf 1044938474622779400) (lf 53331750412361) (lf 53331750412361)) (lf 1693423836756623464) (lf 13086818358)) (node (node (lf 88859811084653856798556166) (lf 111063492804628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510733439131) (lf 945847186716147732) (lf 121510733439131) (lf 121510733439131)) (lf 8657969249) (lf 85768349646864)) (node (node (lf 16308920467) (lf 122608834625584) (lf 16308920467) (lf 16308920467)) (node (lf 1892515) (lf 990902974870536228) (lf 1892515) (lf 1892515)) (lf 3506497) (lf 837755297430192156))) (node (node (node (lf 9740205152082650513412) (lf 102259413745722) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12101532530700077023240) (lf 134148204101727) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129722499121) (lf 1044938474891575356) (lf 62129722499121) (lf 62129722499121)) (lf 113260637044752)) (node (node (lf 12550627475) (lf 122608834625544) (lf 12550627475) (lf 12550627475)) (node (lf 16107839694) (lf 114356457701384) (lf 16107839694) (lf 16107839694)) (lf 9298289549712696230074) (lf 113262784528448)) (node (node (lf 57727649128457) (lf 122606686879780) (lf 57727649128457) (lf 57727649128457)) (node (lf 6241869909) (lf 936852081955274772) (lf 6241869909) (lf 6241869909)) (lf 3490065) (lf 954858784151683088)) (node (node (lf 94905178124557991190806554) (lf 1044940128856637490) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16443580645) (lf 936839987327270950) (lf 16443580645) (lf 16443580645)) (lf 3457359) (lf 95662343831592))) (node (node (node (lf 10537246859) (lf 8053850176) (lf 10537246859) (lf 10537246859)) (node (lf 893003) (lf 134148203380744) (lf 893003) (lf 893003)) (node (lf 8255332403) (lf 9002947967751213940810) (lf 8255332403) (lf 8255332403)) (lf 963877533110681628)) (node (node (lf 778273) (lf 76972189450252) (lf 778273) (lf 778273)) (node (lf 8929188018558074372242) (lf 76973061996556) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1153060609606975676) (lf 981897981551394894)) (node (node (lf 1540236) (lf 120959097602084) (lf 1540236) (lf 1540236)) (node (lf 139103053717661) (lf 1044950569250865172) (lf 139103053717661) (lf 139103053717661)) (lf 3522847) (lf 113254932742160)) (node (node (lf 1548475) (lf 990900776048754758) (lf 1548475) (lf 1548475)) (node (lf 9076870068535266164902) (lf 8117504234619358806058) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993) (lf 102262634922024)))) (node (node (node (node (lf 1597575) (lf 119854821228584) (lf 1597575) (lf 1597575)) (node (lf 1630403) (lf 945870277333106768) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 1098989367538040880) (lf 7181262891) (lf 7181262891)) (lf 3277173)) (node (node (lf 82209907429036952849055752) (lf 1135023662652391508) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 131405532717255) (lf 111055640854536) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147507) (lf 9003002015344788996178) (lf 8121147507) (lf 8121147507)) (lf 878304193596047406)) (node (node (lf 1466531) (lf 1098955282677751820) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 9003001976861882023948) (lf 14430134471) (lf 14430134471)) (lf 2023663) (lf 131952334995552)) (node (node (lf 35737416572945) (lf 1099000915765919782) (lf 35737416572945) (lf 35737416572945)) (node (lf 876647) (lf 115454224236580) (lf 876647) (lf 876647)) (lf 3359031) (lf 85766739132444))) (node (node (node (lf 1105927) (lf 1080959575597252654) (lf 1105927) (lf 1105927)) (node (lf 963883583311200390) (lf 1044956072647655516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 1044932977333436466) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 1243039678521843716) (lf 6375505928) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 53331750412305) (lf 936857579513495560) (lf 53331750412305) (lf 53331750412305)) (lf 8389615707) (lf 119859854393398)) (node (node (lf 126455515504802) (lf 122609505796116) (lf 126455515504802) (lf 126455515504802)) (node (lf 120410684874907) (lf 97859890708500) (lf 120410684874907) (lf 120410684874907)) (lf 3162371) (lf 102258474024976)) (node (node (lf 2007229) (lf 115455096930352) (lf 2007229) (lf 2007229)) (node (lf 8929278100447367282850) (lf 990906273405468708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741) (lf 85769960554524))) (node (node (node (lf 5033517067) (lf 113254932742208) (lf 5033517067) (lf 5033517067)) (node (lf 7181393995) (lf 936825693675814920) (lf 7181393995) (lf 7181393995)) (node (lf 132507192074449) (lf 8117504250012521594950) (lf 132507192074449) (lf 132507192074449)) (lf 13087014928)) (node (node (lf 33537319477269) (lf 114355585286152) (lf 33537319477269) (lf 33537319477269)) (node (lf 1966289) (lf 1098993765584617480) (lf 1966289) (lf 1966289)) (lf 68727329366109) (lf 131954482479168)) (node (node (lf 10994736874783047434250) (lf 105015977410596) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057749) (lf 1098987168514752532) (lf 68725987057749) (lf 68725987057749)) (lf 3277077) (lf 1135002771930857488)) (node (node (lf 7010609527555859234970) (lf 909832140706365500) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274535) (lf 1098969576328527910) (lf 7047274535) (lf 7047274535)) (lf 3293523) (lf 1080959575597105192))) (node (node (node (lf 3154255887) (lf 113256140750920) (lf 3154255887) (lf 3154255887)) (node (lf 893009) (lf 108856349065224) (lf 893009) (lf 893009)) (node (lf 16443662547) (lf 9002956974950468698186) (lf 16443662547) (lf 16443662547)) (lf 1135014318951071772)) (node (node (lf 1564827) (lf 122604942032908) (lf 1564827) (lf 1564827)) (node (lf 6241820755) (lf 7674692288364302270476) (lf 6241820755) (lf 6241820755)) (lf 1056887) (lf 1080977173353726030)) (node (node (lf 25841409253391) (lf 12818677796) (lf 25841409253391) (lf 25841409253391)) (node (lf 138553297895580) (lf 1098999263142838292) (lf 138553297895580) (lf 138553297895580)) (lf 3260709) (lf 138546787188752)) (node (node (lf 16980091067) (lf 1098987173548294214) (lf 16980091067) (lf 16980091067)) (node (lf 57731273269289) (lf 936846584397054000) (lf 57731273269289) (lf 57731273269289)) (lf 3539297) (lf 116553870213160)))) (node (node (node (node (lf 1335443) (lf 138546787385384) (lf 1335443) (lf 1335443)) (node (lf 598021) (lf 1044949469739343952) (lf 598021) (lf 598021)) (node (lf 16846250155) (lf 114356457701424) (lf 16846250155) (lf 16846250155)) (lf 3408249)) (node (node (lf 3422724115) (lf 105012756471820) (lf 3422724115) (lf 3422724115)) (node (lf 8781650092566125297806) (lf 127550328537096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986667575) (lf 1099005860212736104) (lf 7986667575) (lf 7986667575)) (lf 954870335063883822)) (node (node (lf 10773348921001831055364) (lf 105014769303572) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1108007568553951430) (lf 103358119837716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445859000902036996286) (lf 131954482544752)) (node (node (lf 11216124835161333678120) (lf 936853737262678058) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1892581) (lf 134148203610148) (lf 1892581) (lf 1892581)) (lf 3440955) (lf 1080949679992406044))) (node (node (node (lf 11208351879) (lf 954858784957300782) (lf 11208351879) (lf 11208351879)) (node (lf 5436416071) (lf 122610311331932) (lf 5436416071) (lf 5436416071)) (node (lf 16040943791) (lf 7748542341442337062972) (lf 16040943791) (lf 16040943791)) (lf 13086670883)) (node (node (lf 1269787) (lf 14965571592) (lf 1269787) (lf 1269787)) (node (lf 5436416017) (lf 1098987168514752520) (lf 5436416017) (lf 5436416017)) (lf 16980599019) (lf 107214866546746)) (node (node (lf 22542605918217) (lf 120952655151124) (lf 22542605918217) (lf 22542605918217)) (node (lf 9224371956933029675162) (lf 115454224236564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293443) (lf 117653515862032)) (node (node (lf 11437512784544503578662) (lf 860290894866645042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 860261) (lf 1098993765584617508) (lf 860261) (lf 860261)) (lf 3211591) (lf 954848890963263516))) (node (node (node (lf 11476770955) (lf 8053653568) (lf 11476770955) (lf 11476770955)) (node (lf 1053962173398212802) (lf 3221389320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507124957392) (lf 8560280150977884684358) (lf 132507124957392) (lf 132507124957392)) (lf 138551552344080)) (node (node (lf 103914386186381) (lf 120959097602056) (lf 103914386186381) (lf 103914386186381)) (node (lf 12470512453668972429395) (lf 127550597431304) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 114852675792889672658419804) (lf 116561319460936)) (node (node (lf 15772016811) (lf 111063492804644) (lf 15772016811) (lf 15772016811)) (node (lf 68725987057693) (lf 111057922768916) (lf 68725987057693) (lf 68725987057693)) (lf 3375389) (lf 1080966172666970128)) (node (node (lf 1548349) (lf 990896933999181884) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 8117504232420335550502) (lf 16040927463) (lf 16040927463)) (lf 3424599) (lf 4295409704))) (node (node (node (lf 11745222795) (lf 119853210615880) (lf 11745222795) (lf 11745222795)) (node (lf 761869) (lf 127550328438792) (lf 761869) (lf 761869)) (node (lf 16309182643) (lf 1044946171472969802) (lf 16309182643) (lf 16309182643)) (lf 13086752808)) (node (node (lf 2214830097) (lf 891789698409218060) (lf 2214830097) (lf 2214830097)) (node (lf 7852499029) (lf 8560181039900245147660) (lf 7852499029) (lf 7852499029)) (lf 1007711) (lf 116561319559252)) (node (node (lf 96218744414351) (lf 134148203995172) (lf 96218744414351) (lf 96218744414351)) (node (lf 778327) (lf 91262686642212) (lf 778327) (lf 778327)) (lf 3211559) (lf 1135023662652096528)) (node (node (lf 16980091037) (lf 945866985240674378) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 103361341259824) (lf 62129453998121) (lf 62129453998121)) (lf 3260771) (lf 131948912050216))))))
set_option maxRecDepth 524288 in
private def p18076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46210ac20504290556087815482b3043c0ac45b3820a32ba1c7c37b071d070e10481c2825b0434096412f821a04ba0dfc209037d046e085811a82a7043c0a941a9822206a22d8c20519410846102821086530df4194428987020a222aec5b30ab9169e2d985b08aa316cc2a840f38bea03ca2b1c5f50ac5153e2fa854e8af7169c2bd45958b4e165205ec5e90179175e2f485d680b3183c02c46098c1e18322e7c60f0b9d171630785c48bbf188c2ef46038c5e18b22f2c62f0bc91676317859c8bf318dc2fc45378c6e14da2f1c6370bc5176e31b85da8b9718dc2e5459b8c6e166a2cbc6370b2d180630486168b4b18242d245a38c36168a2c6c61b0b19162e315858a8adb18a42b640078c52001a2e8c6290ba1141631d85048bff18e428245fb8c7a14122fcc6350a090e762ff839c8adf17ec1ce456d8bf20e722b5c603073915a6300839c81e715b407945678ad603ca2aec56f01e515262b480f28a6f159c07940bd8aba02f202cc54900b1001e29b80068243042c1e18120839f081c0e741cd840e0732193c37d064d0c4e1bf8312862b0dfc18a428787020a1a145c381051534661bd838c87130dec1c4438b86f60e2a2eec1090bb9341e08a8d0699b3083466c4cff820e33fa66dc53319b5153620b854c99ef086467b4cf988fe33e2674c21919d1303e10c8c0e8c0b083c3024cb186da32c20c1c20f03050626107818885470e1c151433b87060cea133c21904cd098610c826084bf086412f429d870e0a72150c38705410bae10d82ea83b308340ec41d7841a075a09dc113027504de089813685e7086c17942ed84360bb209ac113026908ee10b823a863f0e1418f41b1822e06c20b1c11502c508e610b8238846b085c11a4237842e08da131c21904c5099610c826485e3086c178434387060d0a19fc383067d0cf61c1833c86830e0c1a04cab843232aa11ec2170479341610d8d049a2f00cc11045998c46166268ac43b08b9344e24382210a8618625f2c09f07750b6e16d8be4965f127430c423d80860fb411e407f810601fc01145dd86f614cc1c642ef84360bba16dc2f9060a2cba075c52b06fe344c16d85e30bca18dc31785eb0bba0e3407583128acb16cc2b24d13818a12ec16d832687230dec1c84d11870a0c8a687c3e5081510d621b8435076d0d66081835906f614ac1c684a71a1b17bc310c6230c41342e1bd810306b20e3264bcb7705f6325a1ddc03301660eec11042ef88fe0bba684c53509dd2f9659882fb17c930965a382fb18490bbe05582ee9a0f086421083b683b708340ed4d0587060e1417543eb87d60fa428f4d0382b607620d3c111034d336626181da960b14d466c45fd84360bba2a3c5e90a8d16e610b83e30471162608983e5026d05f603b817c83bb08340ee4587841a130c0ee4187841e061a202c3bf080916160c18581888610fc1db45598ab216041378b148b0309b42ac455b84960efc1104559960e09f4582454d821e015c0ac45438bd216e229fc0a100620bf465f84cf997602ca24ec5e90ab10eee2dd81318b4e156a05cc3a90756133a029c3ed0a85009e16681070a5e0dec218820b00ee07142f585f10c6e183c2b385890c6a1534306817b02fa024c04a845308aa05441eb803900a6009c20a83bb02b2161c2c285e90c3614fc2fe8581000e0e7409880b9093a03cc28280bf096607720bdc4310416065403b817a9a03149c1084cff86f614bc166838e99fb0f0c0158cc499f7160c2b8415780ae055a2c7c6290b1d063e0c781990e9533e605582f2838308240e04cdb840a336a67bc06104c133d631b8588965b2c7409f8b2c99e717b42b0c62f0ac112f625f84bd076d33c65ca8bcf027e2a6209cc1130271303e03082628a87044c2a14b0f983e09bc6074b01960209c41378b0e960331b41408b0099df04fc5dd4ac1959e09bc5604ced89820db42784ceb8862063c22a429f870e021c14f4ce980c20992673c20109e53396567828114ad338e13e827f161d338658582811919337e1bd810919b60e3c66ec5af0be717d42f94cdb8212085266cc4350a3d335e1c1820d099a147a66ac305013e02d208fc3c1023d08b61ee803d0459334e08e804d809a15162b9862b0a89334621d8460999f00ec0274ccd821615c408f4ccb8986147a276c53509d933263038574998f14e42da430389ae0c0c2444cc582160482303c61b0c0d330e26c848899830bf405080b4997f0f2c0904cbd81420b9265dc5770aaf18242ab4cb988721182302c43b030d17562cb86370c39119610c85d488bf117c28584648bab10840348262853f111414f4185841e061227ac387088a0a8a279c4f30a0e13d22e4c387053d17062f485c08b7b18a42e445398a7216f22c1c6290b0514f629e85d48b7f0f54115453b8a7618122c8c53b0b7d15fe2bf862b0b21060610781808afb18a42be4cb7812e32d62f88cb38c1e1532658c4c1019a0cfa657c077032202522a1c0430275084e10282128a8310c4160852f06fa01dc083838f0bd617c42a185410bc615343068329012609cc2294cad84fa2b2a655c0c9019a099208ec10b023932a628785070196076a651c65b0dae192c0ca869a8cb7328c35381910cb532966528779194f220416187748ef30aec15f82a70ef1329615e82c1055621da651c193033a1912650c1090421) (ReplayFast.packedGroup 6 0x232a50ec05f02c5264e071816891bf0a1411548cb948a1474287845d04ee0b5c50e456f9326239413788d11b3215bc20a88c68adf09bc468803708e215ba2dfc53b080515be1078135026e004c1d488d904ca0cac13e88de806f09bc6c781110ade16444c5820f026a04dc01b80130752232c468826304820a142df4d8f93160f5446549f784de257a4c9c111131608341078993029a04d409b895912fa25dc01b801307520eac1e9824b02c6254420a826f12be098c14285bf0b22367c2b74993931627dc4c9895913e626b61258035131604742bc85730a8e14ec6c7844d1359363e107840307a604e401b804e9327363c4bb826f12be0f540888d9912a210544c9856908ce367e238896b041e09f4140896f11e60c2c195806105e2099400a83a90271264e01682450076264a6cec02b1b1115162a2811e9b3700ac2b8811e9b3308341078d95884201a40b149f793ee25f46c7c035132b092c4ca4d898b7615ec08f4995807635ea4c9c547009d2646015811e931f127405a4541818a12ec2a045458a8a013a3bcc09f1b11103e207877910ee0ab43b9498b841e26261f680430271261e0188d8884bf083c12f82610752004c09c4983802601ca48ec57b198907b60f6891c93030a34232422787aa089a0f6c98b03da0c144ca494d865633a20f6c98b03da0c044c741ed93160bd46ce894d006207b44c085710af2163c24e80af132206dc0da8987130607840d484671312124a4c8cd9d129a00c44c08579093a02bc069848f13160bd41bb498b9b3a253401884cf1303253401883cd198923062678cc483db23044ca894d03da26441e08d94918323040db89869183077c0b7898b1306083410788c1038e260402f81631b1e264a460c94d03da264410688c10fc9262e6c9898b129a07b44c883c1123a00c4662857905f63662460c14d118107b64a681ed078e264a0f6c94d123a00c466285790aee16946cd89951b3e36646d0898903da07f44c3498985ea034c6d2898701b2263c4c9826f05f626244c58da786560dca6d2c4eb06c6263a6ccc49d1b31367e2688d9f1b4324746cd8da11329368e23b84929b430bd41e7849308ee0bec4c54d9f929a24740188cc50af212746ce80b29b3336646cec0a1013e262c6c989829b3725346cac91d006233142bc849d1b2a260c04f83051b3325346cbc031016536564a6891d1b2614fc4c54d93841a157e055847f036103762af80dc9a3701ac68d4d918c0e10aa6c7c42104de26226c6c49d0165362e0e381a888fb11f408e4d89816632ec08f4d87806202cc65d811c880b09041ea84049b0b0c5c6c1c3e3047511f624386010aed0ba6174831e88f711f423d4d81897213926bfc031023115060ca85409afb01b407f80da9acf142428b845c8bc3041c03c8d670721176e03c85e10bb6173c2f5828b09f235c26bdc04f0a8a04726bcc0d1099a0cfa31ec5250c7935de292834b071d35d61a48253055231a26b9c5331ae1354e08382b71aa535c608382c90721070e24f80bb038530261218c08985b30b456f8149178935be1e682209adb12642554d6b8ab209c41408c7a815302a407e47c386b60d741a487c29ad3032c0f880e49ab7083406580fc9a9b111404382a08b5302ec6ad459d8b3a16a23b7c1f91a99103e15482c305761dba206c40d073e103a675c06d01fe0b0c6758d5f996a024a2c3c0cb0b0d02562228d5e804f02540134d67851235962e785f08c7b346431e84e29ac701fc0c34d618436086419e4d5f810e061a6aec0cb01cd356e24f81c08ac7158c2d04cb7810e32da6acc63d1a3133860848ce09aaf17942f642138426355606d85630b5d354e03c80929a5f34bc1104d518a6a3342690c5131a41161e0ad85869a77030469d4d4f818e03240114d3b83ca34ea2e6c5e50b99184e1ff80490c25353606585869a97128428f4d4984a610cc144447b88f6147a6a3c53b0ae532ae65582a29a7f032c69f4d458182078406d4d2383ca348a6a1c0770322024a6a0c5eb071533ae1af8525071d05f60ad85070a16077407a8d20812b17c43048cb30bd633d40cd8077086233ac0be81470129009e0ca80269a7f056c690851303b934f60608d3b8972073269cc1090a660e4269bc38501f934d627286030b5117162e285f09a67030406d85610bda0e2a698c11d1a5f15ec2dd4d2d8976094c194442382be108a695c07d051534a626683429a4f0894692c49f01760c52691c0c106be040c2f6856100da036a690c15b0309347e06283289a3b058c0b54d1b82a205aa681c3e502713406066834099e70fb411d4ce38b5e17cc1c8454f8a9e16ba670c5330426337e66e838e99ab0f3c2054ccd81b633cc1c74cbf885e089414546118be6184265bc445030932be035816a99432a8c1828a5e8c2702543098454960b14f42db463d8c0617b231dc147173518e62d785f30bb918de1668cb719fd18d607985fa8c27154430944638872118a317c52506be3462316c43b0305009e10680268c570f24666454186921502075c49901d516161078584871b14ac1c6430387860c0a314c3cb1985188e1028cde8c37338c670455b805a156a30bc4bf160905f6105817c8c1f083c681418f8336063a306c2051a0114fe085853e82af105c0ab45f5806232fa08fc10b023d17a60198cd4834b04440d241198216)) (q (ReplayFast.packedGroup 6 0x181c487858f0b06227c02a826f11a10166137890e80a300dc086820d041e04ac094856b000e10440288162800b04c4006800480ab169404f8037038e105402a81a502aa049412c4055813e00dc10181c7082a05540ac81a903d207ac0d2842b02f205dc02a846d08de14c406b81bb0c6900160dc800500b205440b44059933236644e2826f13a1001601a83cd198a15c42c7858300b201ec4e781c701aa05540a9839b000a06a206ac555006d01ee01a83cd198a15d430385770b4a15e424e85710b1e160c01b820d013e0bec180807b038e06942a681a90736119c0aa8159024a05cc0bb805501aa03cc3f88259841a27cc05740f389a210ac0f58277088e035c07982d71155035612c80d5092509661d08a3b141a253451740d589a207ac06b88af01e501ee01a83cd198a15d4303807b1b3223e420883a907420ec406a8d99141a23e41d083a90a3a143c1348a210816117416b40d581aa134424940d5885609bc22389b1089a101c503407b86020bec1e689a1134611dc03d849309a2269406a842b04ee111c16b899e81ab1044209894d133901ee1d0894d134a09bc4ce4059879a00d42ca8615198a027c01b810d0406083c2b88579093a02d406b80d50b46078442588330376068c09581290ada001c208825900f623e402c88a50acd168e01b820d041e168a30ac037041a083c0e385a3908e20b409287e88b2b00dc106820f1382247c0e3882d0aab05cc49045538a5a12ac10a825f8b4e189a098c00d11e604c448c895712aa03dc04f80330372186406980e7015e154c2aa858f04be1654185861512d625442388d8a84bf168c268897704be25440e381ea8b2b22d44bb83c5013e00dc08681c7082a18ac24983a1079e25cc1eb859508e225ac4a689f68b2b06a42ca856a8c5700cc04f846708ee06a44b5859305f6263a30cc48112ae18ac01b820d041e071c30c87a50f5604943c94619838e00dc106820f01ae035430c8827105620bc0de852d09561f2c45d86270286169c10a4619914600dc106817302ee03cc42288490a5a08543ee88bb0b56051c31084b081e700dc10181bb024a03cc2d7820d0fca1fbc181c52d042904c600688f312aa00dc0868941060625ac23880a5036e24644be8033079205944bb8951082a04c42ec856b05c60f4c1ee827704de0c444ac896512be0a3411a4303928206dc48c897d08d60f2401988f3006e04340b2897712a2105430c830312de04c42b583dd04ee09bc4ac896512be0a34030832b04c104c604f81308c3300cc04f8d8d0c3125060db8919060a25f245ac95111f20e841d8849284bf36644fb400d84be00340da897c801b097c006862b92a218566cc8952801b097c0068976826304c4059400d84be364c4b58469116a23cc3158919041a06c400680990032005430a89950606255c4a0896e92a7257c13789768c2b0be42348037021a185430085830ba20b8c1728311064a26b4674895f12a6055a4d6c037021a10441d4839d04760f744ac462b92ee26b43158918935b24641d88d9312d60be423489ad0c3226d424449ad88d226b24dac4d90366255a4d6c2fb0bae0b94192826f19d2257a4a9c17312a5231e2be812e916b097c1e2897684bf0f3412f8d93006e22d44638a2d136a26b409e89b8935b00d44d649b5836a292a463cd93118e0bd417d8301060a28cc51483cf08f2124c2758a2f04de29144ff48d9801a006403948c7806a236446388c091b3364c10689b508ce11a40d88099006a00dc05985570aee236409f811c936b00d46c980370366330c09e853f1369330e106811d135a15e42bb89dd093a180405b848903ca27ce0f387e4916b364c0da894b0366249c49c846905f200d401b88b5027e04742bb86010c5225124e7c91f13833664497826f1289231e04c88c6935b04744cdc2fd0142133a4cac2fd08d2330a4c5c173033d23e6106820f1439097e6c9825f1272239417c81b51295239601a8037028222d46c4855a84bf00d401b81411b26047c2bc849d0a862394182855b04be2362472c035006e050408f8d9311ca06d451948e58af2127405082fb0165237e1228cce91a323e46cc890088070f5420141ed88ee17f201bc1ed041e162401b48cb8762058a463c0a1041a364c0d88479146518ae04f80a112aa364c4b5456f81a601ca025c11d0af2151c0254425861217f201bc037077e0f344b94037806e07b2202c03b0486013a12fc0a10165095619582ea82230c145f240378ade262c212846b119604444ac89f3006e05344d64037931627cc137803711a210546cc899a8223232c202897711ca00d412083d508d6044401d814d1b36367429c856d044208ac17f82f9050a095451d8a2f141a0cac12f4405919609041ea846b022208341078405117600ec09a813700260ea40b18951082a09bc2b4895f0b82237c131440588d608341078405029a04d409b803700260ea420a8163118d10963158425139d250607180728c5710944ca44839a5e0472212c20d041e367c09a4405806a042c12083d5023a18ac2bc85730a8614ec11084050806120c212856c8adf0834107856f128226544e08d9f802a06c41d581369383083c09a4995931627044aa8035119205344ca4d8f82c605a2522cd9902d1250610689731496273c01a8d9308f206c4516809912820bec460456f8ade) (ReplayFast.packedGroup 6 0x12ba31bc26f04fa2eba31acd0d0721176e140826f15d5069e04f81a689ab0e8c1cf813b002a06c20d1c4d50345072629181c885670acc2ed45e1856e17822cac1030b29155608385548c5700c408e41a5841a069203ec07d1a91188e0fa8d3e8c33031469644a1820a350a158c2b1197d0e361bd838c85d31284174458783ee161a2fac10b0be916c629985b08c2b0e0c65843f785fa0fda308c32b04c9181e1ef83e10a3d070624d81c083d3056c0f4428b871e359414545c1819a0cfa2dec04101f9168e15d82bf057a1e12143c079056e0a1a2cfc59f0492092c1218c588b3f167c5668241156d167e123823f157516561a68d188b1f09f41378c408acf10f41db4555832a01dc1668d5f19fd133e2998622890f019c199826488fb040c06d446d82023512212c52b1ad90fde0188424834f11ac0d343f58142361a133c26711650bce13388f682af042c2fa8cfb02ad09ae2e08578847b08f41c28387090d08f61f8826b047a159c17d8555029a0bcc4c3423d847a1354236423d870a0e0c10d8cf9047a0fdc1828555029a00ac3bc42f38142027c179856708fe08f21ebccbb1b2d0f561c382d0873333141c9c579093a02ba179c3850706026405082f30acd08f61c283870b1d084e1ea83d707ee08f417a830505f611b41098566847b0fdc1ea83d707260e141c3839908da0fd423e823d17ca06d44c2447d87ee0e4c1ea83d7073211b41fa8be5036a270a1fac3d507ae092c2aa439987ee00cc267839307320fd21fbc3f104d50fd61fb8d1304420fd469843f787260e641f983f708f9163e4e1823d1309159e1c28387131a08f44f64555870a0e1c467823d1189153601a8482899f0e141c384ce8a37043c0b98156859f00e46bd426b9292099c4788383070e146c13582cf126d146e67b89328a1b041c31b44d58612084a269c30b0425099e2698267195d134e1408271142104be1eb8039028e04ba267c3d707aa121e4a7823d12b911be08485330c720852236c385070e265c11e89f888a71844229446787060e1c67b422b807a0f74115442588d20f6466042cf8a3614341c3845d059d108668684ae882f034c20b425b84b6282c1378a4884cf0e0c1c380690842099a20bc4d106e9104631084ae84070e141c1820287b32cbc244439784060c3a12dc383070e33dc4868281149109663088454845b05cc097421388ee3412101c21b19f107a626680d103b9072e0218cf283930dec1ab8485071a06f668684aa837707cc66c41a58a6a332a0d1c0a9084905de01e812e82b324742ec415387ca04ea098c4c1067504b62108264825308040b7410d829e2e7a06ec371019a0dda06ac37106ee015e066834280ab05344c84051836605ba009c10b0bb215ec2fa400d891e13ba003c01304c50016098800d000a015c0dc80dd079a00d417a8007124e015404f85710af2174424e80b505ea0c2418689dd01aa277a003c035079a33142bc849d0ae215ec06e8051061a001a028c4910b1e0bd4107809f016a03641868309145211c40d481a7038e07940f089a300a220ea06ec3cd006a248c4df8cc50af2127406e80d9061a273206ec2f5016a028418489ca81ab0d4c03d40578262001417a800d00ae23ec0ac88ec80af04c4002800d02ca0f3401a82f5006e043410181b700ae248c450891f128a252c20a846b198a23942b885770ada18041ed83d90912121c26984d50bf218742574057836e0f3401a82f5025200d401b810d13a2274c2fa899b139609f418389cc800f015c49e4005800a04c4006800711da003447d80d5036e054c48a40d5860a06dc48a400781aa001c4918305036e274a003c0d5000e0c0402bc27d1289001e06a80dd025a05dc17d8305000e290451b8a29079e11dc0fe8492800f0c1417d809f01ba0f3401a8037021a038c0d1811d0ae206dc51988e90072001c02b8da71425068e01b813d036e26f20bbc037127a06dc4a58177027a24820bbc2f912720f3401a8037023a06942b8839707a60f742de8929062e08d411d8285002a0bb4192832b125e015c12d412d806e05041eb812d034624f40bb81a5879a00d401b810d08d60be408e89390ae215b42088417129a24ba0d1c2ff02ef06dc4a5412d860a00dc0a083cd006a04742b8857d0b0615ec09641558202084a096c03707ae04340db8a4d137a10540b9856b02aa068c09640dd82ca247c18281b7134d03560b28035006e03744cc891f02ee05944cc809f079a00d40ef8037198a26942b885790aee163c24e8601016a09f44d181a501aa269a0d2c46b034e06a42448487037a34f426a84af0c42167a06ec0dd006e232409f820f135205cc3e8417782821de206ec1b701ba056604f83cd006a23020a9c035006e04342fa812b813e133a06ec3cd006a077c01b810d041a080c10788a1129611ac6628945124215dc2bd841502e618042b5882d03f612241ed83d90392072c3d4827d09aa17e406e4129813e230203dc0a500f503ce1e680d7806a331206ac0e309d60dda03dc47105c90016098800d000a26fc49388fd006a0f3404f80550af212740598927060a278c17d89dd08ee0c044ef89e1006a0f3402a85710a7200dc13789d704ee087419589d919ee0bac1468311045a275202ac037023a04f44d540058262003400288fb11da00d41e68cc50ae215e42bb8575093a))) (q (q (ReplayFast.packedGroup 6 0x2c1455bc37d06fe02841704a95807608a2462c277149d152617a89d6813b0424462409b813a026c04f8548825b01a40964a8d80862a52258ca8d049612c254ac3ed04712a3653f824114ed2a261d483a10815158e0608d3b0ac635f2542cb7504da2d7a2c5c5b907c624cc0218604833f162c0cf499b88ea11cc28f45318a620424163899a933f06744cf45018a5e2a1222ac50108a92a1608382cd072117a6035800487b30f242f4846b07b129c621880770c25064e0c987d70e8606443ff44078c0e101a0c9ca71033a064c3994a718f9a065439c494f8396061c222894e94cf20043a2819d1041294e0898188934714a44d1439380620e4c08e4a4d88ee0baa525cc1b06022cf2524c3ab080d29161d58932847708ec02085c89483092c54e4a3b8a26141c22e4a3785821e0a519c1fd09e528be2968a2d8212266a1fac5130a0e118205bc3cd05f60fd2058c0b7000202c23c9c1e30f250f9e10b83e694531e5440181e50fc9288618289d687ef0f2c1fb40eb868e03aa1dfc3cd077d21c6295887092ab14a44aa4433886634aa47bc4c111ed184e16586129427085c4dc4a0b8a26142c1ef84ef091e102a1f3c3e7076d27fe58089f784ee09e41348b0691f7201c1608804828323ec0a049f393ae2e52444c2bd11250a9e15e82bb054e22224e2cc9905f62dea4e1c9c513862caa4e2c2f9060a2c924cec9c5133a30920a0cb95183a05045e748fd83fa3422416c5130a1613c20a3c8fd028e053409f8be687d30fa409b44538a5e114a31dc82d0c7527064e087fe93c71fcc267880493c32a840a68b9c93bf2f8c6778ace93ab27545f48bc5027e2b7a4eac9d51502050454749d5829a27524eeca53048229624ecc24b0486319247eca8b14fa050456c41479782051c5c148f9822a05a2416c8f911fa20b24ebc0f3079a00d4697404d829201324eacb87028e2f121ddc0a105f60eea4e9c3cb18612746560826904ee2b1a1dfc3c5077e2f124e7cbbb04de2eaa4e6cc31060a2d124e5c9cb14ce0be453749cb860a0bec56b49c385f62efa31dc63b153e270c539463b939618ec5bf49cb829a04fc5ea49c5860a30924e1c14d02822a12244c469091126b64d68249047e2a524d6c9ad153127063f681e10f3d26fe4df8a99049630724dfc24704922a7a4dec9bd153e090454a49bd849630224dcc31f06450036289850b09de0034245843482ab07840aa49b5849229aa23fc03b00722f32055c47f015526c601d803917b526b61218c029357133c36449a99816090c55049a7891e0f424d2c1031a6505560608154931f14b44c7821493470fec22a49a185f22db24cfc5310429267617c8b3e9337338c66d499984862bfa229c453071507760ad80cb03ea07724cbc15b03ee05a24cac1b1037126460ad81ef02d118d61008cec884b14ac31a842491e30b0c08388f08c7b12141ab863c8ab3156413f8d6a925f01f46b2892e91e301b4478498f84be12b24c6cd9502d5261e32b86a503221b52438c52d10e117961a785e4930b07bc0ee4983819607d40ed49498c06137a047c08f071d08be2898949045e10d2210c52b084102ae05582f092fb31741218ad08037006c0b4422f83fa003201ec03d045d25de292828a8ef3041c3bc47ab8a5a1eaa4b9c10709361de629582c90ef125be11980448037017c039400f801e006c039493d8012260a36ec93d05520aec36e496b8a2e0c7a4b2c2410805257e0fe816e90e3148c438490d86be24324aec1fb02dd17162e2824e92b314b410847af83c61eba4abc4291939175624d86390baa06fa4aac52b0a5a21b24a9c51302ca076c20d41198056334a026c02b009a046220dc41b02c525461e78926929f0f9c11a494983fa122c6844945822a05aa4a0c16d03b6058a49ec6f3054e1b9249cc41904c501761218c5e80b7017402d80fc9267010411c485790ae1b52497c2a9071523c61ae8ccc884323c424c842092532a240a48b80908f0fc431c45ff820e0adc1c845e58702186425d85e48a93211c2a445e58bca17fa493c3df080d159e2208566835b06b40ed49238a4612142554921819606ea2bfc3fb0c7106a62bf81a889ef045c10d847f076d12c61218ba6895b12c427b84ac921f1494487491f83c612e448ec48509c52466479845e8113022407e491582061ca2487c35b0711173630c85cd00f9215e15482bb10ad24366ac8d8091fb052c09e8a8c91f723ec5dc813d17c123ee0a58145170123e60a7814302922e1247bc36d1a0123ce21c82d091e314ac1c848ed86860c1c1bb48e986ba01b4585431381760c4a472c52b1041234652b824b1619233e1af81e70f51231e463814f029629ea464c1a10381231e5dc8149159923162998cdf0b6123062978390917729ec1258bb89147228c567422f87ba08ba067c0d1019e0bc245ac8c70ae122ce56f824318c522ae6c885749147090c62d408f996a023a0bbc3dd02ed212e63f82711631162e2c585730239183608081e70c1921262f18618801b144c285800c908f16640e048458472020c0c0482f95de09c45d946378c6e2ecc1368bc2905b29c40a28a7e8fbb1f7453d4827893607223f4cabf04822b823eec243174917162e28390882314b40828211082216aa3d5c1090ef11e9608487a48f53177466e85b08f4b14cc67185b08ef310841c846398936) (ReplayFast.packedGroup 6 0x13d23e7c2c10852114a3e5c0530129176e2ed882e8c3721940cb877a85fb0bf430d463d83c618f22cecd3b0b3a18323c4c5a311f51e0e0db816e8f031fcc0c887ce8efb0c841bb475383221f2a386c8cf0f2d171620085c4883f0a041388a0c83a3107c0e881628dfb0d6c1aa881088671f3421987f48c63233c392408980b6022230ec8010fde078c41246118f16065c43a409782b6025a2f3c1990ec5173e0cb886c8b9307ec0744183812a24e40c145ad83f606e20c1c465030516ae23b82f08b2f299c2cb819b03321daa2cbc789032e21ca2a6c77d101e065c4334531833606743fb425f864a097a28ec51d031a062c3b1451d9066065c3a7418f831e14740c6818b0ed114763a98197106d143e0b7805f02d114061e6854c856301e41588d650a01140e29a8d1489ff0cac05544a9861612a2198c41d0662099227dc28d151913860968cb704c11336031829104c1131e14282d084730a3411c44a988ee11ee19582f081b703040f280da88c7118c3a3819d1005118e0cc819b0ed90e8e1c28d4a86530eac1d1840a82cf11ec0d840ed84a612ec06286190652179c07685cf0511025e0f7816681230244076809688ab14a42d585ad0c42182422a84ae88b70664298444b8692094c194c38f1aae0ca20d6c4c70359110e0cb8cda84b30654218852f0a020b3412c44078502324a17ec27705f90ee613c828117750de608a8a52863b10d422e42fd8c3609e413a8b1485cb0e141c380fa854f0a9c1c1838719ee28141378a3e854f242c1408a3e8533028417e825f88d20b920e3c8b50239070610784430a3d03ee1f1823481df0e041bd80ef06fe221c190888501de1472078c06304c503be15380ef061a2b32077c2a701f603bc1bc8acd09d20374504832b064614240e3831e81df0df41bd887f053203ec1be837b063a03bc44e853510d6097c44c40ef85320ee431385a70c3a165c07d837d01de03c41bd886b0382256218ec299077203ec153848109fe0df407884fb06f6224c29a889d063a21aa1dcc2a70902140c27d84aa863b187430f85970c0613840e0c1df03ce078c3e08855195206840e0884c84bf0a9c240850301de13ec225844f04bd0a661be837b1135071e28788c481f70a9c1bd80fb0f022b3414c83a3038e101c18683b8838f0a9c56680fb06fa0dec1de82a7159a0c34153829901f60dec0e384390f05071e239847906f20dec4cd8cd71b3222944538853038e0c7214ccacd0f0203ec153837b054a116c254830d0dfa118c2b38b0704ba0edc25182991159118e1bd80fb054e2b3418682a5079e118c3c144a98436086410b896a88b72b3407d8407854e0df41bd83bd861a2242095cd7f006204aa19ac6310c42248a18ec1b711510a6e06884cd03b503ee07d837b06fe087443e429785f628c207dc37b06fa03ec43f80fb06fa0dec1de425f842a097c25440fb85360a9414b8299063a0a7412e8219094603ec1bc82a713360a9c1bd82a5080e0edc1e7884308b6220218ec511063a184214cc0fb06f20a9428f83350532282219ac31f066a0a7214dc2970536282214bca090b921c3414b832b15991c362e48a09054a0a8418d82750e1a09dc457470d86f2147c1988b048b930a9438685c908720df41bd8a368e1b086445082a505ea0a9c1be837b0e1a0bc418b801f0542159c1e7884310fd249e1e78492915b110411882a09087091c575470d854e12041be80ef06f621fc44d870d041e00dc6cc88a510d6210c0b98247131d1c3615388a106f60df438682a5052e0a84118831b04320de428f841d076e0f3c22d88929143249c15388ad08ee0de414b88a1133522b6153847706f20a5c4cd82fb1159249e1be837b054a172421c887f0746249c1238b0a959b09dc5664a0984ee2bfa308c0f505320d0a108cd3504210a9e1be837b054e18421d0c0f506850a9e15383a0911713041a1488191020b143b94889862e0c8a43bc0d11a510e861d0851d87020dec10e887687730a9437e887b0dfe2c1c21c888887430df41bd878107420c8444843a18f020e041bd888b054f0a941d082a70f020dec1dc829d042e2c1c203c6e3057e19521dcc3a1054e0ee41bc850b0a26147421c8407141209bc5234b0b84d22822583c29d0b920c5c11880f5098a0d0a4b5c96b0539131626284c9076d0a9e13a82a7160b09dc51e4aeb847e27c244fc3c915d50a9e153878186fe0dec43e82bf0f01224e15e8898854f224c153889f00ce099214bc517052e0c7a51bc899058a28da462c29901f9227e44982a719d20994031827906f2227c07e489386422314195889305f209dc518489384ee223412488e6911b0dec43d478391260af443d42a788321e0c12e82a707020dec445c32111090a9e462838106f6222c242888d07020dec1528877054e14d4230478386fa0dec308c3bd10fd0ee613b83b8877b0afc3c142eb862e0c1c195861107620baa1dcc247118a0ef41dc8aeb0066251a1dcc3b915ff09a450743b984ea28c451e832b0772251a577c317140124ce14c8932959b09d451e4879860a02c21dcc305060e0ee21d0c8c5159a0e821dcc37d10f10e8613b83b912f200d4575827507412bae17c8aea874309e413483a095d708845828ad687430e8451e8911141e25345184ad786fa0dfc23482de959b092413b88e6844f0e041bf82269577)) (q (ReplayFast.packedGroup 6 0xdbc15ec07312bd0ace21c845c855f081410d8491061d0a1e2958594842b08541638720842b0a9415788810df1081610a86eb042a1c8c190870b040a1a4420084990ef2197a10ac2050642085414386850d1e1a0432182c90cf60acc341807d0cf2191451742878d720a1c389834b00fa11bc0cb865c850f0e941d682870802102c190821700fa0af4152859e857b04243d5842109361ad2143c287021201f2143c6b90a4a1b841a58d190bee169c03e84430c99085610282150cd2198433a83210cde01f4200810908b6108433982a5055e22043354215840a233c03e4205840a1c6c1d283ad08160852112c19b0c250856372868b080219c400e80110cae012423e807314b1081638d871d0d721c3c25b837d0d5a148c10282150e32139421485f90dca182c1fd82bd08a1085603e86b90e1e1ab438e852306421c1c372868b080212bc31385a7042a041432b42158dca085432b8987050e19e4379821704320a14129822505a2314a35cc36b10990a1e1528881050d1ab624d86b88d3707c46ae467f89361aea333c9490bd9192e25c84b70d8d173609e8a86840b081410581dd0d49139621784310de619e4352447d80da195a1c5c06d0aa903e607c851e82370f3408d42e786fe0df4173417b87e211720b6c533092a1444253848111f9030e104820b0d25023e1a485cc80fb1b5404786db02da04c436980c300d6077403e86d70d36192c1a4855482db030c035807d0dae192c0ee869b068a155436a40c38daa01f436b864b03ba1a6c41b83450aaa192c04786db043605b43698615018505b6325816d064a077434d807d0dae192c1a28cff0bd633d40bd8151011e1b6c1b985410ede1af20b6c08f0db60dbc061c06d0ccd01f604786db0c9601f427283450daa041c356816d0d9e219407a86cd071617b42b084f90da60874368836f0cce01b4061847d03be05ba27cc2190436222a0b6c64b0daa1ab408384e5068a01f40ee869b02da24bc369416d811e1b6c3568107068a077400e83b30432086c43b861502c61af4333806d02da077c69944e5906e01f604786db0c9600740088073040201f4368836f05171244279407d8db20a2c10c808f0db623dc369834f0a6a077434d86d50a56041c356838f0bd6172c03e86cf087211741f887790d99023e27c86670d7e1c7c047884909ca0dac36884850db1139636986bf0e3e1b5429281dd0d36192c083838f0bd6172c272807d0d9d1396272885710cd139633f84e490cf13e4333886501ea07ec07248578d7e219a424c4e50d7e1c7c04784d909f2199c10c81fb0b1d1c7e36a84f90cce0d141a588748d7f1b5432586ad854a0b3415b86d711021b3a047c08f0d5919fe21486d6811f192c27284f90cce1c7c21486d706d61b4c36a85250d7e077434d8107071e17ac2f685cb0c0601f427186cf03be219407a80e50daa077434d8525020e1b3403b806b011e012433f471f8daa149427c86670d7e077434d884d106e1b4c035864b020e15541c786d70bd617b42e5860309c6077c03e88990d9d139638f86d709ca0a94440885689cb1b541ad871f0dae149427c86670d7e077434d8849109a1b4c44285eb0bda172c301807d09ca1b3c0ef889990ca224e07a80e69103085c10c8854909321244338881110b243c36a48818daa0d6c38f86d70a4a13e433386bf03ba1a6c2f585ed0b96180c03e84e50d9e077c432886b81ea0392433c06b0c961b541ad852503ba1a6c03b8107071e17c46598093031a19fa424c4f90cce1b4c1b586ac8e3f1b5442483450e3d212636a84f90cce2134369834b0e3f077434d8431088e192c6518107059a114a35fc219043612e443344f98daa040c292836701a6134400e80110432086c3258073058615641c783750bda21dc2b084f90d791ab6368821d0d99137e10c821b0d7e21dc37042ad855a1c6c297871e855b14a42958718851309bc63441318432086c098428785860ab437941dd8daa192c33c86cf055a086410d810710920d140ee86d310ee1af414382890db6149425c838f0bda158430186d909f2199c1b586d1090a09bc26f44f980da036a145c49b0d590a2633c828b05a23542143c849068a192c08386790d9e0ab403c828709f20a242e58d40850f192c33c86cf055a21241a28079020e22041c7808f0bd6172c4358286910319e410c806b1101077633c821903ba220616889fe83bb192c08386790d9e0ab4145801d002201cc0ee82d119a1212633c86cf05a222020eec3490cf21b3c2908507071e07742f588490d79220632582ad003a004410c8d750da62134333807311d121d642686d285171b5c32586790d9e10bc15c807904321b5416a81070a5e0a2c43a86db06b625dc4ff806b10d6023a43ac6790d9e086c30a85870da61af41a480ec851714bc3258107085e0ae403c866706ba01b4047828b10d7090c366450d80da143233cc4450cf1219e35e84b710ee1b4a159c2250566349a33cc2170432021c15146458cf2065c0c586448cf3190c0c8867890cb085c10c8439054500861da83a50926008407380cb1329215621c829c90a714444dc484d819a3582421c361069e1c52417c82f0cd920de10c8558905f039c06686fb01961b0c07a80bf0dfe1b443288533021212ec41786ed056e112a417c21704320a8c22284390d3e150438044f5810e) (ReplayFast.packedGroup 6 0x342424080f70a6a116c00e83b302d2058c21d8d150a3e0fc424a835880fb086c02b8205042e184a02bc027002e015c10e84de80af009c0ca837d008e015c43280f500ea085c33c8027002e116c10283b5074a00741d98011043614ac1c485eb0be232cc03e849306e226e424a80c3011e01ac03981390d96192c32481630d2e12142fc8107012605d45fa408f811e0be41388b1680fb116c29583890bde1884023814501da01f40bdc4c303ee342203ec679002e192434b807d032226aa0a2c439070e005c22d82170436125424c81a5063e1b12076c48108b614ac2554057808e005c22d820501da14ac1c485ef0c42051436086ef00ae0dcc1b8817b09021ac40dec49b095505ee26181f91a11015e22d852b004e05ec37c8485096e015a0bdc0170d82011c29a84c303e613c20a2c45b0a560e242f786210b32094c0bd86b7002e1b1c22d84fd0a5608141b98371124201f40d08639037e11bc0a2868682f7005c363801d0022086434d80731ad504e60fa80e681db1c3c12986f2808f011c013821d0dcd00860768361004219da047c219043631c41388b12808f009c00b804702f6023c0de81310d8e0d3c09c408f82f6011c013801708b608141da83a50926023c36541bd82f6011c1a2801700fa1b2416089aa82f7011c1028219043621dc0bd81bd039a0dcc0da8920839b086c4ce8026837b05ec10d821910ee08141b8417b804e04e410d821910ee05e20b6cc1104de308a09cc219017b30a41378c12811f12142148c30808f011c10d8495040a284a023c45b0a52009c0b682c1008e0d541c483250bde188400b845b0a5212bc1fd84de808f011c0b6845b0a520b040138179071217bc310807d033a04e4013817908b6081405e808f06e502f605e8481095505e61aa834f0e1d04e6227844d08b614a409c8481094e18942f9838902db01f40ce86568273011c10281fd09e60dcc03e819d011f023c03e85870cb5023e00b8648808f116c2948027040a0ed41d282190436124c023887710860dc4047871d05820e242f78621017a113425740bd843611f2047c48512ad011e1da83a5040a124c22d8529004e005c10c86c90d960d6c24284291906327402b837109660cea013c2050dfe081400b86c3008e1c14047870108b614a405e866d0436086443b86fb0c820a1c16081f70272009c34f4139840a005c36180470e0a023c380845b0a5202f410d821910ee0dcc37d86790dda0b546ba40bd817a161c34f40bd83f2034c41786ff068a0b041c48641004f009c328408f840a005c36180470e0a130c29a807d03ee34242788481068a116c2968205011e1bfc0de85dc808f081400b86c30436086443b84d106e21564023866d03ea20ba023c01d002215ba00bc047040a02f400b866d042e086c0fd882f0c260dc202bc35b04d209bc333890e802f116c00b836100fa015c3568523066a247a02bc4b9021218f2010c345109a210a00bc01703be011c05e8677040a015c1b88020802f005c02bc047017a19dc10c821b00ae08141a58322802f011c38e80470e2a03141be80bd0cee05b422d867f040a1c14103852b068e05ec2f585f70b3617e40e680170b4e16c40ee4017802e0eb4355813902f20dc40fd8bd882f714ac1c482150dd505b610c821b096612ec02b871481db0d9c1b1870481d7163c621826d189902f600e801101a601cc102804701a60ddc41b4047803a011c008821b0c2a0af2051c219043631c417d8b5a811f116c10280ec808f116c0478535008e1c3c2958653020e02f415283910bde188405140bd8e1e116c03e852b0ca6220437785ff0bee169c22186868147116c387852b040a085c10d89b90a2e117442386b6808f0a74047807d040a0d2406284bb06fa081c10b81090bba17ac2f885e31966347c30c8257055219e4432888100ea0a9429b80470dbe1a7c3288191094209cc4d44047897603142ee85eb0bc60c9c05185f1196617bc310837d0a6a081c22d8205042e086c07582dd137212540bd863f0d5e191c349816d07e60fe42d98569008e02f2154c4bb06fa14d4103845b0d62126c0bd429d840a1bfc0cac21d0dc905ee29585dd0bde17ac31085f90c7210b40bd40ed89361aca047c45b040a085c10c821b011e112407687010e321c44075870905ae25aa076c08f089219e4156820708b603b41be84bb053a1ab435284e50cae14140ca82c50c12268c372429d89760df433c82ad040e116c10b821906920b041c485f3055217ec21682d705390aa624d86930a82191a076c2050df61c3c350865306aa0b040ca8431020e15541408452811f0ab410282a903ba023c21782ab01da1bec38786a10ca60d540ca81070bc209bc22942a9855a081422580ed0df61c3c388865306aa0aa41c48109033a17842f884531966182a047c7190e221a9c154808e89fb126c35b40ed89fa0d2415480ec89fb081c22d82050d5a179437f444b89fa10bc38c871102120aa4062844a88930ab4103845b040a1bb437986f70dde0dec160834709761ac41c4849b0bde17cc2fd862108621a740ee86390892133a309c8530677086410d834301ba0cea305c2731aa5009e08380268b2b0be45b5447d992a0be464e445b8dd2081410e870288a32ae41208ad8884310043bc434b842e086c288831e855f130c24888fc840b081400e8011055e)))) (q (q (q (ReplayFast.packedGroup 6 0x33120d4c0370351137e404880506be1e5a269c34906ba1e6a264c35b09910d561ae83550f3105563fe881d0fd61e74296815489930d9c3ce442f885e21a2262c4a307dd0d061a08343060e17f2025c02b0095124e1cf83ab09250af615e8376897b2e3c5fe814d152512961f084a48977092453944b3835a341a257ca7304862e42253c0331639127e1e389d288fb0b5c6a644758292050c5c1447382860b6a236c529095d119e1e483cd078a2f2222dc53508b90e0e1c1813488a727741258998889f0ddc1ba830710ed112e3f988090e1a2012112c301044911261128305192d0e8e1d184a301f110d639687630ef6233c3bf442f8f7e22544678896885b2d541218a68883b107408c43eb87d6092411f8aa4880722cc12582411579015e02b8402884323e429a800d08b9024e0498372882f22ec123824914fd102607080fc880730ec1258aa487f3052c0a48aae87d730e41218aa885530aa407e43d789ae1374600405b841a06ac02d802287ab0f5c6bf43cb8a12145c23043b78752058a1dac75103161d9a1d9c3cb0c550eb61e383cb16f90e966bc8d94874306443e943918e9a1d840c5873a80a301444a081ef1a390e1e587827704d230521c2c52b020e01242e2436584ba13241d082a284c7098c0a4814b15c102d61b280b4870700fc07e433f8496053428042f388d20b8a172c3050a010a9e1e48d16844b089417b82ff16e108964d08b7680f301e4217822484c72e7c617814d154509861318261083a0cfa133c49304ce11cc23a845708b20462133ca490925013602685bc81130134044425b809a356a0b3c04d02cd070602681c080b7013402d423d809a266a109c04d0c0d02a602680a88407013430b41a9809a0faa08cc04d0a3d03f602680fc816b148c48e408d831606343b2404d809a0bcc04680b50a92344205ac1a9054e0e1412582430646096c186830705ca0e444f6853f12590236133804d83520a9c1c1804d117e0f3401a88b9011a0464186830711d6237405082030af215dc24e8601074a02d2101c04d01e622fa08cc1a9054e22e404688bf07060dcc06981190af203ca08cc49d016102360d482a7060a0bec47584d311b90136026808d0232096c11e83d512d200d4125814d0a89046608c826f12f5046617281a9054e0e1408c8243064624b418389ed135e052405b4119879a0f5449b81a9054e0eec50c84d30406289c08889c8811b119c1c382d113f90136233826911aa258c12483cd009a096c109823d029a015408c8573058a16fa026c26908ce23544b1824905ca279c01d89b3011a01321d3c5730a76100a1d2c41709110b3e015813f059d04461e48110872323ac12189f887130fec1ff87a0862b0e243dd423d807200ec11e41a9835209f41368a1083530e0c1c38cf704fa09fc4894177893e16a4189831508e206a40bb438b86b6133a1c4c7af0f61004614380108627127c189437983c61ea21acc35b01390d3e29a822f08c10d2e0c881970fa90b8e05082fb05c50cee161835b19c10cd61ae838a864f099420e84f0863b021401142dd83fe03341b680e682830dac0a040cf819e336215ec4c109dd0ae61ad87ce856b080407440118022358a156c01109890aae008831c855300446a7400d80220032117c011045d0a760088566850f00442c04273802210d212bc0110b09094e00884bc8047004401140f980220eda07bc0f701f1065608181948437126c210421980be254a10bc105133d03be0778934842b03bc46b420781de287a102c0ef143507e607789c683d703bc4b341dd81de24120e6c0ef144506fe07789fa834b03bc50b41a381de289203fc0ef13d1005e0088171002e01fa0cac5251219064e296857e831f11dc0d14179818235f20a2c0ef13b5050606680e6827314941c84113827e2a4a00bc113002e04e40bc82d48227005c0c78141028a044c15b81790cb105060c981410cf9064e0c7811503261e92089c1390226045431686f48327077c0b4418f82821a220bcc113022a18b20a0c017022604543168017027205e40a081450cb20adc37a4141874e0ebc0898409028105e608987170caa066c6788145802e04e40bc81450ca905e600b8139059a0ae43784145856a193a09cc087088a0de200bc8f90d46005c0fe86a8802f051409c86630d3207bc34a894500d611b42b28016801f04e400741458272198c1ae86a2801f003c4a2413983f623e200bc10306be17dc00b41318a5618e2076c3170395030e081810101fe1d9a051c18f0325024e1a1833d09820dda047caf10502305203ec54d0a62179c39e405784860904557404787920882013c533145900861bb8373098223f200ec2431809005e2928d188023004402382a511021b72008c027040a008402b8027002e116c10283b5074a086410d8011092600741b888770d96121463b82fb16c10046023801103fa081410b821b10a6342200ec219043631c417c8c7c8023015c01380a309d6134402b8219043601f461f8c750432086c02b82811606005c00e801100e6034c0f585a50aee03cc5d6407d804e13ac2688057002e0074008821905f62d345af828115ca01cc06981eb0b4a15dc0798b2080af009c102805700430d140bc81310041015e00b82190436015c43b86c900fa086c10c88770c2a13e42608383008e009c00b866503fa) (ReplayFast.packedGroup 6 0xa1e1e7830d001a249a129c4bf084508f6143841a80df0ab422d4005800a1032006c4e909ce08f42f34005800a0b44100800c800b08040b78535040201ac002806f1a12084c66a406f84a601ac00280e100de080426184bf01fa021c6c74253887214d431a820111f213cc27882b5079e094c19383e311260a8a144c3c70c1508fe1a08a84842f0114124823f08a617344d64045808a33c20f8c19d08aa085a0edc1db0a5e23920edc81b0a52207202cc41f00b224020e4c27d0511032e0e4873d01960c8439f41c985ea117c152862f03be10840e440cb801e032c3a3853508b9032e3a0845f054a28ec26887391a7217bc2cc835b0c560de4065874503e21cd40ed80bb119108e61f182388a2700ac6bd450b8c9e0e42277c6450fbd136e2a0814d0bb50f5e26d83d718610ede61484d918550af615e8372855b142c28984ee808b0114494429f8bb605242a0428f91f20a6c1db82ac84cb0a7c3d040ad949a02b2033c28f00cd03de151806780ce099407b45878b0e21ea19cc4e909ce03da132c33904c915362a681d302cd0c7e284831e8b4b04b419985a48cc3090c5a946159686092c52f4133826603e21d1c661074511561fd845488930e1422446118e8610a43a345b382c205a213cc27704f22bea1a0c27d04de2d6a19ec37101ba035418b834084c3098419e456386f60dfc1c088868ab3063441c43a387462b62264c4c90ab21e8a131c2630f861f141a887c083931cd439e87410e721d1c3a2849b021207222acc35d103d114e22987dc84c70d74131406580ca16ca262c00f0ac5060601f8180888311042624519899618521a6c3450ab105de05d817680b7045c02d4267879e099a193c061064d0a7e40b834d1039062614f818889130be424445098a121462286c35d0a19168e083891484c70d9c13143f787ee306218ec05309ea0c72162c5a30589118e2318611104506060bf813482bb05740c0466f981a090c551466d956a0904562465b8cb6091c1248ae084af32dc12b466b929e020c04382368cd32d9c1258a648ccf2904613425784ae2a341cf884486a72e7c5eb813f1545098e1a9889c808b050c09e8a7a80470114011410d84c62f1c0868a8288e7267423989ca8303005c0c04661829e052c53e42c5994e0b141608772866b0cd43ec465f8cc2197c3ba81990ec11996016803314b9198e03780710045198639d87f3033a201a32fc19b032e217212bccb7151a095c52281808b0f1e9442c4545918e2e5460e814d1531061600b8184862b2e64613814d1539071618a85450b0e07140f28314863b262409a83e9007e0a8a040c0810639197614e84c48cb732441258ad0872f0e5c0dc465980a6051a262c231098918fe243863e8a8b1514430465780da024228cc5110a2e14640dd4655938a0c1417c8b6e8ca727643f4465183221e3a156c2ad0685193e10e85048567117c29a82b305a119363ca806d0e71137e2a484de86bf1db41af872888bb08bc22e464b887228ec22e85350a6119260c887248c8f1d4c39b4461953a090c603400d8a6a003423046459a4a1fe2229c23f049229da11ac4030502114a003c235046e0ea40034643847e298a320c91908b918fe14880fc8c7b200c013881e89af30045ff84d717f518e661e826f188d18c611f8abe86f31d0439c874706f21cda0cac7410e4a1d1c0ca87368c5f1ce43d287408c571ce43a086310e8d1866042896e8c2f1ce439281e70e8d018e03182648c270afc15d874088df1fdc237880c87230e4430943a187421fe230ac1611309184e3c0873a847720040c887d881f708ec07d460b91560472304c26d1829071e01c81c68c0f348c08145ff93ae29ca2fdc2a1010a340a2f3c21301f1062622281888bcb1cec16188048313021c0c445e38a9a06c22e2c30d06ed0b3640e82cd0e89112642f83fd10b90a7e096829e81bf037c07e4225844a11221c2c3850b8917860a585008b7f1064132441d883a09f413f8af4883b30a41408af2811f16fc047441988321072176c32b05d917761ae87ba870b10041c288728b8b0e143ff45bf84de09c457a45bd8f9635322d9c1d3119606c22d2c337061d16160cd858482c7032c0b1458f825a0a6c6ca458783ce213a2c2c1990ecd0e261c487c708021e7a2b1c287030d0e161ff83fb10010b261648384837b14b40de443d86ce158a1ecc30507b1095e00782568207040c3174365887a0d922c0c52b1a1515fe01a8d6e8353048c0d44209841e03f204dc209013515ce0cd8a708ac707942b1400d91f2003228ec3091b4513de2af816109ed141628e87f70e7a06443e84391872206340cb883088f311e428243f987f229d40a78ba28adf09f460d456798362b2c0a48bb68acb11940b5455598c2090c56e454d814e03f226fc4df100a02743f945498f2e20240f387f28a4f149c51481e703c21fc2293c7a30f261e52108c527042103ae40f879d0ffa079c07544b3896636522a2c1e110a115062a08a5504de296a2a0c28104e22b1a0b1c06502c514ee23a8a9d17a604fc5cc453789aa06e2298c8ed06e90e8e0a48bc083e72b2c1258c8a83770e8c08c40d18a6a07cc2618d0909e206d424881bb01a20dca0cac1e50329147e29a84f082272e3c0898bca8a0b11dc056447588ea2a2c09e8a7c89fb079c3d244f9988e0a0457b44e59156)) (q (ReplayFast.packedGroup 6 0x28ac4b88cfd0ae214e401d826f07b10a9e0a2844d0346110c22e82a70ba212fc56b804b098e09f421144c7809628f4515826f083e280a22ec145034615c42fa845c897f27bc237c27d13e911764b8827d12f1110e221893e889b05140fc442394621134211444384fa251a211c26d141d0a9e121803b198e0a9a1ecca03089a27ba108c91104fa24220fcc8e104fa239a0a2c1f90096084421180df028a22dc121892a828b068c1be8305028a0f6412188db002622f21ecc04b01be068c1be83d90026256a211c1f90422068c1be842304de234c4988243060a27942218a0100262582221c37f06f60c1c18b888e8847012c10882d1128e239c121824b13ea291c14a83c103460df449e8d8514620a642ec857b0bea25e2108c04b03460dfc1bd8211113e110c1ec80df10fa108c18b826f1461110e0d18211113e012c221845d05da24ea22ec305054e051422e85b48887068c108889f08860c14153888d0b6a0c1c22ec5390076236a221c94704de24c21ecc1a3125627ac4fa8305028a09bc4f24211805a00cc45b41f9888623bc221891103460c14137890306fa0514483801311e905161be837b060e0cac448404b8346012c18280ee809711740d181cd088607740f5804b034a051413781bf129a0ec446c8210809700d4025414581a6038c077814509b20f640fc830709fe09bc0df445d839a09f410244438886115614081cc88870a04221404b80962b5a01ec38106fe00f2226c317051a158a221c44313ea09c406f8a0e8887110c12188e6888700bc0d18271113e283c5188443089309fc51e444386fa0dec21fc32b10fd108e1bf837b113e2bbc43e441f862e001a1a5c241044d08a61a587fd031a20d20d1ca4f034625fa01dc38106fe00ec12182288837052408e41a383460a0448b41a3834609bc50a827d14860bb40208a3501e60bec2b885d1156d09ae01a838106fe052401d8243023a09ac114411f889a047a006ca89065223e449383cf141600321ccc021191d00c601883988833005c07e4409932605aa202c83f107a1d3c420852b1ae217dc2d3883308861f42149c799101a1fdc27e881081530b44243829280b3016405442ed80b20bb21bcc05906f1003602c800c850f0164143426780b2099a1f6c0590a990f7602c863e8783016420443bb80b216fa1d6c059083106ee02c81ba870701641c1404d80b20132044c0590111059e02c816684270164109418f80b2063a101c0590405046602c811881fb016407e438580b214d4260821286e70ca4493433d93c620241ad8804863711241c287f282bb2674237400b801605720fac1f501b9036e2f685610bd6166c18d80da8673122c193c48f01f10aa602c82a882bb00640ae431b9a3634ea003c28d000d0a4e06a82a284230c1c23d40a7814e31b41368c8c841f10e46a685fa841b298458f802d16a22ce413b8149169e046c2bc8547041a2d4413780df169908362028b4a83af12e410840fb887203ec42a40dd82b6075c07a832681ab23cc16b40598bd20834107898d00b102be04f80ae81270c34191830d01be0c5c16882930636037404982951a6e145406a84eb0bd2039206ec33901b90cbe28b82d1052626e20d4c4e709d206a2175c31705d50bb618380a885d70c1c176801905d5086e0c688391052086c41a432d9076200c0c6876c86070cb4181872703161c92196c7b30f2a1ca43db821b0f590c0e0cb865085e3040418142458cd226d4334824d048908f611e82490cc108f63218a64845708ac591802914f507b61d5813a8393038c0e441598c0218a2025c3c702b1000e6c3800300950086137802081570dbc1b680aa804309dc635827d18f22d74019802101a62ec407985710af214e424e8879016202bc64082f5043a0bec001809918e616ac23b81ed11ee0cb419e831118aa131c114402184fa31e413b8c6b16ba0f145d8823d190214fc63982d7060e008211ec30d0b8a0dcc27484e701e615e424e82f1077631cc197823c85e30c34503821d05a20b5c6cb8439014204646398319064508f6168864b05ad072627585c48027004c14c4115822a08f2053c277039101960538064838704242d1417782ee070a07dc3e301f50b3e06081e111e10a1613b827504d231ea122c24714d508ae015803114c9048e04a83ed1a9902a64a6832b0762133405482f08083010409182c516d5048e16b8041859e010459540df851a0b42020ca6f16fa252c13b826f16d62d84091824b04862dec5ab82391302010449e80df02d1048e5a38b7d14de09dc5b583ad029200ac08e826f16c215c42be8539129609f45bb812316f60914598803904562d5c11c8041081224f2115c3dd045608b41424245968e0eb45be8a6f029200ac08e826f16c209dc5b5827d16ee048c5bd85790a8e00dc11c8ccf16ad048e5378447048a048c27d8b56859f0b3c574411f806a0f040a5811f1a8e2592142c28508ca2cd2091c12316610b3e1408b7c82470f0412582ce807f00fc1b3835b0f7100fe2ee8882806f048c01b893d007e10221ebcbeb04862a421dbc4d707ae0eda1a8c27d0c11094e21f825284e725441e7847704e50d261a48351103d0e9e3358d4c86f304ec1d585e284f309e427c43418b0a1e12193cd210c1d0ad63b882c310f50a9e18282a6855b32dc68142458782053402a8245074d) (ReplayFast.packedGroup 6 0x3441081e105820d7404e400d81ba1e843a288010a660424157880101ba1e8429987450d1a08bc22d800d02130b3c3f7400d83fa05ec261800d0a3d011e02385a081bb1d1440081bf000a209408487d901ba0cea084c801021206fc0c28821000a209421882b8837f06142cb40dd8d1a077c30e80dd0c4606ac041866310d506163a28005104a0b0c40081bf0716077c30e80ad01ba056c21d8097035601c40c241f1859607c2100cbe317e2146c63641ff82e2340a0fcc2d7003d0586539824b173503b639b87e5033a1fb2059c16103b1015615282c510aa103a023c5f31aed00a64c483e90541007e01481f905ea011c00f805518420bfc60d832908f60e1a02accd506e616ac1c2840c803f07e402a802905ea011c00a801f05d22cf45448a4b060a3084139828680ab00a417a8322802b0c5c6c28015065217f2023c04703fe07e2023ca99183a2e5402a85790a8e00ac2a288df180500a659e8a990052011c2ab80ed0166027c5fb8c2103f2080418b82ef060e0812100cb95135a2882076c0470aae2a6401480b3013e06d45fb40478b6e2e540238c211532156c2bf82011839011e5ca85b70aee2a6401481f90766011402380ed1359081660d827d183d07e60fc8b3c840300644d641ff870e0bac03f41f998320bec0fc89ad13e507e60fc8053008907e605b8b9483d7070c06187b2839b00845bc4035806a19920d4c1a912f902e605c821283931ddc3b98761119e1caa0b3c34902ce20620e3c6fd103e0d8440641c18c2617920dfc825103a0d6440041af858e230207bc0f501ed00be017802d006a29420d4c2490c61069627384e90231068e11483b50e81059e1ad88128137059c0dc40438086026a0aecc85016e2d920a2c27d04ee2eda0a1c33301f904ee1378c16826709bc5c941298622360a08dc00f069d045e5d48243150103be25d8b94815b08ec0cb8558815705240a18b1a81371864168404b814200c2000c001013500f6000855c806f00042fc4017806a129a008c49b020a154a002c03d0156139c274836f06da012c0028201001e05bc03880e1006e005c1cf83ab0556028c0e08011036a128c0564017815608040b780e100e205a401e800f0782045c0af80ef002d045e055804b000a00f42748641014503be23c8326806f02ac100816f007a06a401b813a81570014100882d08b6012c01e848b091e224c05584c5014502ae100816f00e200f44498169091e122c002882d08b6012c00782a90146057c099407f80fe307c13a8c2880ff09dc2b7404b8402012c0b4406f967609bc5a2404b800a080421082dd025a0b5c1c3403d825201c401e81ff000a01ba01ec1ff0372339c070836f02d200144d3804b08ce02ac1a284d101a60f040c0863b007a028c0ae403d8c761e24007817102be025407c82d507a600f403e82db1386272c11581c680970ec40d681af0832287201ecb95167a0fdc610403b856a0aec15f877a800300ec000804b00330f8c66a40018002006401d804b007a27bc18681c9001900f6000846e8077000401d892b000200ec4ad89f1023600f44f5807f13de0c0419f407f800200ec025830900fe006402c81168077046c01d81eb040e053412580ef007a06942808301040a0bac0df826f039900ee153803b147209f4523403b854e046c0a281a3007a24fc17b803a8347046c125893b12da28ac18085e1136d051602583091111046e10a8001119a0a9c0fc411793ca09bc4fa403d85f62aec2ad403b8096156c2da85d1034606d44924001809600ec01e80010612046c1e78267048607e4025830908ee00640e482d109ce13a419188f9022d046e01e82410486238a01ec03d000300044b689b7079a09ac46d4117853a09c201ec03d044e045c0a285c30af6046a08bc04b0612045c6d1803b06fa0dec37182e710fe09cc18c84c105ae116408c422780960c2408b8da306fa0dec1138cd5081a0e1443f4227807a238c4ba81491375046e08d8974822f012c184803b007a012c1e78019148e008413e8059147100f61a585c30af600f40798978807b0d2c2e1857b04de09f401e80f312c100f61a585c30af6012c184803b003201644b8805503f100ee10a8001034a0df41bd8243039a09bc0df827d087e0812000c00105ee0bec17a82d90076089c0d1403b844622dc121803b0b8615ec01e8055123500f6025837d06f603bc4a18925127e099c1e7811705a2139c274832f05ce21fc1b281ba800300042da8539007900061be837f044e2adc17082df00020e541108243116d089e2e98591007b00f401d88c3044e238c1208144844f012c1e78d0e8033089c12a801900960dec0368773043a0c343bd4227844e0dec12a804b0f72087418687bc84e30c6408c42278b920be41b8836b06da089c00c804b06f609c41408a0f128e0a3419589f5052e21ec1208267148d0dc6025837d06f621fc10e83bc85cf0dfc1bd82e710f90be6168822685cf0dfc1bd821d111d095600c82810891089e22a801884230f3c22c81dd8426102a0a2c227028a238a00cc01911dd068e23880a505cd00661088019061a012a00cc21103460bec483804b08ee2444137890309520cac12a801906e20c6427483ba834722c40d188ff03ba0a9e049804a83470dec121887a828b0e041bf8a9480970a9c22681450096068c17f82f9147a))) (q (q (ReplayFast.packedGroup 6 0x16462482fb044216ec2bd8aaf00562e8a026c001065206c42d64045881e0b4401cc45f000200e422f804502d201340058a891439013601c816902b6007c22f80390a16053c10e821f008a111c0b485b3037206ac0e9804d127a0c846c184530352228c03a83ea809b087410f80450072003c2238663028201340bc81a9114601d4229404582de00e6022803901ee022c01cc04503be04842238165003e025c1e6809d04fa2fbc0ed8567005615c42ba857d0b1a053c1218c5704ae26245ef803902e6262c11683db001a1044399409d803e32340848149159d025e02281451775011604e83cb003e038c04b804508be0f340ac8149005615c42e88b6904de00045ac8041032a24f4192832b16c61654234850105be04a411e4159808a299204ec08b012f2c8c022c097008a022c5dd4045812e007c5dd80e3127a05945f881df08be000464985f50ae201142c1825102ae07fc100409783be025c0b280e304de117c0008159078e0f2c00f822b068a0484223804517e62b446378415029200ac0ca8289001a15c4192832b0a4612b42e88c890c3e0bec65e8603096a138a022c45f127a007c5108a89008a27440a4824318a602dc6c28c66808b17d42ba858d0ae2174449e83cb003e0d1422f8447032a303c4a68325196e0a640d180451a062fb45ee809d131505661e5822b08be2e2c087841500022ef44e78195065605645da419599d2080c1ba415988d20c140008467064a0ccc14c853d0b6e0e7411083d308a624cc07e4097850202e2045c45f0172025c0ac808b05020b945b4408b811601120acc08b0172056414088a31312277a0acc0b904fe0a045b488a3191a2c0405b82eb190d025e00084070171022e05c8ce51aa2025c00f895d01160ee41408149032904861f8845e817302e40df8b108173295c57683cd024202e42bc8543005a090c58082fd15fa0bac584853f15cd02e657683cd017104861828ae680eb048403a8577073605620dfc00111a206fa0e4c14f03f102d625c80b480bb1144125805c837f053c00f41838b3e053e32f83910876053c0c181bf08be07240b4815f05a202540bf80fd00a603920e4c65f0722053c0fd8182837f197c1c8814f030607ec00541838722264422581c9032e216c3d8884f0c0e21820a7c43b037e116a03ac4d900e9046e17a8473023600540c181a88237196c182824481ef2bb45dd8283176d00b6016822081d7053c61640d187f60ffc00640c189b6008442540b98056007a022c5450b120112036c0c100d901d61e384e480ab1e540c687288033028c00f4001836e02e466a83df075e2a241d5828707ca0f8400c83cf0902015415282d708b20b4407b809501a206d428e849302de05a428782f5040a081c147807504c60c7c29d84df001a18ac075842d0c6e0f54438810703ca00043f04055881a33541ef83af15120eac1438019079e046c068851d02d2081402a80a6817333541ef83af15120eac143801903ba001407484930282096c674840d0172015422c80a683bb33541ef83af15120eac143889283b732b45674059861601620e3c46501330b5404c417785ae05da0dfc40d037b07f40684183860a08f20bcc27919d2071a036c06d042505de162801e82cf0e8c18a415d83ee183a072c0f5195502c618080b08133329405340838106203c40d80e5102a0d1c3a181070ffe0264411800d071a12142f78621037a1f8a072c7ff0e8605743cf881b020e001441180cd02ce1e2409c85f1196603940358083101e0d5c25087d703d21fb40f1809c82cf05740fd879e8107020c0aec09910461ffc467881a81071e7c04c81fb02821e240b387ff0132208c40d800f013a0e2c0f180a30fda07d43118d690356020c33140998e86206c40381db1ae217c4659878902121ffc002879f00da026425089c1132e1f5a04cc53302021d0c3c48ce1071e028c2f689970ac205e43f6400b801605a40ad811b05a2026404a400b8b7a33440be811b0016026629b8d0e8017181404180f50016162c1fa811b01a2003c0c1840f02ba034c4358663008a02642338ac1139e26c41c9823d0a25057629881be823703441e7843b001e2a241948d0f0016025430280f5050e147444982d104c2103c131856702b9034608d8a890a6a0014168895f01a205a40bb8a1d079e06e426a809482ef05bc0b48a8903ba343c2618095143902f61a880bc814b16a418980a502ed071e31c827704d2310a084c219000a071c10c810902cd086626481fd0432089c1a2836305162032113c79d04330d1426983550982086429a84ed091a0774320421986ba1e5c1ae872505860e2420682d704fa323a10acc2f060a2d0a109c3670c1a079c6aa414f93c2053c0a58a80840f13d410c82a2840b0e9409641e59ada34341c6403d807a17da0f0c1b7061d06fe14280a6831303d41f64185875e0612059c4cb016500ae015841a80cf0eb403340ab81562cb20c2c39f0cb905760ae8bb6821307ec0a040dd9a9a014c0c4400d903a03743d081090fde0304006882503ca14944788744821304243ec800d104a03743d0874500ee02b46754109801a209406e87a102b620043a28cb710160adc27e400d81ba0034410810903ee0b342cb8801030a07a413284ce830b0034410874501ba0cd43d041098fde0424400417b863a0252084c0dd0f42) (ReplayFast.packedGroup 6 0x25cc3ef408b810201540c5818d065a1d6429181250ba9020602a800d015a062c3b5406f800200dc2068169037201bc03dc95d00e203f45448a1d03560204022406f9512058a02ac06f0ea201bc3aa814f00aa10043a4849b0e960aec3d5406f80aa065c10d814e80ab015402f87cd0e661f54083800d029e35cc2f785f70bbe16642d387c912b2209c0f18405014a01b202ac04b014500de02a80370faa015401b81fd00be1ccc045860700f500de03d808b00de00dc0c881fd0659022e02a81fb00c101ee02a81ef009d01be03d803780aa00340fd81ef03fa018439c804f00be14b43a080370bd6040a01bc00d006e126c39a405583f607bc0fe805500de065c3d3832d105601ee30381a280df01540fe81fb0e4e1d5c3a5860d0b5e17cc081875080ab07f40f781fb0316063419680550eba1dac291806f011a126401b85eb0186068c1af838c80df062c0c6876b03fa0cb40f7875d03f601540ef83210a0a02d431985f30b02068a01bc4b90416166c01b81751a7501b6190804080c31e3c324879480bf200c3ed81910e8d013e32387e480830e8439f402d81061c940ce8794804b111c12c847d0f99007e1fe846c803b1db400e86270eb61e340ef87870eee1e940988193054a0fc422f878a803b077c2d3876d0b621e1a007c00f09220c8a00bc1050e5d003e0038169001e122c247804b00be045400b84e709d202740af80a302ed005e0258007036a122c24781c7002e163c68382d70245003e24881b50916123c000804b000e130c067829b03b2057405980b1025a003c04f8989011611040d28098802f0b1416b80a6802b0d042c285ce800f07ec0fe8015081a005400b8007003e0a940038025068a05940ef806b05a2053c65b81a30f5200740f78303043626943ae401d83be0074006401f8072053c54484530382052410b89d1041e303a00bc015004a24f46c1840d00961df200ac165002a095c0038017038200940ef81fd003e00e4051401f868a037c227800d00e6068a00ac025000e005400b834502ca077c2cf82d705a2012c65b800d034600760f78072802f001c31d80eb02ca24f413b88c705a232dc09a4015829e001e0038015002e26f439d879701fe07bc0fe87e70fe601b44044017800e00b400a802503be005c1a2806b137e037c16b804b089e00340398154802f06dc28089cd133a09bc1758b3b1442305a00ac02d0002127c0038025002e04742b885d1002a007c337840d00960ddc1ba82f5060e0c94030801d00f60a640d98b36803f0054003802d0002127c00b811d0af2151c0128165127a010400f89cd01b6013c5108aa2809f11fc027401f8002127c00b8482802b001c0168001093e005c08e85790a8624f400f857f05ea00544ce404180022d141378501167602ac4ce401f8082297c124801f01be01ba020c0a1154209dc1378041003d0286000849f023a15c42e880a11862092400f80df027502866c1831104920bcc00f80df1b0a05b2016cb1d01ee00045cf8b9d005a028407780df0265028600080a0805b12bc01640f7963a05840db80a1805a2e7a003c0a1000e06dc5cf400781422c740038161005b04440164007814224f401281651712054c5ce8007026602ae544894c800f120453980ab16fe2e741e18415021e2c745cb8469000e164c2b48127034e00b60d98b8c800f29cc2eb854305c600b41378311095e03bc0038b92814324f401281b702ca028465089cd029a085406d80ab81560c141a940db9a0632dc1688277003d02864eb893d00c2053406d82d105ae028465b804b06ee0c1c03f8d03004203aa03fc13f015601fc1a940db8492007a050c13f05a2037c1768cb7137a19bc68180ab00ff14fc5e84061893e2a8452f8aa301ae09dc1378571003e2a5c2e882d705da012c54d83750142097a020c0df152d00960b2893d03be07bc0d981b700fe03dc13e893d01ee0094020816708ea340c0b88cb70b72053c54483d70aaa303c31b815702922b0a020c93d146600340a781c10082018403981a30c5a095c0a9805c80e7070c3d4838d10061e5406d87e480c30b4c65b80a2808300e420681f2804b119c49e823f00820184039802504fa2c9c5348b331692042c662827702921054235857116ca00342b6814f07e610b411c8b7281ef045c07b8b7514da03e45944117993a2f2457180f98292086207bc30501ee2f0c61a8adb029204aa07bc93d043203ac136827501ee2a04563813d15122a3c1568c0e81ef05245dd8637174208e408b811080ff02f403f80f7186230a45a28b9d043228840758239135103de07c80f704fa2d0207cc27d185503de13e8bf90222118411c8666801f003c19c4023801e008a071c00f0cc502c6007831e8103003c040409f801e142204ec00f0375025e00782aa8117003c1f34057801e03e2009c0130056015c53a8ab11526047c1378aa501be2a9a009c057011605bc2878ab1151229d413e826f155a2a9c198894d19d20844555820d064a004c559408b85ae015a02cc0010371015e55482771561012e0de82b2806318dc11f80d7009600c42bc809f093a02c46194027829e220c01387770586220a019c2c5039100ae6278033050200ac57c4033989e09dc622402b989e008401580df00ad00ae5fe8c4f04fa312c010820d00660f1402c802b18a101665108ba28057)) (q (ReplayFast.packedGroup 6 0x1143f987fd0e7209643e682b10fea11140438311030e072c028404f8e7201343f982cb008a00642148013191d009600687f30e72013c01240558026167a00fc49b003d01460098d4c809f1004019c0d1009900060008032809b0004041404b800203b2023c00108c500560008014808b000418d403f8002184201ec00100f900ee0008596807300044aa403580021d7a017c0010ed100b60008730805700044394027800221b2011c0010f15006e0fe80088033000420640098922006c00484f306d20c8400082c505ae103400c80dd046e060c0bb401b800a006a010c0210002008c3da81970e61008e0cd81990e510086000802c8027000416b4011800205da005c99d139605244e140018002008c005816b02a2004c1a6808f018200dc006850302b6008400840018046002c0b781df02d605440098447000227dc0178467011e176c01b829f02e2056c0de819f0f4a0042010c52700e5004e0098021001600ac146829102d604b40a1800b004e053c20e402b8042117a013c00b04690086005816f03fa002c010801315120a44146816b025a011c013803b01f9009e010800b02d604b40138511092a05bc0ef82a500020fc42e081e1044a107421a8587052610bc3bc861a804f002c010816f08b2004c148843900ce04640b5806904120742010c0230016008429a802706ee0bf2013c013001600840b580690a0e2a2400083210b4a0e9c02840219972004e005856480231e743a0881f087a1faa005c0130022002c22c84570002001c0b481b900520af446c893d0312026c07e804f02b6022414880bc80170044009845908ae00041948a890016001c0b48a1d0372075408c83210949002e003800b0021004e0038011006a2a2401c80010096111c0b4800b143a00dc2c480290382044c1a98021002603bc124811b00ea2a82010c35302260edc01084d9089e253403f8aa080432e745c784d9173d004e01388608023008c025801108be004c168837504ba0112009c01108be004c0118007009605a44c08021007a00fc0b34021937a017425881490211004e02580130046004401080550056053c13e8167009a0bd42ff404d80960dda015c011006a008c009804b088e00ac13e8277043a013401c807501be1714329402b804624f40098007009600ac31d40558096004c01180110a92015425880df082d0156009804b00460044010805b09b21374293804f001a148c30b8549077e01ac08580d70af6109c15f80910a96188402a8ad90b8a2b8202ac3f30ad6125c2554021950229b456f80eb016e152456a8403048e107c01c40118046004c025801100aa00842a48527009e2a8426e84d904de27443368ac301262b22010c01101d6017c010814b04de2a5a02ac0110046004c025805b01d6015402fc26f14f1015602580130046004402d83bf01ae332402a405b801a152430b85270f46200c15f804f0cae153c1784055888e03ac21580210826052c54b40118026008c02a804b0022053412585488023004c011803500aa0efc06b8579093a004402d804b039a31fc06c8269193600e4168844f063a2754293405b8096017c0a6805b0f45017e0e680af10f230dc0da8c9e80b705342a485270f2a0934027838b0f3900460258021029a00342a486170a4e0934027805f09b2016c3ca80110f21016e07f805a80bf012c31e405b8a4613640f387df093612ac31285f302721ff202ac023127a004c003804b005618ec011801300961524293804f02c100ae0298135096234540be81c48027001c0188007002600ac025824b007b053c01e404f932200da026c65900b9011e19b80fc808b121c1ee80f101f9010e1e48488803300e400c404183ce075a01ec1c1067900ee07a80a880630fe425e40298046103416b82c5003207ec0bb81690b7a053c2cb8465073210040688082804707ec011804512ba038403880fd010a00a4018805b07ea260a018c02900720704011895d01c2011407e8087070600c40008a890372157c239803b02820c8403180fa806300e413b89d48053008c4ae80e101fa011414a82a5010e0e0c01b8345081200a4000807b037100a64de863b13c5008e0188029004500c60fd80e701920334018402983f61a6c15280e7018e224c02281c1005201340a3827b13a9008e0fd80e7019203340118031808a13840bd4023807207ec07380cd018e03a4449869b01a6038c022802301be010c0268323077e0e5c0da818f0061008e06a80e901ce031c03880c9112603941d481370045005e06181c3002e07aa01bc03700c205bc0b480470752287401e863b030204d412d893c807b00dc03080a3034602040b4842108be0a9402a820b0196017c0c88077020e1f7c4138505009e060419080fd008204e405f80bb0079013e02a80610146032c0c88047086e068c1cf83ab012e148422f82a51ace0fbc111814f1ae217bc2f585df0b9613bc0c28432808f01840518055026e18ec06581910fbe011c01b806101460204210805f0196117c15281a3020e209c28281b909021094036404780aa018405181370c76032c0c880370842017c0b4815108be0a9451d81a1036a01941e884f709660d0c3fd84b700de013c06281a3039e041c023406f835a146402b4061881a000401b814f0372068402583f1011601bc030805f01020fc40d188cf0c56) (q (ReplayFast.packedGroup 4 0x1640054005802200dc4c8804b000a06dc3c18169001e05440148008800b001400a8109000616b40dc802103fa0074080803f0081002e075827700261512003c011000e05ac0a880168013001402380210b3a012a001c019003e000c4c8855e800700240d9803101d606d408684d908ce035c2bb86010086002c001814902962b4a004c019003e06cc014816f02d22644004817f127a0de2004c005036a00a407985710afa007c0b881b302de26442af800d000600f400a80090c55000e00189d6801b0b6c32a812f1395000e0da8467003218544de80530c76013406880050036003410a81f10005005e0028197033225740b781ef12be005a00fc0370021006e0198019153d005e0168035004616740174015832e06740264005803600140148015007621bc015885f0f6e01242864015800200a400d8045000a007c3d980170446009c16580150092093c2e385510cad005e00f80050052005c00d8039004e01e4431857300a220d200fc01b00320014164822300a9006e3b58029005e1d9c3b08005002e06bc2f78621003e1d62002c04f1006001402687f3009e200c39c82cb004a015c00d864d0171015e3f9821d0fed009602d87f9009a011402788030ffa1ce412c87cd00320b44012823304620a3412989a700ae07b404a405b809a) (ReplayFast.packedGroup 0 0x80190026105c0018005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18076 : (runProg 6 (evenMask 217) (s18076,get4 s18076 0) p18076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h72 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s18076 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1546 86),Z6607,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2667,(R Z7521 u88 88),Z2667,Z2667⟩,Z3773⟩,⟨⟨(R u79 Z341 79),(R (R Z5783 u100 100) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨Z2965,Z7816,Z2965,Z2965⟩,(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u15 Z761 15),Z6070,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z2154 34),Z7009,(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u63 Z3241 63),Z4664⟩,⟨⟨(R Z1176 u88 88),Z6234,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7181 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3501,(R (R Z4890 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5310 u84 84) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z6646 u118 118),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2745 113),(R Z7551 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3860⟩,⟨⟨(R u1 Z415 1),(R Z5883 u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2028,(R (R (R Z6804 u68 68) u88 88) u118 118),Z2028,Z2028⟩,(R u127 Z3056 127),Z4352⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z6114 u74 74) u88 88),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z7045 u74 74) u82 82),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3264,Z4728⟩,⟨⟨Z1235,Z6326,Z1235,Z1235⟩,⟨(R u113 Z2526 113),(R (R Z7225 u82 82) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5492 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u34 Z1821 34),Z6698,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2849 127),Z7708,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3946⟩,⟨⟨(R u15 Z621 15),(R Z5966 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u38 Z2044 38),(R Z6856 u68 68),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u127 Z3153 127),Z4484⟩,⟨⟨Z974,(R Z6158 u74 74),Z974,Z974⟩,⟨Z2345,(R (R Z7091 u74 74) u88 88),Z2345,Z2345⟩,Z3335,(R (R (R Z4780 u72 72) u84 84) u112 112)⟩,⟨⟨(R Z1364 u28 28),Z6414,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2545 49),(R Z7287 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3649,(R Z5183 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5716 u96 96) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1919 u102 102),(R (R Z6737 u68 68) u74 74),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7793,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4124 u84 84)⟩,⟨⟨Z706,(R Z6015 u68 68),Z706,Z706⟩,⟨(R Z2105 u33 33),(R Z6882 u68 68),(R Z2105 u33 33),(R Z2105 u33 33)⟩,Z3199,(R Z4572 u100 100)⟩,⟨⟨(R u86 Z1058 86),(R Z6203 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2365 38),(R Z7151 u74 74),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3452,(R (R (R Z4849 u72 72) u96 96) u100 100)⟩,⟨⟨Z1503,(R Z6526 u118 118),Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z7380,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3721,(R (R Z5241 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5276 u84 84) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6619,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7536 u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3823⟩,⟨⟨(R Z349 u72 72),(R Z5832 u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z2001,(R Z6772 u68 68),Z2001,Z2001⟩,⟨(R Z2990 u26 26),Z7822,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R (R Z4238 u84 84) u112 112)⟩,⟨⟨(R u15 Z768 15),Z6087,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z2165 108),Z7016,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3249 127),Z4684⟩,⟨⟨Z1181,Z6262,Z1181,Z1181⟩,⟨(R Z2475 u44 44),(R (R Z7188 u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3536,(R (R Z4901 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5432 u91 91) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1787 u33 33),Z6658,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u38 Z2767 38),(R (R Z7562 u88 88) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3866⟩,⟨⟨(R u65 Z450 65),Z5911,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u38 Z2032 38),(R Z6832 u68 68),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z3093 u28 28),Z4366⟩,⟨⟨Z934,(R Z6134 u74 74),Z934,Z934⟩,⟨Z2319,(R (R (R Z7051 u74 74) u82 82) u118 118),Z2319,Z2319⟩,(R u63 Z3269 63),(R (R Z4757 u72 72) u96 96)⟩,⟨⟨(R Z1260 u26 26),(R Z6350 u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615,Z5095⟩⟩,⟨⟨⟨Z160,(R (R Z5596 u91 91) u124 124),Z160,Z160⟩,⟨(R u34 Z1831 34),(R Z6704 u118 118),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2866,Z7720,Z2866,Z2866⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z646 79),(R Z5978 u68 68),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2048,(R Z6862 u68 68),Z2048,Z2048⟩,(R u127 Z3164 127),(R Z4500 u112 112)⟩,⟨⟨Z982,(R (R Z6164 u74 74) u118 118),Z982,Z982⟩,⟨(R u38 Z2350 38),(R Z7103 u74 74),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3366,(R (R Z4800 u72 72) u91 91)⟩,⟨⟨Z1464,Z6424,Z1464,Z1464⟩,⟨(R u49 (R u34 Z2549 34) 49),(R (R Z7292 u82 82) u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3661,(R (R Z5209 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5736 u96 96) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R (R Z6744 u68 68) u74 74),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u49 Z2920 49),Z7799,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4152 u100 100)⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z6026 u68 68),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z2125,(R Z6900 u74 74),Z2125,Z2125⟩,Z3215,(R (R Z4584 u100 100) u124 124)⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z6208 u82 82),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2380,(R (R Z7156 u74 74) u118 118),Z2380,Z2380⟩,Z3463,(R (R Z4856 u72 72) u96 96)⟩,⟨⟨(R (R Z1522 u22 22) u26 26),Z6575,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),(R Z7395 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3756,(R Z5251 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5297 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1629 u28 28),(R Z6624 u118 118),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2700,(R Z7540 u88 88),Z2700,Z2700⟩,Z3831⟩,⟨⟨Z376,(R Z5843 u112 112),Z376,Z376⟩,⟨Z2007,(R Z6789 u68 68),Z2007,Z2007⟩,⟨(R u90 Z3010 90),Z7831,(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4252 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6095 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2189,Z7021,Z2189,Z2189⟩,(R u127 Z3253 127),Z4700⟩,⟨⟨Z1190,Z6282,Z1190,Z1190⟩,⟨(R Z2479 u44 44),(R (R Z7206 u82 82) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3555,(R (R Z5060 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5454 u96 96) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1808,(R Z6667 u118 118),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R (R Z7566 u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3876⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5955 u68 68),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z2036,(R (R Z6837 u68 68) u118 118),Z2036,Z2036⟩,(R (R Z3097 u28 28) u44 44),(R Z4440 u91 91)⟩,⟨⟨Z941,(R Z6139 u74 74),Z941,Z941⟩,⟨Z2329,(R Z7067 u74 74),Z2329,Z2329⟩,(R u63 Z3273 63),(R Z4765 u72 72)⟩,⟨⟨(R Z1287 u91 91),(R Z6370 u88 88),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u113 Z2534 113),(R Z7269 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619,(R (R Z5138 u96 96) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5671 u100 100),Z194,Z194⟩,⟨Z1871,(R (R Z6714 u68 68) u82 82),Z1871,Z1871⟩,⟨Z2880,Z7731,Z2880,Z2880⟩,(R Z4024 u72 72)⟩,⟨⟨(R u79 Z660 79),(R Z5998 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R Z6868 u68 68),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,Z3177,(R Z4528 u96 96)⟩,⟨⟨Z1023,(R Z6174 u82 82),Z1023,Z1023⟩,⟨(R u38 Z2356 38),(R (R Z7126 u74 74) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3399,(R (R Z4809 u72 72) u112 112)⟩,⟨⟨Z1482,(R Z6442 u118 118),Z1482,Z1482⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z7314 u88 88),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,Z3697,(R Z5215 u84 84)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z5749 u96 96) u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R (R Z6748 u68 68) u82 82),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u49 Z2932 49),Z7804,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z737 15),(R Z6032 u74 74),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2134,(R Z6951 u88 88),Z2134,Z2134⟩,(R Z3227 u118 118),(R Z4634 u112 112)⟩,⟨⟨Z1129,(R Z6219 u82 82),Z1129,Z1129⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7162 u74 74),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3488,(R (R Z4861 u72 72) u100 100)⟩,⟨⟨(R u90 Z1532 90),Z6591,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2647,(R Z7472 u118 118),Z2647,Z2647⟩,Z3761,(R Z5257 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5306 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6632,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z7546 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3848⟩,⟨⟨Z406,(R Z5863 u112 112),Z406,Z406⟩,⟨Z2016,(R (R Z6799 u68 68) u88 88),Z2016,Z2016⟩,⟨(R u63 Z3024 63),Z7841,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4326 u96 96)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z6102 u74 74) u82 82),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 Z2218 108),(R Z7034 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3259 127),(R Z4712 u112 112)⟩,⟨⟨Z1200,Z6298,Z1200,Z1200⟩,⟨(R u49 Z2515 49),(R (R Z7211 u82 82) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3575,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5462 u96 96) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1814 u100 100),Z6691,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),Z7698,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3882⟩,⟨⟨(R u15 Z524 15),(R (R Z5960 u68 68) u74 74),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z2040,(R Z6852 u68 68),Z2040,Z2040⟩,(R u63 Z3128 63),(R (R Z4456 u91 91) u112 112)⟩,⟨⟨(R Z966 u84 84),(R Z6146 u74 74),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2341,(R (R Z7084 u74 74) u88 88),Z2341,Z2341⟩,Z3318,(R (R (R Z4773 u72 72) u84 84) u96 96)⟩,⟨⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R Z6390 u88 88),(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2541,(R Z7275 u82 82),Z2541,Z2541⟩,Z3639,(R (R Z5153 u100 100) u112 112)⟩⟩,⟨⟨⟨Z218,(R (R Z5710 u96 96) u100 100),Z218,Z218⟩,⟨(R u38 Z1881 38),(R Z6728 u68 68),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2902,Z7779,Z2902,Z2902⟩,(R Z4038 u72 72)⟩,⟨⟨Z690,(R Z6006 u68 68),Z690,Z690⟩,⟨Z2083,(R Z6878 u68 68),Z2083,Z2083⟩,Z3195,(R (R Z4548 u96 96) u124 124)⟩,⟨⟨(R Z1048 u22 22),(R Z6198 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2361,(R Z7145 u74 74),Z2361,Z2361⟩,Z3418,(R (R (R Z4827 u72 72) u91 91) u96 96)⟩,⟨⟨Z1495,Z6506,Z1495,Z1495⟩,⟨(R u49 Z2607 49),Z7349,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3706,(R (R Z5220 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5769 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u38 (R u34 Z1937 34) 38),(R (R Z6756 u68 68) u82 82),(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u113 Z2947 113),Z7812,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u79 Z750 79),Z6042,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z2144 34),Z6989,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u63 Z3234 63),Z4648⟩,⟨⟨Z1142,(R (R Z6227 u82 82) u118 118),Z1142,Z1142⟩,⟨Z2401,(R (R Z7170 u74 74) u118 118),Z2401,Z2401⟩,Z3495,(R (R Z4879 u72 72) u112 112)⟩,⟨⟨Z1536,Z6600,Z1536,Z1536⟩,⟨Z2661,(R Z7497 u88 88),Z2661,Z2661⟩,Z3765,(R (R Z5262 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5267 u84 84) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1553,Z6615,Z1553,Z1553⟩,⟨Z2670,(R Z7532 u88 88),Z2670,Z2670⟩,Z3774⟩,⟨⟨(R u79 Z343 79),(R (R Z5785 u100 100) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u38 Z1944 38),(R (R Z6763 u68 68) u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2968,(R Z7817 u118 118),Z2968,Z2968⟩,(R Z4224 u84 84)⟩,⟨⟨(R u15 Z762 15),Z6071,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2155,Z7010,Z2155,Z2155⟩,(R u63 Z3242 63),(R Z4668 u124 124)⟩,⟨⟨(R Z1177 u88 88),Z6242,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7184 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3517,(R (R Z4894 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5311 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1765,(R Z6647 u118 118),Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R (R Z7555 u88 88) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3861⟩,⟨⟨(R u1 Z421 1),(R Z5887 u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z2029,(R (R Z6805 u68 68) u88 88),Z2029,Z2029⟩,(R u127 Z3061 127),(R Z4354 u112 112)⟩,⟨⟨Z917,(R Z6118 u74 74),Z917,Z917⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R Z7046 u74 74) u82 82),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,(R u63 Z3265 63),(R Z4732 u124 124)⟩,⟨⟨Z1248,Z6334,Z1248,Z1248⟩,⟨(R u113 Z2527 113),(R Z7245 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3601,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5499 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u34 Z1822 34),Z6699,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2850 127),(R Z7710 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z3984 u72 72) u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z5967 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u38 Z2045 38),(R Z6859 u68 68),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u127 Z3154 127),Z4488⟩,⟨⟨Z976,(R Z6159 u74 74),Z976,Z976⟩,⟨Z2347,(R (R Z7092 u74 74) u88 88),Z2347,Z2347⟩,Z3341,(R (R Z4781 u72 72) u84 84)⟩,⟨⟨(R Z1366 u28 28),Z6416,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2546 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3651,Z5186⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5728 u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1920 u102 102),(R (R Z6739 u68 68) u74 74),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2910 u88 88),(R Z7794 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4130⟩,⟨⟨Z717,(R Z6019 u68 68),Z717,Z717⟩,⟨(R Z2107 u33 33),(R (R Z6883 u68 68) u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3200,(R (R Z4574 u100 100) u112 112)⟩,⟨⟨Z1075,(R Z6204 u82 82),Z1075,Z1075⟩,⟨(R u38 Z2366 38),(R Z7152 u74 74),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3456,(R (R Z4852 u72 72) u96 96)⟩,⟨⟨Z1504,Z6530,Z1504,Z1504⟩,⟨(R u113 Z2623 113),(R Z7381 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3733,(R (R Z5244 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5290 u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6620,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R Z7537 u88 88) u118 118),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,Z3826⟩,⟨⟨Z365,(R (R Z5833 u112 112) u124 124),Z365,Z365⟩,⟨Z2002,(R Z6775 u68 68),Z2002,Z2002⟩,⟨(R u90 Z2998 90),Z7827,(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z4240 u84 84) u112 112)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6088,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2168,Z7018,Z2168,Z2168⟩,(R u127 Z3250 127),Z4692⟩,⟨⟨Z1187,Z6270,Z1187,Z1187⟩,⟨(R Z2476 u44 44),(R Z7195 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3546,(R Z4902 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5443 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1788 u33 33),Z6659,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2775 u22 22),(R Z7563 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3868⟩,⟨⟨(R u65 Z452 65),Z5927,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u38 Z2033 38),(R Z6833 u68 68),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R (R Z3094 u28 28) u44 44),Z4368⟩,⟨⟨Z935,(R Z6135 u74 74),Z935,Z935⟩,⟨Z2326,(R (R Z7052 u74 74) u82 82),Z2326,Z2326⟩,(R u63 Z3270 63),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u90 Z1267 90),(R Z6358 u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2531 113),(R Z7265 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3616,(R Z5115 u91 91)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5601 u91 91) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u34 Z1834 34),Z6706,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2871,Z7727,Z2871,Z2871⟩,(R (R Z4008 u72 72) u96 96)⟩,⟨⟨(R u79 Z647 79),(R Z5994 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2049,(R Z6865 u68 68),Z2049,Z2049⟩,(R u127 Z3165 127),Z4512⟩,⟨⟨Z983,(R Z6166 u74 74),Z983,Z983⟩,⟨Z2351,(R Z7119 u74 74),Z2351,Z2351⟩,Z3394,(R (R Z4802 u72 72) u96 96)⟩,⟨⟨Z1465,Z6426,Z1465,Z1465⟩,⟨(R u49 Z2550 49),(R Z7309 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3680,(R Z5210 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5743 u96 96) u112 112),Z247,Z247⟩,⟨(R u38 Z1927 38),(R (R Z6745 u68 68) u74 74),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2921 49),Z7800,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4160⟩,⟨⟨(R u15 Z727 15),(R Z6028 u68 68),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2130,(R Z6909 u82 82),Z2130,Z2130⟩,Z3222,(R Z4588 u100 100)⟩,⟨⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z6210 u82 82),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2381,(R Z7157 u74 74),Z2381,Z2381⟩,Z3464,(R (R (R Z4857 u72 72) u96 96) u124 124)⟩,⟨⟨(R (R Z1525 u22 22) u26 26),Z6579,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z7457,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3758,(R (R Z5254 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5303 u84 84) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1630,Z6626,Z1630,Z1630⟩,⟨(R u49 Z2706 49),(R Z7542 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3832⟩,⟨⟨Z377,(R Z5847 u112 112),Z377,Z377⟩,⟨Z2009,(R (R Z6795 u68 68) u88 88),Z2009,Z2009⟩,⟨(R Z3012 u124 124),(R Z7832 u118 118),(R Z3012 u124 124),(R Z3012 u124 124)⟩,(R Z4320 u91 91)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6096 u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2212 u44 44),Z7023,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3254 127),(R Z4704 u124 124)⟩,⟨⟨Z1191,(R Z6286 u118 118),Z1191,Z1191⟩,⟨(R u49 Z2509 49),(R (R Z7207 u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3560,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z5457 u96 96),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1809,Z6670,Z1809,Z1809⟩,⟨(R u63 Z2826 63),Z7619,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5956 u68 68),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z2037,(R Z6838 u68 68),Z2037,Z2037⟩,Z3124,(R Z4444 u91 91)⟩,⟨⟨Z962,(R Z6140 u74 74),Z962,Z962⟩,⟨Z2330,(R Z7078 u74 74),Z2330,Z2330⟩,(R u63 Z3274 63),(R (R Z4769 u72 72) u84 84)⟩,⟨⟨(R u92 (R u90 Z1315 90) 92),(R Z6372 u88 88),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2535 113),(R (R Z7270 u82 82) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620,(R (R Z5144 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5689 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u38 Z1873 38),(R Z6722 u68 68),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2883,Z7769,Z2883,Z2883⟩,(R Z4032 u72 72)⟩,⟨⟨Z671,(R Z5999 u68 68),Z671,Z671⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R Z6871 u68 68),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,Z3182,(R Z4536 u96 96)⟩,⟨⟨(R Z1044 u22 22),(R (R Z6178 u82 82) u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z2357 38),(R Z7138 u74 74),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3412,(R Z4810 u72 72)⟩,⟨⟨Z1490,Z6446,Z1490,Z1490⟩,⟨Z2594,(R Z7316 u88 88),Z2594,Z2594⟩,Z3699,(R Z5216 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5750 u96 96) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u38 Z1934 38),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2940 113),Z7805,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4180⟩,⟨⟨(R u15 Z741 15),(R Z6034 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2135,(R Z6955 u88 88),Z2135,Z2135⟩,(R Z3228 u118 118),(R Z4636 u112 112)⟩,⟨⟨Z1130,(R Z6222 u82 82),Z1130,Z1130⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7167 u74 74),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3489,(R (R (R Z4864 u72 72) u100 100) u112 112)⟩,⟨⟨(R u90 Z1533 90),(R Z6594 u118 118),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2655,Z7473,Z2655,Z2655⟩,Z3762,(R (R (R Z5258 u84 84) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5307 u84 84) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6639,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7548 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3854⟩,⟨⟨(R u1 Z408 1),(R (R Z5864 u112 112) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z2019,(R (R Z6800 u68 68) u88 88),Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z7849 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4328 u96 96)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z6103 u74 74) u82 82),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u108 Z2223 108),(R (R Z7037 u74 74) u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3260 127),(R (R Z4716 u112 112) u124 124)⟩,⟨⟨Z1201,Z6314,Z1201,Z1201⟩,⟨(R u49 Z2518 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3589,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5463 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1815 u100 100),(R Z6694 u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),Z7702,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3884⟩,⟨⟨(R u15 Z531 15),(R (R Z5962 u68 68) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u38 Z2041 38),(R Z6853 u68 68),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u63 Z3140 63),(R Z4468 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z6147 u74 74),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2342,(R (R Z7087 u74 74) u88 88),Z2342,Z2342⟩,Z3320,(R (R (R Z4774 u72 72) u84 84) u100 100)⟩,⟨⟨Z1355,(R Z6391 u88 88),Z1355,Z1355⟩,⟨(R u49 Z2542 49),(R (R Z7276 u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5713 u96 96) u100 100) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1897 u33 33),(R (R Z6729 u68 68) u118 118),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2906 u118 118),(R Z7780 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩,(R Z4040 u72 72)⟩,⟨⟨Z695,(R Z6007 u68 68),Z695,Z695⟩,⟨Z2084,(R (R Z6879 u68 68) u118 118),Z2084,Z2084⟩,Z3196,(R Z4552 u96 96)⟩,⟨⟨(R u86 Z1051 86),(R Z6199 u82 82),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u38 Z2362 38),(R Z7148 u74 74),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3420,(R (R Z4837 u72 72) u91 91)⟩,⟨⟨Z1496,Z6507,Z1496,Z1496⟩,⟨(R u49 Z2609 49),Z7363,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3716,(R Z5221 u84 84)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z5770 u100 100) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u38 Z1938 38),(R (R Z6757 u68 68) u82 82),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2953 113),(R Z7813 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4204 u84 84) u91 91)⟩,⟨⟨(R u79 Z754 79),Z6050,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z2145 34),(R Z6990 u118 118),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R u63 Z3235 63),Z4656⟩,⟨⟨Z1153,(R (R Z6228 u82 82) u118 118),Z1153,Z1153⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7171 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3496,(R (R Z4885 u72 72) u112 112)⟩,⟨⟨(R u90 (R u86 Z1543 86) 90),Z6603,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2664,(R Z7518 u88 88),Z2664,Z2664⟩,Z3767,(R (R Z5263 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5273 u84 84) u100 100) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6616,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2671,(R Z7533 u88 88),Z2671,Z2671⟩,Z3794⟩,⟨⟨(R u79 Z344 79),(R Z5819 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1977,(R (R Z6765 u68 68) u88 88),Z1977,Z1977⟩,⟨Z2977,Z7819,Z2977,Z2977⟩,(R Z4232 u84 84)⟩,⟨⟨(R u15 Z766 15),Z6075,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z2156 34),Z7012,(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u63 Z3247 63),Z4672⟩,⟨⟨(R Z1179 u88 88),Z6244,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7185 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3521,(R (R Z4898 u72 72) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5312 u84 84) u124 124),Z35,Z35⟩,⟨Z1770,Z6651,Z1770,Z1770⟩,⟨(R u38 Z2756 38),(R Z7556 u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3863⟩,⟨⟨(R u1 Z426 1),Z5895,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2030,(R Z6830 u68 68),Z2030,Z2030⟩,(R (R Z3068 u91 91) u124 124),(R Z4356 u112 112)⟩,⟨⟨Z922,(R Z6119 u74 74),Z922,Z922⟩,⟨Z2295,(R (R Z7047 u74 74) u82 82),Z2295,Z2295⟩,(R u63 Z3267 63),(R (R Z4751 u72 72) u84 84)⟩,⟨⟨(R Z1256 u26 26),(R Z6342 u118 118),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2528 113),(R Z7258 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3602,Z5090⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z5587 u91 91) u96 96),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1828,(R Z6702 u118 118),Z1828,Z1828⟩,⟨(R u127 Z2852 127),Z7715,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z5968 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z2046 38),(R Z6860 u68 68),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3162 127),Z4492⟩,⟨⟨Z977,(R (R Z6162 u74 74) u118 118),Z977,Z977⟩,⟨Z2348,(R (R (R Z7093 u74 74) u88 88) u118 118),Z2348,Z2348⟩,Z3352,(R (R (R Z4782 u72 72) u84 84) u124 124)⟩,⟨⟨Z1447,Z6418,Z1447,Z1447⟩,⟨(R u49 (R u34 Z2547 34) 49),(R (R Z7290 u82 82) u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3656,(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5734 u96 96) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1922 u102 102),(R (R Z6741 u68 68) u74 74),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7795,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z4144⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z6022 u68 68) u118 118),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z2108 u33 33),(R Z6893 u74 74),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3201,(R (R Z4576 u100 100) u112 112)⟩,⟨⟨(R u86 Z1110 86),(R Z6206 u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2367,(R Z7154 u74 74),Z2367,Z2367⟩,Z3458,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨Z1510,Z6571,Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z7387,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3735,(R (R Z5247 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5294 u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6622 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z7538 u88 88),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,Z3829⟩,⟨⟨Z372,(R Z5834 u112 112),Z372,Z372⟩,⟨Z2004,(R Z6776 u68 68),Z2004,Z2004⟩,⟨Z3008,(R Z7828 u118 118),Z3008,Z3008⟩,(R (R Z4246 u84 84) u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6092,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z2174 108),Z7019,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3251 127),(R Z4694 u112 112)⟩,⟨⟨Z1188,Z6272,Z1188,Z1188⟩,⟨(R Z2477 u44 44),(R (R Z7202 u82 82) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3547,(R (R Z4903 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5447,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1789 u33 33),Z6662,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2806,(R (R Z7564 u88 88) u118 118),Z2806,Z2806⟩,Z3874⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5931,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u38 Z2034 38),(R Z6835 u68 68),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R (R Z3095 u28 28) u44 44),(R (R Z4428 u91 91) u96 96)⟩,⟨⟨Z939,(R Z6136 u74 74),Z939,Z939⟩,⟨Z2327,(R (R Z7054 u74 74) u88 88),Z2327,Z2327⟩,(R u63 Z3271 63),(R Z4761 u72 72)⟩,⟨⟨(R u90 Z1268 90),(R Z6366 u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2532 113),(R Z7266 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3617,(R (R Z5116 u91 91) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5643 u91 91) u112 112),Z164,Z164⟩,⟨Z1837,(R Z6710 u118 118),Z1837,Z1837⟩,⟨Z2872,(R Z7728 u118 118),Z2872,Z2872⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u79 Z648 79),(R Z5995 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2050,(R Z6866 u68 68),Z2050,Z2050⟩,(R u127 Z3166 127),(R (R Z4516 u96 96) u100 100)⟩,⟨⟨Z986,(R Z6170 u82 82),Z986,Z986⟩,⟨Z2352,(R Z7120 u74 74),Z2352,Z2352⟩,Z3395,(R (R Z4803 u72 72) u100 100)⟩,⟨⟨Z1471,Z6434,Z1471,Z1471⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z7311 u88 88),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3682,(R (R Z5211 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5747 u96 96) u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R (R (R Z6746 u68 68) u74 74) u118 118),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u49 Z2927 49),(R Z7801 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4164⟩,⟨⟨(R u15 Z728 15),(R Z6030 u74 74),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2131,(R Z6910 u82 82),Z2131,Z2131⟩,(R Z3224 u118 118),Z4624⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6211 u82 82),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2384,(R Z7159 u74 74),Z2384,Z2384⟩,Z3465,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R (R Z1526 u22 22) u26 26),Z6580,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),Z7468,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3759,(R Z5255 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5304 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1631 u28 28),Z6627,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2707 49),(R (R Z7544 u88 88) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3842⟩,⟨⟨Z378,(R (R Z5848 u112 112) u124 124),Z378,Z378⟩,⟨Z2010,(R (R Z6797 u68 68) u88 88),Z2010,Z2010⟩,⟨Z3018,(R Z7838 u118 118),Z3018,Z3018⟩,Z4322⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6098,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2214 u44 44),(R Z7032 u118 118),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3256 127),Z4708⟩,⟨⟨Z1192,Z6290,Z1192,Z1192⟩,⟨(R u49 Z2511 49),(R (R Z7208 u82 82) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3561,(R (R Z5062 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z5460 u96 96) u112 112),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1812 u100 100),Z6671,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7628 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3880⟩,⟨⟨(R Z484 u26 26),(R (R Z5958 u68 68) u74 74),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2038,(R Z6848 u68 68),Z2038,Z2038⟩,(R u63 Z3125 63),(R Z4448 u91 91)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z6143 u74 74),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2338,(R Z7081 u74 74),Z2338,Z2338⟩,(R u127 Z3292 127),(R (R (R Z4771 u72 72) u84 84) u91 91)⟩,⟨⟨(R u92 (R u90 Z1318 90) 92),(R Z6378 u88 88),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u113 Z2537 113),(R Z7272 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632,(R Z5145 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5698 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u38 Z1874 38),(R Z6723 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2884,Z7773,Z2884,Z2884⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z677,(R Z6000 u68 68),Z677,Z677⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z6872 u68 68) u118 118),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,Z3188,(R (R Z4540 u96 96) u112 112)⟩,⟨⟨(R Z1045 u22 22),(R Z6182 u82 82),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z2359 38),(R Z7141 u74 74),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3415,(R (R Z4811 u72 72) u124 124)⟩,⟨⟨Z1491,Z6498,Z1491,Z1491⟩,⟨(R u49 Z2597 49),(R Z7317 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3703,(R (R Z5218 u84 84) u112 112)⟩⟩,⟨⟨⟨Z300,(R Z5751 u96 96),Z300,Z300⟩,⟨(R u38 (R u34 Z1935 34) 38),(R (R Z6753 u68 68) u82 82),(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R u113 Z2943 113),(R Z7806 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z748 79),(R Z6035 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2136,(R (R Z6957 u88 88) u118 118),Z2136,Z2136⟩,(R Z3229 u118 118),Z4638⟩,⟨⟨Z1133,(R Z6223 u82 82),Z1133,Z1133⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7168 u74 74) u118 118),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3491,(R (R Z4865 u72 72) u100 100)⟩,⟨⟨(R u86 Z1534 86),(R Z6595 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2656,Z7485,Z2656,Z2656⟩,Z3763,(R (R Z5260 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u38 (R u34 Z1723 34) 38),Z6642,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u113 Z2743 113),(R Z7549 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3858⟩,⟨⟨(R u1 Z411 1),(R Z5865 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z2024,(R (R Z6802 u68 68) u88 88),Z2024,Z2024⟩,⟨(R u63 Z3031 63),(R Z7851 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4340⟩,⟨⟨(R Z887 u22 22),(R Z6106 u74 74),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2229,(R (R (R Z7039 u74 74) u82 82) u88 88),Z2229,Z2229⟩,(R u127 Z3261 127),(R Z4720 u112 112)⟩,⟨⟨Z1202,Z6318,Z1202,Z1202⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3591,(R (R Z5069 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5466 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1817,(R Z6695 u118 118),Z1817,Z1817⟩,⟨(R u127 Z2846 127),Z7705,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3885⟩,⟨⟨(R Z536 u12 12),(R (R Z5963 u68 68) u82 82),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u38 Z2042 38),(R (R Z6854 u68 68) u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u127 Z3151 127),(R Z4472 u96 96)⟩,⟨⟨Z971,(R Z6154 u74 74),Z971,Z971⟩,⟨Z2343,(R (R Z7088 u74 74) u88 88),Z2343,Z2343⟩,Z3324,(R (R Z4777 u72 72) u84 84)⟩,⟨⟨Z1356,(R Z6398 u88 88),Z1356,Z1356⟩,⟨(R u49 Z2543 49),(R Z7277 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642,(R Z5174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5714 u96 96) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1911,(R (R (R Z6731 u68 68) u74 74) u82 82),Z1911,Z1911⟩,⟨(R (R Z2907 u88 88) u118 118),Z7781,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨Z696,(R Z6008 u68 68),Z696,Z696⟩,⟨Z2089,(R Z6880 u68 68),Z2089,Z2089⟩,Z3197,(R Z4560 u100 100)⟩,⟨⟨(R u86 Z1052 86),(R Z6200 u82 82),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u38 Z2363 38),(R Z7149 u74 74),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3428,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨Z1497,Z6510,Z1497,Z1497⟩,⟨(R u49 Z2610 49),Z7377,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3718,(R (R Z5235 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5775 u100 100) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R (R Z6760 u68 68) u82 82),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u113 Z2956 113),Z7814,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4210 u84 84) u96 96)⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),Z6058,(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z2146,Z7002,Z2146,Z2146⟩,(R u63 Z3238 63),(R Z4658 u112 112)⟩,⟨⟨Z1154,(R Z6230 u82 82),Z1154,Z1154⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7172 u74 74) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3498,(R Z4886 u72 72)⟩,⟨⟨(R u90 (R u86 Z1544 86) 90),Z6604,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2665,(R Z7519 u88 88),Z2665,Z2665⟩,Z3769,(R (R (R Z5264 u84 84) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z5274 u84 84) u100 100),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6618,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7535 u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3813⟩,⟨⟨(R u79 Z346 79),(R Z5824 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1999,(R Z6770 u68 68),Z1999,Z1999⟩,⟨(R Z2989 u26 26),(R Z7821 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4236 u84 84)⟩,⟨⟨(R u15 Z767 15),Z6079,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2163 108),(R Z7014 u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3248 127),(R Z4680 u112 112)⟩,⟨⟨(R Z1180 u88 88),Z6250,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7186 u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3524,(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5431 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1786 u33 33),Z6652,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u38 Z2761 38),(R Z7561 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3864⟩,⟨⟨(R u65 Z449 65),Z5903,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u38 Z2031 38),(R Z6831 u68 68),(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R Z3092 u44 44),Z4360⟩,⟨⟨Z926,(R Z6126 u74 74),Z926,Z926⟩,⟨Z2318,(R (R Z7049 u74 74) u82 82),Z2318,Z2318⟩,(R u63 Z3268 63),(R Z4753 u72 72)⟩,⟨⟨(R Z1259 u26 26),Z6346,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),(R Z7262 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3613,(R Z5091 u96 96)⟩⟩,⟨⟨⟨Z148,(R Z5591 u91 91),Z148,Z148⟩,⟨(R u34 Z1830 34),(R Z6703 u118 118),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2859,(R Z7716 u118 118),Z2859,Z2859⟩,(R (R Z4000 u72 72) u91 91)⟩,⟨⟨(R u79 Z645 79),(R Z5970 u68 68),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2047,(R (R Z6861 u68 68) u118 118),Z2047,Z2047⟩,(R u127 Z3163 127),Z4496⟩,⟨⟨Z980,(R (R Z6163 u74 74) u118 118),Z980,Z980⟩,⟨Z2349,(R (R Z7094 u74 74) u88 88),Z2349,Z2349⟩,Z3357,(R (R Z4783 u72 72) u84 84)⟩,⟨⟨Z1452,Z6423,Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z7291 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3660,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5735 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1923,(R (R Z6742 u68 68) u74 74),Z1923,Z1923⟩,⟨Z2912,Z7797,Z2912,Z2912⟩,(R Z4148 u96 96)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z6023 u68 68) u118 118),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R Z2109 u33 33),(R Z6894 u74 74),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3209,(R Z4580 u100 100)⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z6207 u82 82),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u38 Z2368 38),(R Z7155 u74 74),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3460,(R (R (R Z4855 u72 72) u96 96) u112 112)⟩,⟨⟨Z1516,Z6572,Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z7392,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3738,(R (R Z5248 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5295 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6623 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z7539 u88 88),(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,Z3830⟩,⟨⟨Z375,(R Z5839 u112 112),Z375,Z375⟩,⟨Z2006,(R (R Z6777 u68 68) u118 118),Z2006,Z2006⟩,⟨(R u90 Z3009 90),(R Z7830 u118 118),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R (R Z4248 u84 84) u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6094 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7020 u118 118),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,(R u127 Z3252 127),(R Z4696 u112 112)⟩,⟨⟨Z1189,Z6278,Z1189,Z1189⟩,⟨Z2478,(R (R Z7204 u82 82) u88 88),Z2478,Z2478⟩,Z3553,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z5452 u124 124),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z1791 u33 33),(R Z6666 u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u63 Z2814 63),(R Z7565 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5947 u118 118),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z2035,(R Z6836 u68 68),Z2035,Z2035⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4432 u91 91) u100 100)⟩,⟨⟨Z940,(R Z6138 u74 74),Z940,Z940⟩,⟨Z2328,(R Z7062 u74 74),Z2328,Z2328⟩,(R u63 Z3272 63),(R (R Z4764 u72 72) u112 112)⟩,⟨⟨(R u90 Z1271 90),(R Z6368 u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2533 113),(R Z7268 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5653 u96 96) u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1843 u44 44),(R Z6711 u118 118),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2875,(R Z7730 u118 118),Z2875,Z2875⟩,(R Z4018 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z5996 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6867 u68 68) u118 118),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,Z3175,(R Z4524 u96 96)⟩,⟨⟨Z989,(R Z6172 u82 82),Z989,Z989⟩,⟨(R u38 Z2353 38),(R Z7121 u74 74),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3397,(R Z4806 u72 72)⟩,⟨⟨Z1473,Z6438,Z1473,Z1473⟩,⟨(R u113 Z2569 113),(R Z7313 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3684,(R (R Z5212 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z6747 u68 68) u74 74),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u49 Z2930 49),Z7802,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4168⟩,⟨⟨(R u15 Z730 15),(R Z6031 u74 74),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2133,(R (R Z6915 u82 82) u118 118),Z2133,Z2133⟩,(R Z3225 u118 118),Z4632⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z6218 u82 82),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2393,(R Z7160 u74 74),Z2393,Z2393⟩,Z3467,(R (R Z4860 u72 72) u100 100)⟩,⟨⟨(R u90 (R u86 Z1531 86) 90),Z6587,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2645,Z7470,Z2645,Z2645⟩,Z3760,(R (R Z5256 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5305 u84 84) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6631,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R Z7545 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3847⟩,⟨⟨Z379,(R Z5852 u124 124),Z379,Z379⟩,⟨Z2015,(R (R Z6798 u68 68) u88 88),Z2015,Z2015⟩,⟨(R u63 Z3019 63),Z7839,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4324⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6099,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2217 108),Z7033,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3257 127),(R Z4710 u112 112)⟩,⟨⟨Z1199,Z6292,Z1199,Z1199⟩,⟨(R u49 Z2514 49),(R (R Z7209 u82 82) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3572,(R (R Z5063 u84 84) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z5461 u96 96),Z88,Z88⟩,⟨(R Z1813 u100 100),Z6690,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R Z7630 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3881⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z5959 u68 68) u74 74),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z2039,(R Z6849 u68 68),Z2039,Z2039⟩,(R u63 Z3127 63),(R Z4452 u91 91)⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R Z6144 u74 74),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2339,(R (R Z7082 u74 74) u88 88),Z2339,Z2339⟩,Z3317,(R (R Z4772 u72 72) u84 84)⟩,⟨⟨(R u92 (R u90 Z1327 90) 92),(R Z6379 u88 88),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u113 Z2540 113),(R Z7274 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637,(R (R Z5146 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5709 u96 96) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u38 Z1879 38),(R Z6724 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2891,Z7778,Z2891,Z2891⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z683,(R Z6003 u68 68),Z683,Z683⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z6873 u68 68),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,Z3194,(R Z4544 u96 96)⟩,⟨⟨(R Z1046 u22 22),(R Z6190 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2360,(R Z7144 u74 74),Z2360,Z2360⟩,Z3417,(R Z4812 u72 72)⟩,⟨⟨Z1494,Z6502,Z1494,Z1494⟩,⟨(R u49 Z2598 49),(R Z7319 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3704,(R Z5219 u84 84)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5764 u100 100) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R (R Z6755 u68 68) u82 82),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨(R u113 Z2946 113),Z7807,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4188⟩,⟨⟨(R u79 Z749 79),(R Z6036 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z2141 34),Z6985,(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R u63 Z3233 63),Z4640⟩,⟨⟨Z1141,(R (R Z6226 u82 82) u118 118),Z1141,Z1141⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7169 u74 74),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3493,(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u86 Z1535 86),Z6598,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2657,(R Z7494 u88 88),Z2657,Z2657⟩,Z3764,(R (R Z5261 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5309 u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u38 (R u34 Z1725 34) 38),Z6643,(R u38 (R u34 Z1725 34) 38),(R u38 (R u34 Z1725 34) 38)⟩,⟨(R u113 Z2744 113),(R (R Z7550 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3859⟩,⟨⟨(R u1 Z414 1),Z5879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2027,(R (R Z6803 u68 68) u88 88),Z2027,Z2027⟩,⟨(R u63 Z3037 63),(R Z7852 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4344⟩,⟨⟨(R Z888 u26 26),(R Z6110 u74 74),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2241 u75 75),(R (R Z7042 u74 74) u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u127 Z3263 127),(R Z4724 u124 124)⟩,⟨⟨(R Z1204 u22 22),Z6322,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u113 Z2525 113),(R (R Z7214 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3593,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5490 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u34 Z1819 34),(R Z6696 u118 118),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u127 Z2847 127),Z7706,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3922 u91 91)⟩,⟨⟨Z618,(R (R Z5964 u68 68) u82 82),Z618,Z618⟩,⟨(R u38 Z2043 38),(R Z6855 u68 68),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u127 Z3152 127),(R Z4476 u100 100)⟩,⟨⟨Z973,(R Z6155 u74 74),Z973,Z973⟩,⟨Z2344,(R (R Z7089 u74 74) u88 88),Z2344,Z2344⟩,Z3325,(R (R Z4778 u72 72) u84 84)⟩,⟨⟨(R Z1363 u28 28),Z6406,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z7282 u82 82),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3644,(R Z5176 u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5715 u96 96) u100 100) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1918 u102 102),(R (R (R Z6734 u68 68) u74 74) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7791,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z4048 u72 72)⟩,⟨⟨Z705,(R Z6014 u68 68),Z705,Z705⟩,⟨(R Z2104 u33 33),(R (R Z6881 u68 68) u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3198,(R Z4564 u100 100)⟩,⟨⟨(R u86 Z1053 86),(R Z6202 u82 82),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2364,(R (R Z7150 u74 74) u118 118),Z2364,Z2364⟩,Z3451,(R Z4846 u72 72)⟩,⟨⟨Z1500,Z6518,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z7379,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3719,(R (R (R Z5236 u84 84) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z5779 u100 100) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R (R Z6761 u68 68) u82 82),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u113 Z2958 113),(R Z7815 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4212 u84 84) u96 96)⟩,⟨⟨(R u15 Z760 15),Z6067,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z2153 34),Z7006,(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u63 Z3239 63),(R Z4660 u112 112)⟩,⟨⟨Z1167,(R Z6231 u82 82),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7174 u82 82) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3500,(R Z4888 u72 72)⟩,⟨⟨(R u90 Z1545 90),Z6606,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2666,(R (R Z7520 u88 88) u118 118),Z2666,Z2666⟩,Z3771,(R (R Z5265 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18076 ok18076)
