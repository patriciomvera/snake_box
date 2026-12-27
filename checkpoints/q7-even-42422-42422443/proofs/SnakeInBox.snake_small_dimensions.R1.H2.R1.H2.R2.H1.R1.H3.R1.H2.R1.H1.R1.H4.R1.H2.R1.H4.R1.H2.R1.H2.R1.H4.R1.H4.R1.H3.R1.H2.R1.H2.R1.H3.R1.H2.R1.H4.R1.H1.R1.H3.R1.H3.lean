import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s26123 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715317487938654404632) (lf 57349) (lf 57349)) (node (lf 532513) (lf 9150593980134220103758) (lf 532513) (lf 532513)) (node (lf 14832771275) (lf 8707800032884510294036) (lf 14832771275) (lf 14832771275)) (lf 1135043461982863588)) (node (node (lf 5033271307) (lf 864776894657429532) (lf 5033271307) (lf 5033271307)) (node (lf 33538393350157) (lf 134154512228434) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973368901) (lf 118759604551728) (lf 5973368901) (lf 5973368901)) (lf 2040049)) (node (node (lf 1677893651) (lf 9150593959243499175976) (lf 1677893651) (lf 1677893651)) (node (lf 136902151184567) (lf 1062950676256882696) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 134154378739792) (lf 68725987057693) (lf 68725987057693)) (lf 3440961)) (node (node (lf 6107127827) (lf 9298023799943902789678) (lf 6107127827) (lf 6107127827)) (node (lf 106115490054304) (lf 990893082487259148) (lf 106115490054304) (lf 106115490054304)) (lf 66528037642341) (lf 3482023))) (node (node (node (lf 1089541) (lf 864774695634173976) (lf 1089541) (lf 1089541)) (node (lf 15302197380) (lf 666607518017028104) (lf 15302197380) (lf 15302197380)) (node (lf 15906414733) (lf 936839987327270950) (lf 15906414733) (lf 15906414733)) (lf 206716307161176)) (node (node (lf 3020136461) (lf 7084387479601361141788) (lf 3020136461) (lf 3020136461)) (node (lf 35737416622125) (lf 7231754255613330292744) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215052822) (lf 972885277557686320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178761)) (node (node (lf 1677910035) (lf 963870381587218476) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 8707800026287440527368) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1098997068951388220) (lf 1843297) (lf 1843297)) (lf 3244363)) (node (node (lf 85837127663781805736280076) (lf 9298167915131978907694) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 8707800028486463782924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9150666052579048063144) (lf 3441021))) (node (node (node (lf 1613957) (lf 8855256894083166552088) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 891794096455729172) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 1098997067474993190) (lf 113813078204559) (lf 113813078204559)) (lf 8255332443)) (node (node (lf 927837190347636870) (lf 9298167905236374257692) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 62126769446953) (lf 747672308155727880) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901657) (lf 972892974139195440) (lf 8120901657) (lf 8120901657)) (lf 3522841)) (node (node (lf 13745439023113) (lf 1080969471201902636) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 7231790286609372577804) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1098992671844335690) (lf 1925349) (lf 1925349)) (lf 3359063)) (node (node (lf 121508719730829) (lf 9150449853951027707962) (lf 121508719730829) (lf 121508719730829)) (node (lf 15638143175) (lf 846758097833033748) (lf 15638143175) (lf 15638143175)) (lf 13429734148749317144620) (lf 95660598984739))) (node (node (node (lf 2751537159) (lf 9298122867041077215256) (lf 2751537159) (lf 2751537159)) (node (lf 58827831894059) (lf 16376070239) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843409) (lf 8560136020396645777450) (lf 1843409) (lf 1843409)) (lf 16980353213)) (node (node (lf 3422724115) (lf 8265006128515753967656) (lf 3422724115) (lf 3422724115)) (node (lf 169328817618964) (lf 945830694041813000) (lf 169328817618964) (lf 169328817618964)) (node (lf 104576584825608357357895706) (lf 1098992670233722930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359023)) (node (node (lf 101715094446217) (lf 1080987063388209196) (lf 101715094446217) (lf 101715094446217)) (node (lf 138551351550138) (lf 801717702841729036) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443613413) (lf 1098999269853724760) (lf 16443613413) (lf 16443613413)) (lf 3539297)) (node (node (lf 778255) (lf 8855401031261475225664) (lf 778255) (lf 778255)) (node (lf 1044953874094915720) (lf 945857086750343188) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 62129722499121) (lf 864786790463569966)))) (node (node (node (node (lf 548869) (lf 8855139800492854706200) (lf 548869) (lf 548869)) (node (lf 12953329821) (lf 8265123247394833252438) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 8560262109091584475156) (lf 15906463941) (lf 15906463941)) (lf 138554908754148)) (node (node (lf 10403029131) (lf 1008892084880769052) (lf 10403029131) (lf 10403029131)) (node (lf 11068316686594672508940) (lf 1044956066809110620) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5570600981) (lf 16376070192) (lf 5570600981) (lf 5570600981)) (lf 1974465)) (node (node (lf 1677893637) (lf 9298275998224501112872) (lf 1677893637) (lf 1677893637)) (node (lf 106115288604825) (lf 7748479262460251439112) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709890977949) (lf 134154915610712) (lf 123709890977949) (lf 123709890977949)) (lf 3547567)) (node (node (lf 12550643867) (lf 9150512897748741242926) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 7231970430594467725324) (lf 680003) (lf 680003)) (lf 13282196226605860044900) (lf 3375481))) (node (node (node (lf 1409392645) (lf 1008889885857513496) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 882782499154460684) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062963874826322060) (lf 134151559053350) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16712114393)) (node (node (lf 85771370446980) (lf 7600923335263932383260) (lf 85771370446980) (lf 85771370446980)) (node (lf 3288719401) (lf 8559919828922833928200) (lf 3288719401) (lf 3288719401)) (node (lf 118761685926038) (lf 134153572483120) (lf 118761685926038) (lf 118761685926038)) (lf 3326217)) (node (node (lf 5838659603) (lf 1116992771199516716) (lf 5838659603) (lf 5838659603)) (node (lf 103366643826858) (lf 8117540244724680163336) (lf 103366643826858) (lf 103366643826858)) (node (lf 12986944728738600517664) (lf 7453376426261984362564) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408207)) (node (node (lf 103914386186389) (lf 7600923349557583544374) (lf 103914386186389) (lf 103914386186389)) (node (lf 15503909063) (lf 1098999264753451020) (lf 15503909063) (lf 15503909063)) (lf 7315742763) (lf 3383707))) (node (node (node (lf 4764803079) (lf 8043645190834743672856) (lf 4764803079) (lf 4764803079)) (node (lf 12416524455) (lf 972858889748545556) (lf 12416524455) (lf 12416524455)) (node (lf 114363102445710) (lf 846770192460939306) (lf 114363102445710) (lf 114363102445710)) (lf 68727732019293)) (node (node (lf 2214699017) (lf 837761893560320040) (lf 2214699017) (lf 2214699017)) (node (lf 3959873587) (lf 7748380183268449107976) (lf 3959873587) (lf 3959873587)) (node (lf 123709622509721) (lf 134154512121904) (lf 123709622509721) (lf 123709622509721)) (lf 3359007)) (node (node (lf 84628054144109948558278664) (lf 1008919572671741996) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221912093) (lf 6272640659568023879692) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 8560262142076933308496) (lf 1990887) (lf 1990887)) (lf 3178841)) (node (node (lf 8117414157133615939724) (lf 8043744288718243676218) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638077637) (lf 945837291111579668) (lf 15638077637) (lf 15638077637)) (lf 16175177957) (lf 105557411594275))) (node (node (node (lf 9740061028098481635332) (lf 9298239960631389061144) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 936857580520210502) (lf 102816082649227) (lf 102816082649227)) (node (lf 6107586579) (lf 846774590507466800) (lf 6107586579) (lf 6107586579)) (lf 139104127525053)) (node (node (lf 5570453523) (lf 8265069178910537269288) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1062924286098276360) (lf 1499191) (lf 1499191)) (node (lf 120960977617050) (lf 1044938479991849020) (lf 120960977617050) (lf 120960977617050)) (lf 3375413)) (node (node (lf 119309428007049) (lf 1135039055815114796) (lf 119309428007049) (lf 119309428007049)) (node (lf 532543) (lf 891789696731316236) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 1099008067020619880) (lf 1876165) (lf 1876165)) (lf 3342691)) (node (node (lf 1319055) (lf 8855419045659984740416) (lf 1319055) (lf 1319055)) (node (lf 50033081278475) (lf 1062950677062189076) (lf 50033081278475) (lf 50033081278475)) (lf 13577312604388730732592) (lf 1135002771930857507)))) (node (node (node (node (lf 1138821) (lf 7895963151853741735960) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062808) (lf 9150593984532266614870) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14832771269) (lf 8707908119275567382548) (lf 14832771269) (lf 14832771269)) (lf 8121147479)) (node (node (lf 13624270987) (lf 7084333436405832597532) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 134155988697183) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241689621) (lf 972880879511109680) (lf 6241689621) (lf 6241689621)) (lf 3187075)) (node (node (lf 86321931657349) (lf 927837185984806956) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116998273120780456) (lf 1098981672298709000) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980386013) (lf 134156257788012) (lf 16980386013) (lf 16980386013)) (lf 3293509)) (node (node (lf 12550627467) (lf 8855401021365870575662) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 8707709956493916209164) (lf 1728707) (lf 1728707)) (lf 16712016103) (lf 3473785))) (node (node (node (lf 10000343173) (lf 7084333434206809341976) (lf 10000343173) (lf 10000343173)) (node (lf 127005338443943) (lf 945832893937762316) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 8707709970787567370278) (lf 1695823) (lf 1695823)) (lf 136905641107641)) (node (node (lf 385039) (lf 8855301932278463594524) (lf 385039) (lf 385039)) (node (lf 7583703087) (lf 666607514862911496) (lf 7583703087) (lf 7583703087)) (node (lf 6510288983) (lf 1062960569982206000) (lf 6510288983) (lf 6510288983)) (lf 3326221)) (node (node (lf 12282175639) (lf 1008908577555300396) (lf 12282175639) (lf 12282175639)) (node (lf 1548349) (lf 1098999264485015560) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 8560262135479863541828) (lf 15101305049) (lf 15101305049)) (lf 3178833)) (node (node (lf 88521223348365) (lf 8265069186607118663734) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 828753600833699860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726059) (lf 83567380365336))) (node (node (node (lf 11208351879) (lf 9298023787849274884120) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 134150351478804) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223439) (lf 134151827488810) (lf 6510223439) (lf 6510223439)) (lf 1711436586065559612)) (node (node (lf 5436219401) (lf 1008898681950535720) (lf 5436219401) (lf 5436219401)) (node (lf 133603213631667) (lf 828755799051681800) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950553) (lf 134154914824240) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 10330573015638421438472) (lf 1008923970718318636) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8389107757) (lf 8707610877302113878028) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 1099005866386718800) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 270359) (lf 7896134310629814681664) (lf 270359) (lf 270359)) (node (lf 15637979273) (lf 1062930883168043028) (lf 15637979273) (lf 15637979273)) (lf 7584211047) (lf 119852807774252))) (node (node (node (lf 92919001325701) (lf 7895963154052764991516) (lf 92919001325701) (lf 92919001325701)) (node (lf 128655344099466) (lf 134153975357514) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410953375891) (lf 1062947375842476080) (lf 120410953375891) (lf 120410953375891)) (lf 1007711)) (node (node (lf 14161191059) (lf 8265105207707556298792) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 882806691161735176) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 972885284000301124) (lf 6510321755) (lf 6510321755)) (lf 3424567)) (node (node (lf 7969822186296669536392) (lf 7600896323561772761134) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581121) (lf 990868890009862156) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 3309929)) (node (node (lf 87971266216078) (lf 9150593972437638709312) (lf 87971266216078) (lf 87971266216078)) (node (lf 12175328519691862294538) (lf 8560136008302017871892) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8255332403) (lf 1116998268757737507)))) (node (node (node (node (lf 1204359) (lf 9297915701458217795608) (lf 1204359) (lf 1204359)) (node (lf 15369314437) (lf 9150593986731289870426) (lf 15369314437) (lf 15369314437)) (node (lf 14832771213) (lf 8707628905994274553894) (lf 14832771213) (lf 14832771213)) (lf 2039929)) (node (node (lf 1155085) (lf 8264925057125391384604) (lf 1155085) (lf 1155085)) (node (lf 11745444006) (lf 6272523563778688778248) (lf 11745444006) (lf 11745444006)) (node (lf 1761367) (lf 891820483057057840) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 83572884127876) (lf 1080959575597105196) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116998273120665752) (lf 1098986070345285640) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 794719) (lf 8560226102284798001212) (lf 794719) (lf 794719)) (lf 3227975)) (node (node (lf 33537050976269) (lf 9150566940944269787182) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613957) (lf 1098986070613721100) (lf 1613957) (lf 1613957)) (lf 15638241449) (lf 3219847))) (node (node (node (lf 1155205) (lf 8855220865286147522584) (lf 1155205) (lf 1155205)) (node (lf 1035923583082487942) (lf 1062926485121916940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 1098992669428416550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8389615731)) (node (node (lf 13892706443) (lf 8855364982673246896156) (lf 13892706443) (lf 13892706443)) (node (lf 4362477613) (lf 8117233999950018412552) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348761) (lf 990906273405468720) (lf 53332287348761) (lf 53332287348761)) (lf 3375385)) (node (node (lf 12282159239) (lf 927847081589604396) (lf 12282159239) (lf 12282159239)) (node (lf 4094124077) (lf 6124985642184786214924) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 1099005865581412420) (lf 876647) (lf 876647)) (lf 3375445)) (node (node (lf 121508719763613) (lf 7896071256936496496698) (lf 121508719763613) (lf 121508719763613)) (node (lf 13356277897) (lf 1098969578475929620) (lf 13356277897) (lf 13356277897)) (lf 62129722712109) (lf 92361929850915))) (node (node (node (lf 13356032135) (lf 8043744270026546003992) (lf 13356032135) (lf 13356032135)) (node (lf 15637749897) (lf 16375341104) (lf 15637749897) (lf 15637749897)) (node (lf 1712335) (lf 990893084500525098) (lf 1712335) (lf 1712335)) (lf 16980549853)) (node (node (lf 10035389090458612383756) (lf 7084333443002902364200) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 133053122240658) (lf 846751500763267080) (lf 133053122240658) (lf 133053122240658)) (node (lf 1794139) (lf 134155988697136) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 101715094462601) (lf 1008926169741606956) (lf 101715094462601) (lf 101715094462601)) (node (lf 139101174472891) (lf 6936741460621285212172) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906709733) (lf 1099005866520936530) (lf 15906709733) (lf 15906709733)) (lf 3440993)) (node (node (lf 221199) (lf 9150512907644345892928) (lf 221199) (lf 221199)) (node (lf 15638143113) (lf 882806691967041556) (lf 15638143113) (lf 15638143113)) (lf 1974385) (lf 138546787147820))) (node (node (node (lf 756688309476966532) (lf 9297915703657241051164) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416811) (lf 1044949469739343952) (lf 59926672416811) (lf 59926672416811)) (node (lf 1089988771729391762) (lf 108863999754288) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2072825)) (node (node (lf 14161240211) (lf 8265123222106065813544) (lf 14161240211) (lf 14161240211)) (node (lf 101167352037526) (lf 945857085945036808) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241869853) (lf 972888582535184458) (lf 6241869853) (lf 6241869853)) (lf 3522875)) (node (node (lf 1946378259) (lf 8043645202929371578414) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047604256) (lf 846777894411141132) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 127558852591782) (lf 3309933)) (node (node (lf 6509830173) (lf 9298276011418640646208) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 8707745989688981749780) (lf 15772377291) (lf 15772377291)) (lf 16309182643) (lf 1008919579315667022))))) (node (node (node (node (node (lf 90117) (lf 7084252369413516525592) (lf 90117) (lf 90117)) (node (lf 794657) (lf 9298167932724164952142) (lf 794657) (lf 794657)) (node (lf 15906513099) (lf 1098992668220456980) (lf 15906513099) (lf 15906513099)) (lf 1135043461982863588)) (node (node (lf 2885902347) (lf 927827290380140572) (lf 2885902347) (lf 2885902347)) (node (lf 59927477755949) (lf 990910671653404760) (lf 59927477755949) (lf 59927477755949)) (node (lf 5973368853) (lf 120958627840048) (lf 5973368853) (lf 5973368853)) (lf 2040033)) (node (node (lf 1946329107) (lf 9298167911833444024360) (lf 1946329107) (lf 1946329107)) (node (lf 101717107875993) (lf 134152767733768) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369885) (lf 134154512957522) (lf 8389369885) (lf 8389369885)) (lf 3473729)) (node (node (lf 6107389979) (lf 8043708253324154880046) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1044936278015803404) (lf 565315) (lf 565315)) (lf 62129454227497) (lf 3506545))) (node (node (node (lf 872488965) (lf 927825091356885016) (lf 872488965) (lf 872488965)) (node (lf 1867908) (lf 134149546172424) (lf 1867908) (lf 1867908)) (node (lf 15906611341) (lf 945847186716229670) (lf 15906611341) (lf 15906611341)) (lf 1693419988264484952)) (node (node (lf 9887652997285959254020) (lf 8264979100320919928860) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719405) (lf 7674476113383164837896) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748167) (lf 990899676335603760) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 1677910023) (lf 981884780365135916) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 1098992667415150600) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 8560280145480326545468) (lf 53332555800657) (lf 53332555800657)) (lf 3293515)) (node (node (lf 85837127663780156267462668) (lf 9150666020136072118318) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 1098992667683586060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1925227) (lf 3506557))) (node (node (node (lf 1105927) (lf 9297978751853001097240) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 909808494965243924) (lf 57727649128487) (lf 57727649128487)) (node (lf 114363102478534) (lf 1099005863568146470) (lf 114363102478534) (lf 114363102478534)) (lf 8255332411)) (node (node (lf 1006739465) (lf 9298275991627431346204) (lf 1006739465) (lf 1006739465)) (node (lf 7583703081) (lf 828753600028393480) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769369) (lf 990907372917112880) (lf 66526963769369) (lf 66526963769369)) (lf 3391773)) (node (node (lf 18143619751945) (lf 1116998268757737516) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575917) (lf 8117234002149041668108) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1098997069890912330) (lf 1990885) (lf 1990885)) (lf 3408215)) (node (node (lf 6936696433977169445004) (lf 9298023806540972556346) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14564253833) (lf 882786895388868628) (lf 14564253833) (lf 14564253833)) (lf 13429788191944845590572) (lf 95662008287276))) (node (node (node (lf 1677795333) (lf 8265123213309972791320) (lf 1677795333) (lf 1677795333)) (node (lf 90068884478223274941366282) (lf 936856481008582724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1974481) (lf 8707709972986590625834) (lf 1974481) (lf 1974481)) (lf 139104664527069)) (node (node (lf 5570207763) (lf 8855301938875533361192) (lf 5570207763) (lf 5570207763)) (node (lf 20669939732) (lf 972852292208689160) (lf 20669939732) (lf 20669939732)) (node (lf 121510733439179) (lf 1099005864373452850) (lf 121510733439179) (lf 121510733439179)) (lf 3440943)) (node (node (lf 119309428007061) (lf 1117015860944044076) (lf 119309428007061) (lf 119309428007061)) (node (lf 1135012671898730652) (lf 101164465389580) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1941733) (lf 8707908156658962727000) (lf 1941733) (lf 1941733)) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 9150548936441364922432) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044953874766020744) (lf 972878684514615316) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 62129454063665) (lf 1008901980485435427)))) (node (node (node (node (lf 90119) (lf 9297861658262689251352) (lf 90119) (lf 90119)) (node (lf 15100813469) (lf 8855419057754612645974) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 8707836061681529323540) (lf 13624713357) (lf 13624713357)) (lf 138555110105316)) (node (node (lf 11476770955) (lf 1080949679992438812) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 1062970465587028060) (lf 1433647) (lf 1433647)) (node (lf 6241853509) (lf 882808885621522480) (lf 6241853509) (lf 6241853509)) (lf 1843393)) (node (node (lf 204821) (lf 819750793317302316) (lf 204821) (lf 204821)) (node (lf 136902151184553) (lf 7969840191345168711688) (lf 136902151184553) (lf 136902151184553)) (node (lf 16980353243) (lf 134155184046172) (lf 16980353243) (lf 16980353243)) (lf 3178821)) (node (node (lf 14698127515) (lf 9298086850338686091310) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 7674692288364302270476) (lf 1614019) (lf 1614019)) (lf 13282160193960349040680) (lf 3408249))) (node (node (node (lf 4630618117) (lf 1080947480969183256) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 891789698409218060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970472298791052) (lf 846777896155971622) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16712114361)) (node (node (lf 1171471) (lf 7896071240443822080028) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 8707493781512778776584) (lf 62125695688745) (lf 62125695688745)) (node (lf 118761685827734) (lf 909835981346619440) (lf 118761685827734) (lf 118761685827734)) (lf 3178765)) (node (node (lf 5838921751) (lf 1135007169977434156) (lf 5838921751) (lf 5838921751)) (node (lf 103366643826842) (lf 8560262102494514708488) (lf 103366643826842) (lf 103366643826842)) (node (lf 12986944728738600452128) (lf 8560226106682844512324) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457359)) (node (node (lf 121506572230805) (lf 8265006136212335362102) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430036103) (lf 8707908114877520871436) (lf 14430036103) (lf 14430036103)) (lf 8255266891) (lf 3473791))) (node (node (node (lf 4765048839) (lf 8265006119719660945432) (lf 4765048839) (lf 4765048839)) (node (lf 11342766217) (lf 990873288258060308) (lf 11342766217) (lf 11342766217)) (node (lf 113813011087502) (lf 882798990016774186) (lf 113813011087502) (lf 113813011087502)) (lf 68726792364093)) (node (node (lf 3288440841) (lf 864783491727196200) (lf 3288440841) (lf 3288440841)) (node (lf 63225610002451) (lf 7969741112153366380552) (lf 63225610002451) (lf 63225610002451)) (node (lf 16711885015) (lf 990910671452045360) (lf 16711885015) (lf 16711885015)) (lf 3490079)) (node (node (lf 10330573015638421454868) (lf 1080977167783411756) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723839311917) (lf 747674507178983436) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990891) (lf 8707836094666878156880) (lf 1990891) (lf 1990891)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 9298122885732774887482) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027366537) (lf 972858889278455828) (lf 14027366537) (lf 14027366537)) (lf 16980517101) (lf 105557613084716))) (node (node (node (lf 92919001325703) (lf 756690502258327580) (lf 92919001325703) (lf 92919001325703)) (node (lf 102266259726474) (lf 990900776048754758) (lf 102266259726474) (lf 102266259726474)) (node (lf 63227757748243) (lf 882803388063301680) (lf 63227757748243) (lf 63227757748243)) (lf 1139544861982818492)) (node (node (lf 10134659219) (lf 8855364989270316662824) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 134149545787400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120960977551514) (lf 1062952878501363772) (lf 120960977551514) (lf 120960977551514)) (lf 3391797)) (node (node (lf 6789122479188201341064) (lf 1135043453861691436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516155) (lf 909804095509233676) (lf 516155) (lf 516155)) (lf 1892455) (lf 3178857)) (node (node (lf 1269911) (lf 9150566950839874437184) (lf 1269911) (lf 1269911)) (node (lf 12175328519692063694914) (lf 134152767832084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 132506990739664) (lf 927847081589604387)))) (node (node (node (node (lf 1204357) (lf 8264898033328603856920) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 9298167937122211463254) (lf 319523) (lf 319523)) (node (lf 15906513093) (lf 1099005862360186900) (lf 15906513093) (lf 15906513093)) (lf 8121147447)) (node (node (lf 11476885643) (lf 7600842270470639566876) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 134156257165407) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1531274456747098180) (lf 1044938474622779440) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 3195139)) (node (node (lf 702645114753925252) (lf 963865983540641836) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120780440) (lf 7674728314962298044424) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101304989) (lf 8560172059089269456956) (lf 15101304989) (lf 15101304989)) (lf 3342661)) (node (node (lf 14698111115) (lf 9298122879135705120814) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 1098981672567144460) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 3506553))) (node (node (node (lf 1122437) (lf 7600842268271616311320) (lf 1122437) (lf 1122437)) (node (lf 100616656707719) (lf 972854491702034444) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 8560172046994641551398) (lf 44535523139655) (lf 44535523139655)) (lf 16712016089)) (node (node (lf 647183) (lf 9150449837458353291292) (lf 647183) (lf 647183)) (node (lf 35737416605737) (lf 828743704423596040) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901719) (lf 134153975185456) (lf 8120901719) (lf 8120901719)) (lf 3457297)) (node (node (lf 14429659287) (lf 1080966172666970156) (lf 14429659287) (lf 14429659287)) (node (lf 4362575931) (lf 8707908112678497615880) (lf 4362575931) (lf 4362575931)) (node (lf 123709890961569) (lf 8707836088069808390212) (lf 123709890961569) (lf 123709890961569)) (lf 3211601)) (node (node (lf 103914654638229) (lf 8855401025763917086774) (lf 103914654638229) (lf 103914654638229)) (node (lf 14027382981) (lf 6936723450620822208532) (lf 14027382981) (lf 14027382981)) (lf 15772246187) (lf 864774695634100248))) (node (node (node (lf 13355835527) (lf 8265069170114444247064) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 107756703440944) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965263) (lf 846777896424407082) (lf 7583965263) (lf 7583965263)) (lf 14020088513050138345532)) (node (node (lf 10035244966473235529736) (lf 1080956277062205480) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 133603213598867) (lf 6936741458422261956616) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101272217) (lf 1062970465587003440) (lf 15101272217) (lf 15101272217)) (lf 3227943)) (node (node (lf 84122774184073) (lf 1080981565829988396) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 1098969577939058700) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 1099008065410007120) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 270351) (lf 8043708263219759530048) (lf 270351) (lf 270351)) (node (lf 15638143185) (lf 134150351093780) (lf 15638143185) (lf 15638143185)) (lf 7584211023) (lf 131948912074796))) (node (node (node (lf 10268778629) (lf 8264898035527627112476) (lf 10268778629) (lf 10268778629)) (node (lf 1053944579064422538) (lf 945870277333106768) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605092909203) (lf 134152364376112) (lf 133605092909203) (lf 133605092909203)) (lf 974959)) (node (node (lf 12013723795) (lf 8855401018067335692328) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 891813890416492552) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 134153573433412) (lf 68725987057755) (lf 68725987057755)) (lf 3506487)) (node (node (lf 7969822190145161576584) (lf 8855274920576303972398) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1441187619047702576) (lf 1044912086343614476) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638257863) (lf 3178861)) (node (node (lf 2214830105) (lf 9298167925027583557696) (lf 2214830105) (lf 2214830105)) (node (lf 14698537163) (lf 8707709960891962720276) (lf 14698537163) (lf 14698537163)) (lf 7718199347) (lf 1116998268757762112)))) (node (node (node (node (lf 1204363) (lf 783709901133545496) (lf 1204363) (lf 1204363)) (node (lf 1376388) (lf 9150666047623862812768) (lf 1376388) (lf 1376388)) (node (lf 15906513037) (lf 101166210220070) (lf 15906513037) (lf 15906513037)) (lf 66528440295513)) (node (node (lf 1946263563) (lf 8855220867485170778140) (lf 1946263563) (lf 1946263563)) (node (lf 11745443982) (lf 630578717843881992) (lf 11745443982) (lf 11745443982)) (node (lf 103367511432038939215151174) (lf 909834881834975280) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3318163)) (node (node (lf 85771907383428) (lf 1116988373152940076) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 7969930263337716285448) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 8707800054874742849596) (lf 778331) (lf 778331)) (lf 3293511)) (node (node (lf 85835946946058649289785356) (lf 9298140893534214635566) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 7969930265536739541004) (lf 1630279) (lf 1630279)) (lf 16712081641) (lf 3375485))) (node (node (node (lf 13221601413) (lf 9150368770466037219352) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981128999046) (lf 134149814607884) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929432590) (lf 8560235097389424853030) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8389615723)) (node (node (lf 11745222791) (lf 8043744272225569259548) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446957) (lf 8559955857719852957704) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 1044949469739221040) (lf 66526426882073) (lf 66526426882073)) (lf 3408153)) (node (node (lf 14429642887) (lf 963875879145439276) (lf 14429642887) (lf 14429642887)) (node (lf 4094124061) (lf 666609713886167052) (lf 4094124061) (lf 4094124061)) (node (lf 942115) (lf 1099008064604700740) (lf 942115) (lf 942115)) (lf 3391829)) (node (node (lf 103914386137229) (lf 8043645209526441345082) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564335815) (lf 828755799856988180) (lf 14564335815) (lf 14564335815)) (lf 68727060930661) (lf 92363473387560))) (node (node (node (lf 7305658333200028598407) (lf 8265105198911463276568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 134152364744754) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15101206735) (lf 1062950678538584106) (lf 15101206735) (lf 15101206735)) (lf 16980549821)) (node (node (lf 10035389090458612383752) (lf 8264925063722461151272) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 133053390676114) (lf 882780298319101960) (lf 133053390676114) (lf 133053390676114)) (node (lf 104576584825608357357961290) (lf 134156257165360) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244331)) (node (node (lf 119309428007063) (lf 1080983764853276716) (lf 119309428007063) (lf 119309428007063)) (node (lf 139100906021021) (lf 7231889365801174908940) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 1099008065544224850) (lf 16443580645) (lf 16443580645)) (lf 3473761)) (node (node (lf 778267) (lf 9298086860234290741312) (lf 778267) (lf 778267)) (node (lf 1044953874766020804) (lf 891813891221798932) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 62129856946281) (lf 837765192095219747))) (node (node (node (lf 1138699) (lf 783712100156801052) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 1062963868517261392) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970752647314) (lf 111063023042608) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2072817)) (node (node (lf 14161436819) (lf 8855419032465845207080) (lf 14161436819) (lf 14161436819)) (node (lf 100617260679318) (lf 972878683709308936) (lf 100617260679318) (lf 100617260679318)) (node (lf 68725718605853) (lf 972891881070067792) (lf 68725718605853) (lf 68725718605853)) (lf 3350935)) (node (node (lf 3959660571) (lf 8265006131814288850990) (lf 3959660571) (lf 3959660571)) (node (lf 106115557171361) (lf 882806691430170636) (lf 106115557171361) (lf 106115557171361)) (lf 1908841) (lf 3375473)) (node (node (lf 270361) (lf 8265105228598277226574) (lf 270361) (lf 270361)) (node (lf 14698504331) (lf 1098986071150592020) (lf 14698504331) (lf 14698504331)) (lf 134156727763122) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 155653) (lf 7895909108658213191704) (lf 155653) (lf 155653)) (node (lf 6510092321) (lf 9150666037728258162766) (lf 6510092321) (lf 6510092321)) (node (lf 14027415693) (lf 1098993767732101140) (lf 14027415693) (lf 14027415693)) (lf 138555110105330)) (node (node (lf 5033517067) (lf 963856087935975452) (lf 5033517067) (lf 5033517067)) (node (lf 59926672416781) (lf 1044953867785855064) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241804357) (lf 127555697705008) (lf 6241804357) (lf 6241804357)) (lf 2040001)) (node (node (lf 1946361877) (lf 9150666016837537234984) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297257) (lf 7231970428395444469768) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305051) (lf 1044953873154637912) (lf 15101305051) (lf 15101305051)) (lf 3506497)) (node (node (lf 10537361555) (lf 8265069182209072152622) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1062950676525318156) (lf 581699) (lf 581699)) (lf 66527500738601) (lf 3539313))) (node (node (node (lf 1409359877) (lf 963853888912719896) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 666609717040283660) (lf 1368103) (lf 1368103)) (node (lf 1062970472298791108) (lf 972868784883105830) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 206716307046488)) (node (node (lf 10537246859) (lf 9150422815860589019164) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688749) (lf 7969624018563054534664) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1044942872669356080) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 3691192343) (lf 1008906378532012076) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 8560235080896750436360) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 8707908141265799938108) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342667)) (node (node (lf 85837127663781805736230924) (lf 9298239972726016966702) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430101703) (lf 1098993767195230220) (lf 14430101703) (lf 14430101703)) (lf 8255283307) (lf 3539325))) (node (node (node (lf 1543577607) (lf 7600923333064909127704) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241161) (lf 936830092729516052) (lf 57727112241161) (lf 57727112241161)) (node (lf 936862535504150670) (lf 1099008062591434790) (lf 936862535504150670) (lf 936862535504150670)) (lf 8255135803)) (node (node (lf 3288457225) (lf 783718697226567720) (lf 3288457225) (lf 3288457225)) (node (lf 7583834161) (lf 6936723444023752441864) (lf 7583834161) (lf 7583834161)) (node (lf 12691900407449987498008) (lf 1044950569250865200) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3490077)) (node (node (lf 48929945329673) (lf 1135012667535654956) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 8559955859918876213260) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1098993771758633040) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 8117288054694580748428) (lf 8265069188806141919290) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15637995657) (lf 891794094777827348) (lf 15637995657) (lf 15637995657)) (lf 16175177963) (lf 102258474057763))) (node (node (node (lf 2751537157) (lf 8855446045267516456984) (lf 2751537157) (lf 2751537157)) (node (lf 90068884532266470469812234) (lf 972885278027612228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 8707746001783609655338) (lf 1728595) (lf 1728595)) (lf 139104664527037)) (node (node (lf 3422740499) (lf 9150449844055423057960) (lf 3422740499) (lf 3422740499)) (node (lf 169328817618964) (lf 990866690986606600) (lf 169328817618964) (lf 169328817618964)) (node (lf 120960977617098) (lf 1099008063396741170) (lf 120960977617098) (lf 120960977617098)) (lf 3506479)) (node (node (lf 101715631349897) (lf 1135030259721961516) (lf 101715631349897) (lf 101715631349897)) (node (lf 138551150198940) (lf 846753699786522636) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 1099008065946878040) (lf 16443547845) (lf 16443547845)) (lf 3195235)) (node (node (lf 1319067) (lf 9298122889031309770816) (lf 1319067) (lf 1319067)) (node (lf 1044953874766004360) (lf 990893083024130068) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 13577312605488510795824) (lf 1116988373152940067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 756688303235072024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 9150566962934502342742) (lf 12953329817) (lf 12953329817)) (node (lf 15906611403) (lf 1098997066267033620) (lf 15906611403) (lf 15906611403)) (lf 8121147507)) (node (node (lf 13624254603) (lf 1116978477548273692) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 134155183317084) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241853461) (lf 936852081955274800) (lf 6241853461) (lf 6241853461)) (lf 1135043461647171776)) (node (node (lf 237589) (lf 837765192095219756) (lf 237589) (lf 237589)) (node (lf 136902151184537) (lf 8560136001704948105224) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 1062977067757174888) (lf 14832853149) (lf 14832853149)) (lf 3195205)) (node (node (lf 12550627475) (lf 8043744282121173909550) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 8117414146134136815628) (lf 1630403) (lf 1630403)) (lf 13282196222757368004648) (lf 3424633))) (node (node (node (lf 4630683653) (lf 1116976278525018136) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 909804096918732812) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970471896088716) (lf 972878685722574886) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 136905641238745)) (node (node (lf 122891) (lf 8043645193033766928412) (lf 122891) (lf 122891)) (node (lf 4362477615) (lf 1098955284019249160) (lf 4362477615) (lf 4362477615)) (node (lf 118211594469526) (lf 134153706717232) (lf 118211594469526) (lf 118211594469526)) (lf 3195149)) (node (node (lf 10268893331) (lf 864793387331960876) (lf 10268893331) (lf 10268893331)) (node (lf 103366643761306) (lf 8707836055084459556872) (lf 103366643761306) (lf 103366643761306)) (node (lf 12986944728738332016672) (lf 8707800059272789360708) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490127)) (node (node (lf 103914386186381) (lf 8855301946572114755638) (lf 103914386186381) (lf 103914386186381)) (node (lf 127008023109831) (lf 1099005861823315980) (lf 127008023109831) (lf 127008023109831)) (lf 7181262891) (lf 3506559))) (node (node (node (lf 11208302727) (lf 8855301930079440338968) (lf 11208302727) (lf 11208302727)) (node (lf 15637749927) (lf 1044916484390510612) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 972870983906361386) (lf 1712209) (lf 1712209)) (lf 1711436586065690716)) (node (node (lf 5435924489) (lf 927833887449907240) (lf 5435924489) (lf 5435924489)) (node (lf 63225878437907) (lf 1098969577670623240) (lf 63225878437907) (lf 63225878437907)) (node (lf 14564384921) (lf 1044953867785797680) (lf 14564384921) (lf 14564384921)) (lf 3522847)) (node (node (lf 10330573011789929414664) (lf 1117005965339246636) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311901) (lf 6936723446222775697420) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1098997070293565520) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 9298167921729048674362) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638143173) (lf 990873288056373268) (lf 15638143173) (lf 15638143173)) (lf 16980484325) (lf 113254932701228))) (node (node (node (lf 10268778631) (lf 6715371533333206204444) (lf 10268778631) (lf 10268778631)) (node (lf 128655344124075) (lf 134153706922054) (lf 128655344124075) (lf 128655344124075)) (node (lf 102158438020456222074355730) (lf 936846584397054000) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1007735)) (node (node (lf 10403094675) (lf 9150512894450206359592) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 1098976174740488200) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120410617757850) (lf 134153036562492) (lf 120410617757850) (lf 120410617757850)) (lf 3424565)) (node (node (lf 7969714099905612644488) (lf 8264961095818015064110) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 516151) (lf 936825693676109836) (lf 516151) (lf 516151)) (lf 7047274567) (lf 3211625)) (node (node (lf 1269903) (lf 9298140903429819285568) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 7231970434992514236436) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1990771) (lf 927847081589628992)))) (node (node (node (node (lf 1597573) (lf 8855193843688383250456) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 9150666042126304673878) (lf 352291) (lf 352291)) (node (lf 14027366541) (lf 1099008061383475220) (lf 14027366541) (lf 14027366541)) (lf 7986896983)) (node (node (lf 13624500363) (lf 7895990175650529263644) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 5460866824533992112136) (lf 96218744414351) (lf 96218744414351)) (node (lf 1531274456747098132) (lf 1062952873400696880) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 3219847)) (node (node (lf 702645114753925252) (lf 981880382318559276) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116994424628641944) (lf 8560172030501967134728) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16980353181) (lf 8707746011679214305340) (lf 16980353181) (lf 16980353181)) (lf 3162439)) (node (node (lf 14698373275) (lf 8265123225404600696878) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 7674728317161321299980) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175145189) (lf 3539321))) (node (node (node (lf 13221568645) (lf 8043564126041450856472) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 990868890211549196) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 1098986072358551590) (lf 61028197556295) (lf 61028197556295)) (lf 16711884985)) (node (node (lf 5301985295) (lf 9298023790048298139676) (lf 5301985295) (lf 5301985295)) (node (lf 3288703017) (lf 6936642379230459625480) (lf 3288703017) (lf 3288703017)) (node (lf 5973401625) (lf 945870276460675120) (lf 5973401625) (lf 5973401625)) (lf 3490065)) (node (node (lf 12282159251) (lf 1116994970222805036) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026781) (lf 1099005861554880520) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272273) (lf 1098997069488259140) (lf 15101272273) (lf 15101272273)) (lf 3162451)) (node (node (lf 121506840682645) (lf 9150666024534118629430) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564253893) (lf 8560036929110215540756) (lf 14564253893) (lf 14564253893)) (lf 1941613) (lf 783712100156727324))) (node (node (node (lf 11208417415) (lf 8855364980474223640600) (lf 11208417415) (lf 11208417415)) (node (lf 12416524425) (lf 129749620351024) (lf 12416524425) (lf 12416524425)) (node (lf 7584096337) (lf 882806693443436586) (lf 7584096337) (lf 7584096337)) (lf 1711436585126035516)) (node (node (lf 10035389081661311385608) (lf 1116985074618040360) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 102266796662930) (lf 8707628889501600137224) (lf 102266796662930) (lf 102266796662930)) (node (lf 16711884953) (lf 134155183292464) (lf 16711884953) (lf 16711884953)) (lf 3309863)) (node (node (lf 101715094462613) (lf 1117010363385823276) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570745373) (lf 765688905688498188) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258181) (lf 1098997070427783250) (lf 7047258181) (lf 7047258181)) (lf 3375457)) (node (node (lf 778273) (lf 8265069192104676802624) (lf 778273) (lf 778273)) (node (lf 14564335753) (lf 1098976175545794580) (lf 14564335753) (lf 14564335753)) (lf 7584210991) (lf 136347495456812))) (node (node (node (lf 11342520453) (lf 8855193845887406506012) (lf 11342520453) (lf 11342520453)) (node (lf 33538393350187) (lf 972891875097378896) (lf 33538393350187) (lf 33538393350187)) (node (lf 1089990970954113218) (lf 103366441533488) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 974943)) (node (node (lf 14161207443) (lf 9150548923247225389096) (lf 14161207443) (lf 14161207443)) (node (lf 101167352135846) (lf 909828288926007304) (lf 101167352135846) (lf 101167352135846)) (node (lf 53332555816989) (lf 972886383511928902) (lf 53332555816989) (lf 53332555816989)) (lf 3359035)) (node (node (lf 7969822190145161560200) (lf 7600923345159537033262) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1441187619047702560) (lf 1062926485121531916) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15638257831) (lf 3195245)) (node (node (lf 270365) (lf 9150666030031676768320) (lf 270365) (lf 270365)) (node (lf 15772278987) (lf 1098981673104015380) (lf 15772278987) (lf 15772278987)) (lf 16443662547) (lf 1135012667535654947)))) (node (node (node (node (lf 1597579) (lf 819738698689380376) (lf 1597579) (lf 1597579)) (node (lf 1867944) (lf 9298240000213807661152) (lf 1867944) (lf 1867944)) (node (lf 15906611397) (lf 846767993437683750) (lf 15906611397) (lf 15906611397)) (lf 1693419988264484952)) (node (node (lf 3020005387) (lf 9150368772665060474908) (lf 3020005387) (lf 3020005387)) (node (lf 11745411214) (lf 828739306377019400) (lf 11745411214) (lf 11745411214)) (node (lf 103366625961301253300994070) (lf 936856480001851440) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326211)) (node (node (lf 85772108734596) (lf 1135002771930857516) (lf 85772108734596) (lf 85772108734596)) (node (lf 67623924883483) (lf 8117504215927661133832) (lf 67623924883483) (lf 67623924883483)) (node (lf 778327) (lf 1098992670904811580) (lf 778327) (lf 778327)) (lf 3162443)) (node (node (lf 85837127537679366701088780) (lf 8855446057362144362542) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 8117504218126684389388) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175145129) (lf 3391869))) (node (node (node (lf 1220741) (lf 9297942723055982067736) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652230) (lf 101165002645524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912858300615) (lf 1098993768940060710) (lf 114912858300615) (lf 114912858300615)) (lf 8389615707)) (node (node (lf 13892706439) (lf 8265105201110486532124) (lf 13892706439) (lf 13892706439)) (node (lf 7583703085) (lf 8707529810309797806088) (lf 7583703085) (lf 7583703085)) (node (lf 8120967257) (lf 1062963868517138480) (lf 8120967257) (lf 8120967257)) (lf 3424537)) (node (node (lf 14429905047) (lf 981890277923356716) (lf 14429905047) (lf 14429905047)) (node (lf 8389107771) (lf 828743704692031500) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 1098992671575900230) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597)) (node (node (lf 121506572181645) (lf 8265006138411358617658) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638077639) (lf 6936741465019331723284) (lf 15638077639) (lf 15638077639)) (lf 68727060930605) (lf 1008898681950502947))) (node (node (node (lf 1122313) (lf 8855401009271242670104) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 118759604609112) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 134152768012330) (lf 15101206735) (lf 15101206735)) (lf 16980484317)) (node (node (lf 10035389090458612367368) (lf 8855220874082240544808) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 4094058517) (lf 891787497708060680) (lf 4094058517) (lf 4094058517)) (node (lf 104575551798932480008470554) (lf 134152768077874) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3309867)) (node (node (lf 101715631349909) (lf 1117012562409111596) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472861) (lf 8560054939110678544396) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 8560280160873489334360) (lf 15638241477) (lf 15638241477)) (lf 3490145)) (node (node (lf 188431) (lf 8043744292016778559552) (lf 188431) (lf 188431)) (node (lf 972891882010476680) (lf 909828289731313684) (lf 972891882010476680) (lf 972891882010476680)) (lf 62129722695761) (lf 837765192699297838))) (node (node (node (lf 1812045835) (lf 819740897712635932) (lf 1812045835) (lf 1812045835)) (node (lf 59927477723179) (lf 134154378010704) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 114361557975088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2072801)) (node (node (lf 7748434236364146507923) (lf 9150566937645734903848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 990893082218823688) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389402717) (lf 1044949475108126800) (lf 8389402717) (lf 8389402717)) (lf 3375425)) (node (node (lf 6107144219) (lf 8855301942174068244526) (lf 6107144219) (lf 6107144219)) (node (lf 12953559225) (lf 936849886958714892) (lf 12953559225) (lf 12953559225)) (lf 66528037642343) (lf 3441009)) (node (node (lf 4362346521) (lf 8265123242996786741326) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 8117504222524730900500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139104933028083) (lf 702645107706527768))))) (node (node (node (node (node (lf 286725) (lf 8264843990133075312664) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 9298239990318203011150) (lf 10805813401) (lf 10805813401)) (node (lf 14832722117) (lf 8117540251321749930004) (lf 14832722117) (lf 14832722117)) (lf 136355885498596)) (node (node (lf 9597722763) (lf 981870486713892892) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 134154914881624) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241804309) (lf 129754720993328) (lf 6241804309) (lf 6241804309)) (lf 1974497)) (node (node (lf 1946361877) (lf 9298239969427482083368) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297241) (lf 7674692286165279014920) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 1062968271664152664) (lf 139103322218715) (lf 139103322218715)) (lf 3522881)) (node (node (lf 10537361547) (lf 8855364992568851546158) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 134152767766540) (lf 614467) (lf 614467)) (lf 66528037642281) (lf 3252619))) (node (node (node (lf 4630585349) (lf 981868287690637336) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 76972189679628) (lf 30239724216359) (lf 30239724216359)) (node (lf 990906280788394124) (lf 1062940778772693030) (lf 990906280788394124) (lf 990906280788394124)) (lf 16712114409)) (node (node (lf 10537246853) (lf 9297996768450533867548) (lf 10537246853) (lf 10537246853)) (node (lf 35737416622121) (lf 8117197971152999383048) (lf 35737416622121) (lf 35737416622121)) (node (lf 118761685926086) (lf 1062957271447273520) (lf 118761685926086) (lf 118761685926086)) (lf 3293449)) (node (node (lf 5838675991) (lf 1080963973643681836) (lf 5838675991) (lf 5838675991)) (node (lf 846779546229620890) (lf 1098993766926794760) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106389051217826615441096736) (lf 1099008064067829820) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3359055)) (node (node (lf 86322065875085) (lf 9298276001523035996206) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165191) (lf 1098997065730162700) (lf 13893165191) (lf 13893165191)) (lf 7315742795) (lf 3359103))) (node (node (node (lf 2617319431) (lf 7896071238244798824472) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 945837291984273428) (lf 57727649128457) (lf 57727649128457)) (node (lf 114363102478478) (lf 101166478655530) (lf 114363102478478) (lf 114363102478478)) (lf 2072701)) (node (node (lf 5435940873) (lf 819747494782402600) (lf 5435940873) (lf 5435940873)) (node (lf 1466419) (lf 7231871349203642138632) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1062964968028782640) (lf 15101272279) (lf 15101272279)) (lf 3522845)) (node (node (lf 10330320810210796666888) (lf 981897974504865836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8389140541) (lf 1098959682334261260) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 8117540284307098763344) (lf 1925351) (lf 1925351)) (lf 3490135)) (node (node (lf 8117414157133615939732) (lf 8855364999165921312826) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14564335813) (lf 936830091722620948) (lf 14564335813) (lf 14564335813)) (lf 16980484331) (lf 102259078152236))) (node (node (node (lf 2751668233) (lf 9150593950447406153752) (lf 2751668233) (lf 2751668233)) (node (lf 90068884532267569981440010) (lf 134153572704324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 8707908131370195288106) (lf 6107619411) (lf 6107619411)) (lf 139104664395965)) (node (node (lf 3422773267) (lf 9298023796645367906344) (lf 3422773267) (lf 3422773267)) (node (lf 20670021652) (lf 1044909887320358920) (lf 20670021652) (lf 20670021652)) (node (lf 990912328639266970) (lf 882808893406216252) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162419)) (node (node (lf 119309428072601) (lf 1117024657037197356) (lf 119309428072601) (lf 119309428072601)) (node (lf 138551351550108) (lf 882782497342357516) (lf 138551351550108) (lf 138551351550108)) (node (lf 2007269) (lf 1099005867192025180) (lf 2007269) (lf 2007269)) (lf 3309923)) (node (node (lf 1319063) (lf 8265123235300205346880) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 1044936278552674324) (lf 1663051) (lf 1663051)) (lf 13577312605488242360368) (lf 1116988373153112110)))) (node (node (node (node (lf 1106053) (lf 7600815246673852039192) (lf 1106053) (lf 1106053)) (node (lf 15100813465) (lf 9298140915524447191126) (lf 15100813465) (lf 15100813465)) (node (lf 15906463885) (lf 1098999265290321940) (lf 15906463885) (lf 15906463885)) (lf 8121147495)) (node (node (lf 11476787339) (lf 1134992876326191132) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 1062977062656868447) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5973254165) (lf 945859281344233520) (lf 5973254165) (lf 5973254165)) (lf 3162371)) (node (node (lf 86321931657363) (lf 864786790262095916) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614182553) (lf 8707709954294892953608) (lf 136901614182553) (lf 136901614182553)) (node (lf 139103053766813) (lf 134155989352552) (lf 139103053766813) (lf 139103053766813)) (lf 3227973)) (node (node (lf 14698111123) (lf 8265105211006091182126) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 8560136003903971360780) (lf 1663171) (lf 1663171)) (lf 16175145191) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1134990677302935576) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 936825694683004940) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970472298741900) (lf 1044936279760633894) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 136905641238713)) (node (node (lf 122887) (lf 8265006121918684200988) (lf 122887) (lf 122887)) (node (lf 62126769446959) (lf 6124985639985762959368) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777753) (lf 1044946171204288560) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 10268893319) (lf 963872580610506796) (lf 10268893319) (lf 10268893319)) (node (lf 102816283967642) (lf 1098997065461727240) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709890961617) (lf 1098993770953326660) (lf 123709890961617) (lf 123709890961617)) (lf 3539279)) (node (node (lf 121508719730843) (lf 9150449851752004452406) (lf 121508719730843) (lf 121508719730843)) (node (lf 118211393151111) (lf 747678905225494548) (lf 118211393151111) (lf 118211393151111)) (lf 15906726091) (lf 83565836787736))) (node (node (node (lf 13355786375) (lf 9150449835259330035736) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 1062930883168428052) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192783) (lf 1062942977795948586) (lf 62128917192783) (lf 62128917192783)) (lf 1711436586065690684)) (node (node (lf 5436219405) (lf 963862685005742120) (lf 5436219405) (lf 5436219405)) (node (lf 92487031319406406267060242) (lf 765686706665242632) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136903762043033) (lf 1062968266563715120) (lf 136903762043033) (lf 136903762043033)) (lf 3162407)) (node (node (lf 10330573015638421454856) (lf 1135020364117164076) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4094009373) (lf 7674593209172499939340) (lf 4094009373) (lf 4094009373)) (node (lf 1089999768121016514) (lf 1098999269316853840) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3490139)) (node (node (lf 270363) (lf 9298276008120105762874) (lf 270363) (lf 270363)) (node (lf 14564237449) (lf 1044916484390125588) (lf 14564237449) (lf 14564237449)) (lf 1135039063399416036) (lf 117653516083244))) (node (node (node (lf 11342520455) (lf 7600815248872875294748) (lf 11342520455) (lf 11342520455)) (node (lf 128654538793098) (lf 936859779543466058) (lf 128654538793098) (lf 128654538793098)) (node (lf 133605361377491) (lf 972875381952888880) (lf 133605361377491) (lf 133605361377491)) (lf 1007727)) (node (node (lf 12013707411) (lf 9298086847040151207976) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 846777894142705672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 936856486981271620) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 7969822190145161576596) (lf 8855256906177794457646) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 516143) (lf 972854491231944716) (lf 516143) (lf 516143)) (lf 7047274535) (lf 3228009)) (node (node (lf 1237135) (lf 8855446067257749012544) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 7674692292762348781588) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986896947) (lf 963875879145439267)))) (node (node (node (node (lf 1138823) (lf 9150341748868272947224) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 8855446081551400173658) (lf 417827) (lf 417827)) (node (lf 15906611409) (lf 6936741474914936373286) (lf 15906611409) (lf 15906611409)) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 8043564128240474112028) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218677297294) (lf 6124949611188743929864) (lf 96218677297294) (lf 96218677297294)) (node (lf 1531274456746983444) (lf 134153035546672) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 3227907)) (node (node (lf 85772108734610) (lf 1008901980485435436) (lf 85772108734610) (lf 85772108734610)) (node (lf 9150449853405433495704) (lf 8707745983091911983112) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1135030266232520860) (lf 1098986073834946620) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3211591)) (node (node (lf 1286173) (lf 8855419035764380090414) (lf 1286173) (lf 1286173)) (node (lf 1876165) (lf 8707745985290935238668) (lf 1876165) (lf 1876165)) (lf 16712016101) (lf 3187075))) (node (node (node (lf 10000375941) (lf 8264925054926368129048) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 1044912086343999500) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 7969885243834116915238) (lf 43435743043599) (lf 43435743043599)) (lf 1121530463204868280)) (node (node (lf 11745222795) (lf 8265069172313467502620) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672361) (lf 7969660047360073564168) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769431) (lf 972891874627551280) (lf 66526963769431) (lf 66526963769431)) (lf 3522833)) (node (node (lf 14429642899) (lf 1135009369000722476) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 1099008060578168840) (lf 68723839311931) (lf 68723839311931)) (node (lf 1013430876934635680) (lf 1098999268511547460) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3293523)) (node (node (lf 103914654638221) (lf 7600923351756606799930) (lf 103914654638221) (lf 103914654638221)) (node (lf 15637995717) (lf 8707610881700160389140) (lf 15637995717) (lf 15637995717)) (lf 68727060930667) (lf 864776894657355804))) (node (node (node (lf 13355901063) (lf 9298086838244058185752) (lf 13355901063) (lf 13355901063)) (node (lf 15637881001) (lf 129749620613168) (lf 15637881001) (lf 15637881001)) (node (lf 1513271053890756686) (lf 972878685991010346) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980549869)) (node (node (lf 10035389090457404407816) (lf 1134999473395957800) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 133053390700723) (lf 101164196954120) (lf 133053390700723) (lf 133053390700723)) (node (lf 1117015867454570648) (lf 1062977062656868400) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326247)) (node (node (lf 119307280507029) (lf 1135024762163740716) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115557187741) (lf 828755799320117260) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 1098999269451071570) (lf 7315693637) (lf 7315693637)) (lf 3408225)) (node (node (lf 221207) (lf 8855365002464456196160) (lf 221207) (lf 221207)) (node (lf 15638077577) (lf 846777894948012052) (lf 15638077577) (lf 15638077577)) (lf 7449731119) (lf 138546786959395))) (node (node (node (lf 11342651529) (lf 9150341751067296202780) (lf 11342651529) (lf 11342651529)) (node (lf 26941055131661) (lf 990906273606893648) (lf 26941055131661) (lf 26941055131661)) (node (lf 981902380672499858) (lf 107764488110128) (lf 981902380672499858) (lf 981902380672499858)) (lf 14093861976347205419070)) (node (node (lf 12013756563) (lf 9298122875837170237480) (lf 12013756563) (lf 12013756563)) (node (lf 101167352135830) (lf 936849886690279432) (lf 101167352135830) (lf 101167352135830)) (node (lf 8389369947) (lf 134153707651142) (lf 8389369947) (lf 8389369947)) (lf 3440955)) (node (node (lf 1269787) (lf 7896071250339426730030) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779502624) (lf 134149814222860) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 15503777959) (lf 3244397)) (node (node (lf 4362346525) (lf 9298239982621621616704) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 7969876226739257507860) (lf 13893197963) (lf 13893197963)) (lf 16443662515) (lf 1135012667535679552)))) (node (node (node (node (lf 873778601320824964) (lf 837753097467297816) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15302197380) (lf 630578720997998600) (lf 15302197380) (lf 15302197380)) (node (lf 14832672909) (lf 882796790993518630) (lf 14832672909) (lf 14832672909)) (lf 206716307161192)) (node (node (lf 1946263557) (lf 9297942725255005323292) (lf 1946263557) (lf 1946263557)) (node (lf 26941189365801) (lf 6936606350433440595976) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215151126) (lf 945863679390810160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3350935)) (node (node (lf 1237015) (lf 864791188308672556) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 8560226073697495678984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1098993770416455740) (lf 778319) (lf 778319)) (lf 3195211)) (node (node (lf 85837127663781805736280084) (lf 9150593962542034059310) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 8560226075896518934540) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16712016041) (lf 3416479))) (node (node (node (lf 13221666949) (lf 7084369463003828371480) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 882786897200971796) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 8560262118987189125158) (lf 114912858300559) (lf 114912858300559)) (lf 8389615675)) (node (node (lf 13892968591) (lf 8855446047466539712540) (lf 13892968591) (lf 13892968591)) (node (lf 4362477609) (lf 1098959682065825800) (lf 4362477609) (lf 4362477609)) (node (lf 6510288921) (lf 134154377887792) (lf 6510288921) (lf 6510288921)) (lf 3490073)) (node (node (lf 1253401) (lf 1008911876090232876) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 6936642381429482881036) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 8560262136579375169606) (lf 1892581) (lf 1892581)) (lf 3539285)) (node (node (lf 121508719730837) (lf 8855301948771138011194) (lf 121508719730837) (lf 121508719730837)) (node (lf 14027382921) (lf 101165002260500) (lf 14027382921) (lf 14027382921)) (lf 13429788193594314408036) (lf 1008898681950724136))) (node (node (node (lf 1677795335) (lf 9150548914451132366872) (lf 1677795335) (lf 1677795335)) (node (lf 32438747488267) (lf 120958627864668) (lf 32438747488267) (lf 32438747488267)) (node (lf 16174948559) (lf 7231970447087142141994) (lf 16174948559) (lf 16174948559)) (lf 16980484285)) (node (node (lf 1543675923) (lf 8855274917277769089064) (lf 1543675923) (lf 1543675923)) (node (lf 20670021682) (lf 909801896485978120) (lf 20670021682) (lf 20670021682)) (node (lf 104576584825608357357961242) (lf 1098986073163857970) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391789)) (node (node (lf 119307817394325) (lf 1135026961187029036) (lf 119307817394325) (lf 119307817394325)) (node (lf 105565801365660) (lf 8707628891700623392780) (lf 105565801365660) (lf 105565801365660)) (node (lf 1908965) (lf 8707854113463434182744) (lf 1908965) (lf 1908965)) (lf 3514795)) (node (node (lf 778263) (lf 8265105220901695832128) (lf 778263) (lf 778263)) (node (lf 1044949476048404616) (lf 936849887495585812) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 62129722695729) (lf 864786790262095907))) (node (node (node (lf 2885787659) (lf 837755296490553372) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 990907373118521426) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241853523) (lf 115461069619248) (lf 6241853523) (lf 6241853523)) (lf 2072769)) (node (node (lf 1220629) (lf 8855446054063609479208) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 1044936277747367944) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321693) (lf 1062963873617641552) (lf 6510321693) (lf 6510321693)) (lf 3408193)) (node (node (lf 3959644179) (lf 9150449847353957941294) (lf 3959644179) (lf 3959644179)) (node (lf 12953559201) (lf 972878683977744396) (lf 12953559201) (lf 12953559201)) (lf 62129454243881) (lf 3457393)) (node (node (lf 6509830169) (lf 8855446074954330406990) (lf 6509830169) (lf 6509830169)) (node (lf 14027415749) (lf 8560226080294565445652) (lf 14027415749) (lf 14027415749)) (lf 139104933028069) (lf 6420169582758764707864))))))
set_option maxRecDepth 524288 in
private def p26123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c29e41e38d96078a364c6cd03c51a7636481e2801b1a7400646998d32003234bc69700191a4e349800c8d1f1a3c0064e6583f2146429587570f3e1e7431f8650863f0dac18f44df8a36137a24dc51d0935127e28e849e893b147424e44a18a3a128221dc51f08750fb61c383ec87e30e1c1f843eb870e0faa292c5190a49149e28c85269cc708142944e1b8496386a70cc3911c31378e1018de29b7f0dac6df4dbd870a36f2730c50f1b09002601e800887fb0e3c1fe4475872211d223ec39108f911de1c8847687630e341d8447b872211ea723c38d1c8d397e1838e429cbb158c6eb4e5b8ace05d272cc55b0c05395e0a58e558eb21af63c786bc9ca7182c11d857507c139462a486029c9f00fc08947478ebe1d1a378c78f0de139360338ad69c9706240e14e49841e134c0b94e4780b215dc1d84e45817602dc00f4e4382620bda294c5190a5111e61c884789c83147471e84670e961d343d4879f0eaa1d0c6f381d1093d38fe0fc8761033e1b1e38486c69c4308147104e3d8306191423384de9b9b37340ce4e3b897a12cc4ef452d8a3214b271cc4bd096623c271bc4c1097a12cc42d4e3583f213fc719c5191bce38c630e8e2f8eb21e363c7878c9c5b14640fc84ff0a5138ae4f0846713d138a65fd8d35090634ba61ecc0f1a6e12246ab44798bf211e261ac3a909552ee65dc8c3d091230d2713cbf51a3e122468b4e2599522f4c2448cc888f303ec23c4e2387c20f9421e83b09c4314642948dc506ed387e0be846709b938760f281eb02d5386e019804d00f13866078847a9c2f081c0b54e15872203c423c4e13872211e2708c56d009216340348e0f8ee21a9e3a986a69c1b02c41484e0b83120722704c5b3012a09c25c8c20907012d662b3822296ab2d545af8b5904f22e425afcd6d04ea2d7a5aacb5516ca09f45ba4c638502318a703c5550b19381610a807f04c9360e1f28d8307c1380e12482f7047938067008ad7019a2d8a700c0cf01a22a72568cad11776051462b4dff807a044a6fecc1f048a32926fdc133095137de2fb832e9b3b0e1c2d68d9d1bed37e60f281eb02d937de10a808504c91c463a987109beb07940f581729bd715a46f54df38ace180a6f8c039043537be01c82229bdb199c3024deb8082087a305c5770c1537a6086819e9bcf12f42944de58baa0dbc15880b1051d378e28c84550a5537861c1855707291b9e3cb86e682eb00f4110417182e2079c0ba42eb86da0baa351c6a30e19377e2af821e9b870da46e14ddd804e0e526edc38d00a602fc1d84dd98abe375e01c821e8dc31ea43704dd58eae1b0e3cf86c29ba708346e8c13302e5373e28c85d30876369e2f38da70e4d37360ec80d89b97175415585e69b9302fc2234dc78a3208146e1852b1b8b1c143aec75f0eb9370e10283789b8300dc062801e9b7f19140c1831e839b17e407d82d88397072c0f281cc9b6b14f46da85c29b7b15c402583a28d471e6435146b98e821ea435c4dbb807a046a684c5671a1136e6348870a9b6f14f46dac7730f2e1d8a6d9c5df0b8136c62ee8daf8b4e17026d6c033043536ae2ef858a9b5302a40d381b103e1368638787778f0e1dda6cfc1ad0151365e09e82f68e3b1c743cb870a9b2b2bec0658c809b2310545bf4b6b827a12a238bc71d0f2e1aaa36cc1270c22053c31186d78d7e1d7c3c946d183d20a72367c36d024a184c17686230d2b1bbc3d48788823b157c10e4117823a004c08b431b811602a2063c5a70b85031607680eb03e10026124821a800f031c062800700120c6c2108d968637009c64e841b194d007636c86ce80133684011800908262db2004c02316e9001e06280b1018e019405980ab0636001c36b8027004a2f0c0108223004e008400480030a7e151464e84051936169c1f7871f0d2a1b4438b8c4b1b4a307c00e8c99034e06c405280591b0604e40f84007800e1b5e2b486d6800f009c6528c9d1b22001c6ca46d78042088a34fc69f0dad001e0048007000215c411483a10daa1c6e3a9871a8637031406380b31b42367c0118009000600045b683ff07662dac18d8b689b4f1ea43bd47158f2e1c72348c6910e29312e00380010ade08a2391c7150db31e5c3b5469b8f2e1b6218dc5a707de15b41d082679b461c7a00ec027193a307c0138025178600840048007000602a4202841b002e006c00e80890116326c6538c4b0b5a0fbc38f87230d2a1a6c38b86dd1b4a099c1318c99063609f42bb8d8319160d7c089820d026607c26d2c009000215b41d0476d8d2a1db26c8c0271b2200846528c1f049a08826d1c6950e2d3686013802316cd367e011802716ce2dcc01183c916d936761f78d930db9366e2e18d998e3a1e5c3b94d97882a32f26cac3bd1931364e34d87229b23157c2b48ca49b1f1e5c36746db8f0e1b6a6c6c0f10235362e06e8d898eb61ace3c086b2827304dc09d801e826b04e409a801e9b0f04bc096801e9b0b062c274460b80b208ea1bbc36906ed181630585430c09318e142827718c5217e25f84bd0962217a6c1c459076136065c080cb15f934362f185e11a1935fe2fb82d89afb079c0f581c89af712146814d798a920b4411e4d7783120caa6bacd750bc217746494d75992a178c6924d7380a201540f84d71832a13a26b7c037023535b6143828304fa2d526b5c20506e9) (q (ReplayFast.packedGroup 6 0xbb630b812b05d91bde37886f69c83390432a4dc1811637027d1c1250c260bb27d0c6111f2e1e4c3ae87470a5a074424f4f9f9f3e257c27a888e9f3f13cc28088869f3b161c7394f9b827a12b27ccc1ff029d3e5e30886209243049409389209f2b04947614f93830a070a7c8c0f901ea07c27c7c1c91c16061c1384ec383fe130c761473f83fa1ce61a383748d83125439c873f0e961b0426f81d702913e360c481f09f17062c7c4c3f909d53e1e27e84bf1c410bce6bc82f294373e1c50d845114093e1e22a845314013e1605f84489efb3df44b34f838732088a79dc12b1e753e0605283f7084d3dfe0d980c49efb11544b14f199e320e527bdc5b104dd3de61ad8eec9eef08141bb4ead8c8a3ab27bac50b1d913dce2fb86069bd305f427c8de89dd3080c22a84fd1dd13dc60fa845509fe3ba27b7c0b303ea11447b6ced71ed7362406c4237817608dc14e4f69805e02a27b2cf65031e0b527b3c04704553d960e684e89ec704140f9819e9ec318f43294f5f856217927aec4391eb71cac3ad4f59859236fa7a6c4fd03fe3d327abc5630b9d3d5607782d49ea704f42554f51826612aa7a7c2c3057a23527a6c4bf1e9714a47a4ce410ca13d1e05980b113113d1614e822f046e0c527a1ce4505393d061648c689e7f02fc14e4f3d83ba036a79dc61705d53ce61fd819309d53cde00c81129e6b0fcc79a472f8d921cba79ac4eb03da111a799c2fd1e413cc636381a09e5f1bb41734e6782c6045a6cec5bd057a11546f18e670eb619bc6ce4f2d8562246a795c6c70ca13ca601b80a89ccb14047324f278266377229ec76d0a793c9611682989e4710042764f21845a0a740f782f89da706547698d709e3f05fc18f4f1d817e0a6a78dc71307293ace13280470d321b72081c1031d653c662c68f178eda1c3278ac05d044a15ec12d4f139c8214a2788c3f3084d3c3e35e870106f13c362ad86069e1704c40b74e85840a3a12784c12708ce1272783c5410a96181a782c56704393c0e10d821d002215041374f018abe37ba77fc0331dfb158c1114efb8e8a1d620cec10703393be63a687569def019c06d4ef58d8a1c12779c0b301b13bc62af825702e93bbe0c28187003d0bce17982d89ddb06241964eeb8a5a39540a84ee18baa02c43aa875b0dc21acc3bf8de51dc20362774ced51bc53b9e2eb828e9dcb19ac771c03d16b13b8613f85e49dbf00f41114edd8e0a3b6e3ae852c9db30d341bb4ed78a0214aa76ac75b0efe1acc3aa86e1058602c42ea8dcb0ea6091406d4ed3839a0caa768c5b104d93b3e3b486fe9d9b16747194ecb8222043c00f46ad814616343b686ac9d93062c74d4ec79cf61792762c4591d313b0e2968ec19caa053a733ce671bc53afe1f384389d7b36242964ebb83de05aa75cc0b508753ade2808e889d6b041c0a54eb382f2067a744c1f908aa0af40508de31d121d6c0ec86b301b13ac630b812b09413abe22a82c51d093a062e98e808f4b0ddc74680d885a70634169832e8f0b1e142f246c78d8e1e92756c18309c13aae0f481ef02d93aa609882f89d4f09bc1974ea58aea08e2751c56304393a860c584ea9d3f174c21c4e9d82fa13ec31e84e09d370fcc2754e8983f23a2274cc3f31b913a5e1f9819509d53a561d284449d27041c0cf4e91874a1122747c1490d821d42746c6b50e093a2e01982209d13378c6ea81a09d0f1d743724e859d060dda188c17102620c42741cdc50a553a0605984389cff1dfc2f347858e0e1e1273ec0331bbd39ee737852c9cf31afc3824e7782fa18f473ac46709bd39ce2e985e69ce314ac737c75d0f051ade06d86b70bcd39b631e84de9cd707bc0b94e698a52399e3298e418ed21d5a71ecde31c6b362406d4e3388c617aa711c7110d95387e01e8dde9c1b02c406d4e038ab216826c5c4551b16378a3b3c1e30ecd1ade35b87849bbb0e942554dcf8166036a6e3c5010a5136a618d80a9016e0a5a6cec77f0bc935ae07d85f905b52d7e007801902351eb601b8da88f570e3c71147a99c0608e23d3c6111c811e7e25e8e328db312ec36c479d897a38d23ccc51b1c3d1e5e1408b5e8f1f0da46e34787889e373a3c0c51b1c791d7e0428d9c8ea70dbc706474f870637721bcc36906f10a3e1b7828e84cb08541324263842a098a295c5190a550e761c2839c87470e141d142ed86da0bb2115c213045508a6109822885230dbc14843ef870e0fba149c36f05250b3e10b82ce8e130da46b5437586d20dd21b9c36906e50e561c18394873f0e141cf43a1870a0e82236c38908d9137628d84dc89c3146c27044398a3e10e226dc51b09b51b2638486c88e0f1c2438346f98e121be2360c7090d811ade38486b683c71d7c0f146c58ebe1b12396c75f0e591bee3af874e8d6b1d7c35a46bf8ebe1afa006c6fb00191ac637d86b08d531bec35446998ea61a6239bc7530e6d1dfe3c0877e8e571e04395473d8f1e1cf2376c78f0dd91d163c787448ed31e7c3ce474d8f3e1d3239dc79f0e751bae3cf86ea8dbf1e7c36f47658f521d9234ec7a90d391d2e3d4874a8e831ea43a047278f521c9a37ac7a90de91bbe3d486ee8e431e1c39046af8f0e1aba399c7990e651d8e3cb87628d1f1e5c34747358f2e1cd233bc7ab0ced1d9e3d686768ecb1e9c33b453d8eca14f23b1c7630a791b363b4853c8d97) (ReplayFast.packedGroup 6 0x80c26182b38c26354214fc2b3053e25f26a8d0350a59352e6a885df1aa53006376912297ff30045ff4d499a92177c6a54c018bc617846084bff9802177c5ff51258216304c2ef8c14a247042c17351218986258288fc1ff223b130c296505b801e416a88dcf2f0e0144662058444a22f20a425b8824a22b130c25d89508dbb20b44b184b912a91a9e35386dca1fb0b0c87e4dbd8daa1c6c6de4edd840a3b72264c4c91ea1444e1928270a21307f48844fed82163fb2888c08b052d443e72b852c855f0b1441042ab85560abc16088c48557232c155890ea21b184c310510b8c421e4c35f9100a213130c76e50dfa1be234a883ce631b8a1c2276ecedd0e1144162b78f18a207006c05451018216052a87fc2b1058a243a87ec2b1118943ee35786d2a1f3184c31150f785720ad4471494b88a2252a87ac2c3058a232a879c0d11a311a8e351874e988738bc2964b359886090459a50f1868e235a388c71121ad43be1a38968a1db0ab448c492d925a0d1c1998936925b24b419e8944989715bc3b8c58b0ed61dc46c7871118960e52875c02b206340c41ca469fa1ae1a7c83f50e98d3e0e52562cb4d01962b12873c0cb161d43962b7858aa1c7159c69382851725438601e821aa1270bbc8499026a1bf0afc4a050dd8f12188278cc5551e313fb625d8fec9dd707fc7754fa1896e3e827a2c0bb1e893b8615e8ee0a15713c48554f5d80560e52732c4511eb90bce02a82f28f4f12dc3d34e37867a399242fce3710bd42de10190b6818f155c0634db18aa636c27d2c0bb1f493ade1aa8eb69d5f080c7574e7789f239da3ccc4f90f31379e28c8de69ecf09147b35033826240ca7c5c50d1f153b660fb8ed89daf07e476b4e9b8a163a6a764c50d1d9142e622d90b8a1b70d8486cc36703120cba86bc5550e9d15a62b48deea1ab177c46950d3853a09aa868c03d037e046a2a6c54d0272007c1d584aaa19f031408d50cd87ee02e42225037897a40da175c61305d5432e2af825aa19314ac7ad843aa18f082c29b50c583d6079c0e250c3831611bc28684e8a183143423d4b9b80a607c258dcb1b154b2a9406680d116dd2a9655280cf15c52c6e65b8b1b01962e6a85fc56f045139f612c8e7ca17b07f40a550bb896e3e5a508c4bf09fe301a433c10d0216200a42fc85f10ce217c25a8a10a173141479a50b7856202c422a8f6b1bc542d62de85e4a16702cc22985d3087542c60458270a15f174c82750ad9b0e05aa855c4b10f023be429350a983f2067a853c7610e0e370a852c2491d45428e17f816ea1431e34310509f8586036a84ec5f70c05403e2b3900ea137006c1fe509981de046a84bc1bb022d42566f583e0a127006416c45bf8e1e1ddc2df5091808e01a4114908f9b1e1a82846c0370231422e045826ea1131a446de4d8b8406362a843c14b1cf20dd278bcf171c0d42162b48edea10708fc6f5506d886641b2840c46712b540b621987730e2a40b283fc56f008e0914114507d8b6209c283dc20506f23714731472f8e5e10e283cc01104e141de22880b304063af406d50759c8e0f8278dc02b01461ac478d50738b62173a838c56720df00cc111506d809615c41d046978d2e1c84816506b837e045a834c12703fe12e4833ce570a5141962a082709f0715a47c15063812a16cc1fe506181de417e2fb82daa0bb191c28b505b802e02a2432c45310c941461629050a0b340fc7e781c4a0af159c6f74ee781de046205ac0b51dcd415626a8604a0a739bc29550518ba608042298e7f9cfe0de2827c4551bc639be73785e6a09b1abc34b504b84920a7273fce7f0e054126102863d09e60d1c823c739208b3b3c328447d81e211f2821c56302e937fe0778dfea08303c423b4e8b8ac63a2a81fc5631dbd40f62e785af084d40ee0ca832ca073117c22450378a3213f46f390359c5e1882819c30305f140c678b858a82cf012c114407d80fa1a3a0adc16702b607c2817c08100921a3a816c08107dd40ae2b6804907410fbe2d383eea05316a413f8e04a04f0bbc11d4f678ade3d9a812c56d0b19408e17782d8a043138c70c501f86ea40768038620a03718c46f650198ab617d43168606a02f198c80ac5610c11404e0a28068a02316a42e1500f8c62181a806c6310c09402e310900986f2401e3838794a00b15047f1469f8d3e1c4a801c5a90b81400604083ee9fff0a8c15c897c9ffb15b42c54ffb84ce0fba7fcc2b10b813fde15882c510613fd62fa8e129fe71c6c3654ff1918a0ab44654fef81d21a3a7f6c1271f2e3fae36b814a9fd3158433186009fcf138c23a4fe5809201a27f1c54b0c053f1e09f8fc69fc317d470a4fdf801e006408c4fdd8cca18227edc7110e9d09ce2d9809504e514f629e858c9db73b6c37946939b461a4a7ecc57700b208f27ebc56d07393f5604080a29fa717d43004fd18eee170a6d9c5531b653f3e2b18dee9f9b01fc0514fcb837a35ba7e4c6630c093f1e30c83129f8b15b47e1c04907453f062518e149f7f03c408c4fbd8bea38627ddc0331f73159c1104f5f8baa3d7a7dbc36b0c7e1d923d2c201058a1e927dac47309593ece31f86529f6307a42234faf88b237227d6c13302d93eae279863d03f23b5c1a98f489ebb080c0598f5d0a593ea610683809d1b3a341bc4fa789e614aa7d2cd7305393bce10184511de5))) (q (q (ReplayFast.packedGroup 6 0x3ee2fc80fa9893312413f8c9484f709ec6b68c4e91bb23742609212a40b48141bc52159f2211da909c4bd109528460838a10833b07cc0ce4f77840a14b46e28f76a423184424d48c3871a0e2c1f048a58c7a05f427d84de866b0cd419b834d11490cd64618335139d42762b0909ca41f2c0c0658b86a30705dc8c1520d896e310c85d520b80ee096a18fc1eb03de025c6c342eb85d6075c18f5209897a46ea903c4bd09fa3d2a902d0070c49480e5be80cb15ed4806025822a8daf049c36b8f969d27140c7494ef589763bd261acc350a9d47fe1d284aca3fb0cec19e88b4a2e745cc31051fb8a123a828fcc0b3016226128fbc3531399069608281a4a3eb178c2f08d68937718f44dd51f389e622b28f8c2050a5947be3b4864c81ab035429551ed86a633b2793c4cd1e4d03ee07d847a875f0ac4448405b875e016a8f5d1eb058a47b28f5c9ef055a26727fbcff723d547b6158897aa3d721341568838a3d30cec4e051e7821605328b0c25504960be268dc4a307bd2c8668d85df1a312c7e58f85e30bbe2c8258fcb1f0bc22cca6b1d1610a5135266a485e30bc2358a4d9c6110c2626ca8f2c01b05b546663d4825aa1f322d427a89ec87230e448cc48a786660d141a388a6986f15bc61b4ef5824e43e20d2c345238e3bd40d2419b83ee0d148e38ef50335478e1a28347113d37ce2fb8df2a3c3022404381f0864703dc19182d4a3bf0f7c1f284cd0761477604981f0a3b713347a84dd583f237528ecc4cd1ba13ede3088fb6a3af08f40078222900f043440351d581e2044a8e9c4c1227d3fc625f84ff1fe146c60fd91b0a3a305f40f142df8dd20b7a72bc4c31cad473e05d829ca39b0ae44f74feb9fd6188a885c4c12215472e0f984c1020e470a8b2c0390635316e8b2828304ea316a8b2cc5304f233aa631cc6316a90b8e08582c705c545863088e30a1fb43f48b24f4f9e9e45828e4c42107c937a61a28de8903f0b2440f51c783ee0d141ba51c5899a37ea89fc10703fa0d3428183750e021c1435e86c5227d470e092861322e144761a2833310fd395e08285011cad3c560ff911d1c5e3c528c8d191128542a61a290a89e2b130c78a46c78a061b1a8e0c3bb0959465e8cb882d097e258a8d1c1ff234546ee0fc91baa0cf07fc25f810b09fa419a72ace550a5146fe7178624a3770d4c8dd51bd87762daa89fd13f029546ee2809185a30a14a27dbcfb70c7e0d048dcc79b0ca146de158890ca15313fc0838e579c5a1d5c36190a903ae395a8dac013044546ce092861303f6442a8d8c4c1234546be1d28f9aa34704948d151ad8a0a256a8d5c88b069a25a28d4c4ff020e149c72a8148a34f0d4c44051a59816177c60450f983fa43e28d1c61322154686162893ea1f304141a2908687230e441c684a69f2b115422989489e2b0aac7ca8f1521f1459e8b387589caf12fc0ff81071cae38b28cfc6450306137a8cec10b0b0e13040a8519b821604343fe5199827212aa8cbc4c1097a20a28cac5f50c0d464e7a78966a3230ab448d518f831611ea8c6c18b038943460988e4302d603bc868518b818207c28c4c50b09d5428685087588dd70b2430982df0dd61e2c30f5187821a12528c2c7590eae1e343b486210cda19428c1c46509d94606047826ea2ff1ae47cc517d83fe04947f850a18c264282363c6510d8e067a8bdc34b06e945e624984651f3540d630990350a4923662ca88d8a2ef07fc81b866d1e9945d62878ea0a2e719b4326504da09a028a76dcedb0c4145c67f58620a2df04146ea516d8eb21cf424a4ff19cae149a46cc5c91c650aa646c82b5057e0aa448748d99fe20ae415188d8a2d704f417d46cf844e1b3a6eac3531ba93c4e7898654a2d304ac24f4e418a023b5c1a98e40a2cb459443a5167824a1af43c6814f048e43e271fce3f0a55459615a888a8d771aec35f87690f26458e327866d0c41458615a8904a2bf0a8c44d4eb583e63ad28aec2bd0562245a8adcdbd02cd456627e8528a2af0ae4426515583ca13a28a9c6b9029d45462638f52a29f049417550ed89d613940c78e129d073a0c3844e799cf242f2798c61109413b6e3b4878a855707fc7d184c31db50a9e67f90ff21da250214fcf31053e0aac4a082a7123145361a788b0965b2cac2ef8b2c8daf1b5c0a7514b8c96342a8a4c345220d42b62a290aca28f06540c6847aa28b053c36b8620a28704f417c51418cfe181206acd8901a9059e2b88166a22b445436e4f6183ee0d341ba4f31853e0aac46941d182fa3cc47b041cf820a051a0d1c1a3039e06920a8c6250f261afc0a6c15103a2053289fc1d7033d37562808ed71baa069287ec2c3057a21aa87ad0f721fa234c1548918a1bf0adc87a90de852f391c6ed8296a27b159c7ff513b8546268a5c1c5df17053ffe5c382851a2133fe15e8ffe99fb343467f85df19f944e689c8aff04862b0a89cc247048230ba89bc2a31349367e0448d9ea25342c41ab831aa1ef0af489442b7857a43da152c2551b590a7e14f82bb054a0adc46c48dd909e12fc4f842a1832a0cba14fc29f11c60a8446e423980b208e2888c0b7222100762b7907f003a162a89ac4d109a60c4a899c9d708a227ba159c203056544c60ff912f8c2640da896cc15050a2d1a895c1ed053944a615182b511b9449e1518838a24727a427b89f69aa7) (ReplayFast.packedGroup 6 0x66c7ee45f7a0ae000a2b2c5670005102622688bb249222ec3ca84090bee000c33881db03aa147428c844d0aca3cd41f98ec90cb2111c54988bd0c02284c0f481ef1fc21a14315816f13be2a1c42d456591761024001844d0aca15842ad83e507e63b24223842901723da245dc409000611343148f3510c71964302485994b6135a3cad0b9081322ec30c85f7000619d428d81d503be147428c844d081228241d292491e4e12bc4318621228a29c43ca80d10c021c1c1bc867f13cd102645d851d0d0e146c42c8a0b0d1627744e48003141a15842ad8408941b19f445d86190bee180400149c98cea07542ee85e114d922ee45d851b0a3a14645048683141922ee42c80030a3614642268a190c52492242cc44d098e49222fbc003089a17dc2fa8ddd1e561a0c33e868b10b212bc52d86750a36075428e8a0f13ba283445d901e90b33cac345867d0d0e1a0c6ee80030bee19c428d81d50a3a11347eb8a0f13ba216492b84ef208e22ee28d851d06620d3419b88bb1aee272242cc51d0a36282c50689dd141e19d442c8a850af6187c3ca87070e7d2a16260867503aa2a1431085e320113f5e00185f5089a296a795cddd000617d428d851d0a3211345048a5b874a296a6eec0030bea11341f98a929b4b3b3c1bb4a93888613b42234a5b94b61122547c3f314430e94221440988122a3a0cdc5f51b0905960ed8165033603345104a91832a0caa546c35314cd2a1e1a68a669503132c6ee4a718aca156c1ed83df095e133402e914510c529b61bc90070c3d299e2818f2b1d2528161d284a6871f0e3c2b08a04831f063c00f45c787f2142c2e3842494c30fcc22344ed83da11042764a3b898228ea52dc1ef0959295e0ca84ec94a3132c5004a3b8cea07540ef8fea944700e40544a058b5e153a39acda308dd001601580050e3a0e52398ca2b143e0f0c51944098bc6295a1f5c4c7218d001628f851b00090236046801e873f147c28d85a707d5000e932800314ce0e7c20487310d22000c533846f077229b2237c51f0a3a3f5a204c00314ce28141cfc3d11521000e0018a51073e123c543439f94c2000c528802d073e37841ca8a930aaa2a441ec8257144639740668a3a873f147c28e85190e161c34348873308ae1cd454883c107b20e7a002c08107d9000e0028a930006299c2109263147500160018a6708de2a440028a710a3e146c28e85a707d61c7c6d183d1081111be0018a67000a29c42378731140b147c28c84570e6b178c52c446f8a3e146c38a83eb07da169c0408a93084228ea002c00314ce101c002438b81e2007a002c005151a000c533803f0716147c28e85190e6a0fec1fc83f3140a27ec09c8a5b150e11fc540846f186b0e2c1cb8c3494b72a4c0018a670a3e147428c83cd152217741e783b508ae288c5368731142f1a447e24a059526000c533803f089a285c1e68a910bba134c50b84af01fe19d428f81d503be1a1c42a868322e2281250bd257218e14dc8ea91548e6b2a340018a67007e113439a8a17150e495c86391d508fe2a0250bc0051526000c53383cd1522177439a851b0a3a131c3438a0a8e6b00145498a8d0006299c28f851b0a3a14642268a0913fa0fdc39a83cd152217742f58a168e6b00fc543847f150203c42a68e1888130edc1cfca2314da013e024839e800b000c2048a668007147c28d851d0a3200f49318a3b24ce2a442aa9261144629642f184570e621ccc34887150e6a1c341ca8003000a36941f68a6d14e20e34027808d003e03c40778a8114b617cc23652679cfa49969308a22a4c7033c52c526181a229620bfc69b010609940bf868ea4bf169c1f8525d823a39f42af8edf04ae05c292dc4cf095512862968efb09414966280834d1d5d3a0e1028e8284e709cc22346d983f6019c36c5257841e14da7fecd7304791c8e3918ffca4ab095c08e52538c5e37b2928c201248906860fa835501420682927c5670c11193631e84f70c99493627e863f1e92149235cc107096a052c35c849e8bcb174c22985e49d1b0804746524b860e3aa2924c3a51bba07bc2244e8d9d1a036a923c2c506f14916308900a9e63049c25d8f30a487402485d5241874a3e1291fc455247b48ec3ac875b0f1a1dfc30e86730bcd48ee10184550a5935f62558391014a35f291cccd119aa122c65452379bf207126acc4851ab1061e088810f1c8a07c40c38eca809b007c722804d053948d647282c5120948ce098816a9fc715847f185cea4630ae44b352298a26082c914522f92860af44fa5227a44e3342916c513041648ae269922988c214da910d22119a9445e2488c9e8a8f14fc2a385ce8f4b114c3d251159946330c2448bcc83a307d41aa80a103a141161a390450e7d414e6ba8c8c8f0b1e141b94fb583f2414a7aec4ff09e222b275cc5571eb90bce07982f28f4f13c43d345d78bae3ae211cc5770471360e09b8fb48e5f147c39748c39186360a36ec6dd222a445a913cca9091e2f4a912c3a51ea5488e714848f09023012844d0890e15087e2b1821ea4432f4c2488ca89ce339c42f2521f896a23c290ecf9b09ad486e56b8c85048a306a7f8c1f9020e3fc290cc78506ed485e241848d1aad2c9e2428b269a0733cc2448d02a4272afc58c8489164d48162c392049adb2b8c6668245184905ce6c381729ab734ec6b284811ab5)) (q (ReplayFast.packedGroup 6 0x42f2775c10b1dd54a1e30b9286a52710640e152918b3e096a947c4f522914a3601386a2a517119c944c49f03ae39b27dbc51d1f6d491e0fe9246a50f119c8b451f1a14e47c2887c1ff221d216e101885a8e130d1c3844e35840638d2942c1811cd947be8f78756a5070b043c7438b8ba60e2a940c207038607ac0b74d7d861e35f268bcd1f0902345a93fc1f702fa067a93ec63d0ca149ee50b870a8d471a8c03452018ae24802606cc0d09123552911c4af244549e610184551ce1194e2778652a37313ec8dc527382f649ca938c2ff24e20c841c052778a2a10b293ac3571aed427e0fd8067213d1ade05984530ba60b0c2c386b6a4e718fc1a09268a4e30bfc721526f88c210a27d9c5bd1f6549b62c386d88a8b174c76340158a8a00541114ba997522cc40658cd4a4d71a3c3508068a4d30434363526783d6079c0e35265817e112a931cfcf039546e631e8e770e9646e2785c3071e1549861038f8ca31b081c8c65235a1820712918c50524ad48be49882df124948660fc84f51c7d351660184891a89464e26181251f31462e8f0918a9caf0d4c72b517f897e45fa52dc56114b53d3e7a79192a40b0afc4fb51dd857e27ba8e8c54f0b620a6a8bfc4fd1e2545c6085810d1011252e4a58960a2ab23ac22888fea2a704140a65145803604622ffc5f508f517f62fe85ff0a9d448622a8e36a18f44844155009a46a0b0c15f89f4a00f48bc16292309fd734845fa848f1a2d35d61a989c2964335d45904fe1897a12c447a46ef8dde2e9a7eec32b04d53f5e1528bea84c709e414685a9217e002c1314f8984aa3eea7a5cee30c6d3afe2d88ebe9e5707bc14e438d805a0e5209bc38d075204dc7954c4b8aaa312a795c4a908e6153a78bc02b1df315542b790309dc317d41c741998502066275fd07d04da023c14e485588a22152744c4bb024e454c7984e6f896e049c8bf8f309c9f04cc26784a89c0716c48584797840614b213dc33116aa1e5c13d4ddd9e2e435a6e2ccdb16ee09fc6284d9d9622032c64b4d99841a48ca37bc33d05923d6437b8f3a88d701241c486910d1e11ac7e24d7d89aa159221cc0b303ee0da428f924720a21c148e884389abf12cc31144398e061dfc382872d0d6a0b1410085e50ba602cc2a9843901b2169c050809b0b86366492f4d5d89fe1e3a681c3091f512a4e1a98654951b15042a58608950f19f43024a8585860b144734a719aba177c6af48a1914e47f44504a5b8bea1822333c667249d10ae382872d08a6174c0598ebf0166114c38287030d6a1dfc06c85e5013216d42154a4389fa378a1c5c2c508a648620e9c13d1b2e0bec116831881bb00c41c540d781ae074c06e4a3d86da0494364473b8a52125c39d87568f4b02cc3d24a3b8a563be42704a19869e3a22509c5471c05283e29f85490c1128361a88d9c85bf0cf416f4a0b811e47724e4c2bf1b8522f615885d5117748ec22a8e6e90b748ec22a8ee08ff3340c5f5479581f63e6a3a6c1fd24891d0e2ab85551ad11bbe2408ba48c0f144c86346019dde070a2e3c4d30acb01dc0b84507858248120ccc0290332028a204c7010f1a42ea175c55f1dbd0b7e164863f05be1bbc37a82ea87db14040fc8f4a82cb48ec6e2924680f713dc3c040358e9a1d0a001c0350cfa000c34186048077141c27440358812000c28f851d0a3227ec01d803500f60f040b28853026612a428e85190a3e10244fd80030aca00d41d4807b076e1fe428d89fd089a17d42a783ed0b8e18021f6c0030c4e01ea0b2c51f0a321e5203dc51d0a32147c20489fb00f6132c01d88b7000619c40ed81d502ca17d433c8dfb14062a3442941658a3e1464204807b007622dc33881db03aa059442983ed0cf2280a1f6ca6706aa25220b2c51f0a32102428e89fb00f6132c28d89fd007611346fd847102ca063c1f2803f0235063e018811a82cb01ec01a81650772146428f84090a3a27ec01a83a90aca1fe42a7851b13fa000c22685c70c11059628e85190a3e10244fd8133099600ec45b816d02e20834086816513a901ee28e85190a3e10244fd803b116e1594001867503aa077c500818f03d6181c2fa84a9099a01ec429418f8a3e1464204851b13fa000c0c784e90327142c302418f8a3e146420485650a3627f43fc851d13f600d41d480030bea153c7c480030aca17d430085190a3e102428d850b13f902360c9818e805f00bc04640358a32102428f803b116e14744fd80030cea07540ef80350bea476c253885309960fb201ac5190812147c01d85650a3a27ec001844d1176216c7a8851f0a3222dc33a81d503be214c01a83ed940201ee08384c122e100d628c851f0a3a27ec42988b70a3627f42558137020e393c5208a3d0c5e0f8c526803508de0e4438c807b07f61c841f68a4290b7147428c851f10b627ea45dc5190812147c2b2851d13f6000c42d85190812147c28e89fb23b6102401d844d07b6000c28f851910a61e562bd88b7020e28ec3138a008077102428f851b0a3227f4286803a8bef04cc0cdc20702d900ee00184090a3e146c28c89fd0a3a27ec2b285f7089a1fe401d819b1f16153c1cc83a911760e446be83fb0f2a10aa45dc19b10b7132c303403b9f16066c205803b014a45d409c8601099630d22fbc5f70006102428f851b0a3227f42b2844d085e066c32b86088f2b) (ReplayFast.packedGroup 6 0x157c12b859d0b264bec27a829d053207b46298edf1f0616c49868ebf0a9e0cac32b85f90ff12aa6587827915a52a6662f82791a290d565bc835500660954111856318a63da446c8cfe86ab08fc1aa930506aa2de427a8a991f062de42318aa9158b2d3456290e7152d2b165878285153d2a667c183550bd62de427a828b15522b1227ac0391b510d567c185631f9e40fc111801109ea0a9c7bd846306a92a5e5c78dc117110a0613a828116922d7454c8dc116b50d5615385d916f2172c1aa9111158a0a3498344f585163f3c7c18b79152e2b1420b84610806118c5bc829d03da13ac15c82bd116227bc4f480a109ea2e32562cac519d62a8a5a7d30f17152a8e5868b0525fe2c1a54bc563044600847e78f8316f20a045548463152e2a8c0688b9f1b822e5254bcb4f01a22a5a554c2b922992a8e5548aa1154615bc8714aab85060a045558bab16a237045cb4c17982e09e46184b4d969a0a146185307977a318462f93018ade4c02044c089015133ae9878ceaa223305c13b8b4c9ed344447b4515795a609dc54f50e38bc640c25bccb7918c7093408e4b7996f2438c8ab930718c6086c10e8011007a150413892e311b20ada987c0cf01962c1a984c1ed03d240fc0e142a98d120aa2871cb7922ae4c2434490e321f94c362b19072a1c73a8c871530b8a7e08ea871c34f21c60872984cb79056e38cc983cea316f3455c1248b7918a5439e14290e6a5f335f426a8f4a96fb135431b4b7996fa092c124915716f133ae0688b8a96fb33ac125824922ae118c5be4ceb849609248ab8ceb16f32de40658aee99d709248ab8ceaa29b0af48a64ceb85022d5c2d892f9170d0d5615c82a313020d544484b7d850238045be4c5399d60a0c1408b8496af314c13a828116ad455e8ab8df0a60b38cc15351579f9e092482b8ced20ae0a0c68842bba60a0aec8ab5305857a2132675cb79050a33aa629cb7904ee314a7edc2491be1059e0b38fdb0da9013600c804ca60707b40f481c680ab022c02a8f28a60300b481852f98ac2195c2e74dc1857a4be202ac08b0f5a06c402a8dc0a5ff178c62552fd9b0e498297dc2a90b3a0a9a818c55520614be6123855525f143ae2aa90eaa5f30a8c00e52f78cf6181297aceef03e1192e077801e893b192c64b449b8eb21d543a2874b0936127433681d709bd3bee2588de71df64842979c08d09d13fe62d38ff8a5e3006c7a14ebb83d23aea977c13103e1436686c8328a14f429c88f50a9897e42a2976c3211ad54bae20883e2a5d3433c0d381f0980b303c602848517f54b9e05f9038a5cb161c31243ed8c7e0d041f641cf83ee073a971c20903120d5c0e152e1861e05c290fc84b0962211a409c813097e487a409c8110962204a96fc45511d148660be9218a5bb150c2d052dba1164b662a08dee9187006446152d79056354c49352d585b24b4e0098b58a5a3167c08e52cf82163fda79bc00f1e6d3f867f08900a59b46d416c41758abe09340ba45738ae60ec2965c54104454b26022926aa58f150c11152c5840a12dc308901c92bf13f4278895ea58707fc90652c1897a38b295fc5030ca14a2e3d186fb0f421d1494551698c2e45a295ec5c50b92153a95dc4bd097e20ea95cd2b9097a12fc40b52b99026130448052b7898212fc50052b5836e0c6a959c0cd02991ab6381877f0baa115492c8f5f0d5a179a7b6c0a11ed94ac63558fcc9f8f1db47b382e91f8d4abe22a920c9ec705f47b152ada2d60c4a955c20301b11ab62dd85bd0562175410180b10a320dbc38286fd0eba1ad4370923b0a56036c06c8de505221924011824500fe15bc3b2861b0d594aa625d8f969f8f16347e380689b7b04940938dbc83431b0c0d04ecf9b0e05b25cdc5590b9d165e02b8b9a8b23165c2c8854e83a313ec0e8464f8c9e3b3c1b945b39dde071204ac0950b6609ba953c2071c3a070a924c0bd003d3fce0ee814e9c7b080c903477988aa080c71e43a19fe60e8239bc7370ef1480631e84f30eca1d542944e79821612d40938e7906ed36f66de9200a02700948094035806a4a1a8e8c3510ca1407680e8738802b00548e845fd802a17f27a1c0151e85037600a80dc805f0054017408d802a0232300c0150c01013600a804c9ddf00547774187802a061a0b9c01502e50c7e00a831e9d9700547654dc1802a370209ac0150269361e00a8d868273005409c401f802a007a2a7c0150a9d48ae107922a88bb11749245101897e440289dc2bd22754a6e27e8650a35312fc8d44fb3869a4a6a19fc33f1f6549c6106927082cb08140b252a5899649226ccc2ff1b3129160018a4494c7000c5314a79800629e253bc00314ed28be0018a2e94f7000c53d4a6f800629ba539c00314e529f60018a7c94d3000c5344a75800629d2722c0151c8938fe0fc8e3e81ab080c06a51a983e646a2749c1f31d2506960fe81a4a2df07cc8b751fd866647f26f4c1f71bd10a5e78e829680f305a403c4f6389f63d8a7b5cf6b0a554a8e2c385e6a4b704cc92d52a1897a456294fc5011d090e2e100838a866f0cdc1b94035806a1e0294ec10500ce053294dc4fb24f94a662de864ea52f07fc25f852ca4470b042c39222a52b0afc7465185898646126e3c1f91b8d488e102844f1c53174c73f45bf8a7216fa606ce292446303285ec48b08fe34ba787c1fd1e1e)))) (q (q (ReplayFast.packedGroup 6 0x48d490990911771180e07e868101fa38cc07e801d06c20c843018fcf08c618147008d008c0709245c4831283a713c427e89ec81fb180c07e81d315a21a1433f862b89ea14ce3028ffe89eb415c13ccc5d04f234420e9c0fd0a6613d430181d3053618ac54a8ebb17160aea54acf83003a00f477181bf1c8a03c45ae8d7b16ad18ae05b81e9003a00e482b8def037642b415d810b1a2209e45dd453384960a6227ac0fd0c0614cc568801d053607b405b8a230cfe0d9419784f51d7600f484c44f59bfe13d2299c0fd0c0600741af81d31e4a0a6c0f680b7065e288c7ff85119bee4b520e9cad101fb007407e81d306ae1444019824b0c55144607e81d30d0a00741ab867f0a662aa430185111ffd14ce2b3900520f2088a288c0fd003a074c1ab8aa91f061a1433f8603049218ac0088271200a0a162998a95050a14446b44a9597322eb46e08aac83a703f40e986852281074e8b281d30c063ffa27ac4f516a50c9633f836483a703f41248309054a180c192828522ca3e0c08b84f51672074c55e8dc117f114466228d3b1b822cda192c60301fa0a941248309022e45947c184f5152a2ce20e9cb45050a304207ec603003a3e0c07e81d306b63824554927683a70c940e9801d06c2482c134801d064a03f40e98603045e0a545518ecb24c200e48628d7d1bda3ffa192c1d301fa180c124830f15a648b434642b980660ae207ec60303a603f400e916506ce196c7ff42b9a27a088a07ec01d06be0c948b283671f060a941248303061e3cfc803829d03d207bc07e803d02da0ae4288850b1556418c214844d162d0ae625790071e7e0074198842d0cfa418c555842f09d211342328edd099a0ae207ec249053a07bc0f4801d054a0d7c192832122ca0d9c7c182231e86159c07e816d01e2356c14286ef8dde2e6207ec30f053a07bc8038f3f003a0cc4257816301fa11945bc90630a1611c433e842f1556113476e82b99f422c7a0e9cf830c0600740e982b906b638245a08def24ed2d0600e835b1c121504858927695a700741ad8e091f0618ac01c92768c57088c2a092f104e10ae67c18603003a0d8419082b915a600f4019803904b62e24189862b17012a5654a8b411b822d125c0cb9f05752b4e15c801d06c20c8456981d30c06088c2b38b811ffe088c2b38f83003a070484b8b3396662faa5c0c29d03de2e0415282231e86159c79f82bb1f062e345cb8b9f82162ce455f8bfb1b82304a5cbc01d037e03c42168d8520c52e361118567057600740e090970d062aac08584fd181d0ae600e836103a60aec3018249045e0a5415c803d00722e2e0858b52857309a47c18223003e159c7ff801d1efe4ad47c887f883a700741af83670642074c01982b904b62e2433c831297133cac17d42b9803a0d9c112822d0571074e8b2801d06be0c8430182230ace074c12a8ffe96f7418c285842e83a7088c2b38b7b053a07bc29f801d06ce3e0c12d8b890cf20c4c0e98ddb07c12e2631a8b8185f60c4a5bdc60304923ffa554caa91bdd2ce659c8285176d2de600e866108591bce2448ba4857319e433e82b88da33e4470942b98576401c15c86f30da12d4e59e828517d114ce622828516a508460dc853304212d367c2906295a70ae45694ac5840e0712379cfa30de61afc5558ac523252cce685849119e5180e599801d1f9e197c3014ad184920a62301c01d0ac6088c0088ad10b9e0a642a590a50d0a180c5ad4ad1a61a0d6483e427796922d34568814504ee2a725aecb7b04ee31525adcb8704ee31725abcc5904ee2e025a8c48f091a34da5a6cc5704ee2dfa5a4cb3d04ee2eea599ceff1f9e007481f85631692096c116822300262ccc14d81ed03d22d340e286690b9e0d842a582d921b12d3632f836696672ccc00e4b498492007414c8b338cbe4c32046c08d09d52c7e15e89e0962f007419884af1dba1b447ae903495ab13043104ad3857a27da562caab01a20aaa555c2bd23992aa62a090b095470a5413492fc95333afc14c4a978b62153a3b8c4c123cd1b4615e89ac8bf319a41b34593864a024c83e44f5857a45c21aac24720610a0e04780c08503081c0e1427582ae057c0f8401d803a37ac6f8821d1b5a04742b1859281771b441c0401d86aa00745c880bb25f609d400e8b79152d02ee13a8355003a2de405d8c5284eb00746f78fcf0a8209d48458c5a84eb2de400e8def0abe154482b8fcf1f0608fc1458d11050633a46158ce70ade177c3b8401d86aa2de412b82551f0600742c985630446004405d8f7b050102ee984829c803b3e0c12a825706aa08fc5bc8def1f9e415c29f85510a8209d4858908b03120a2c79f829d03d202ec27a81c708320f7c1f283b1094617e45908bb91546007487945f9850631142fc8b33162e2c7c62545f98aa20af400e8d6889eb37bc01c82571f0609547e7827516f215048458f4306aa42c40778d7686ab2de41aa84f50abe095c1c081e503ce07a414e82f91bde088c008801316ae434c137832b0a960b6227ac35516f213d42fc8a9784b600cc111856318a517e67c18b7904aa164c2fc8281850244448ab8a9704ee31846e08c5e8bf319fc344930c8b272de45558ac489eb00e418d8f831f9e09d412a8c5a84eb2de413a8c1715522a646e08c6104f2349213ac275050630646338ad51b8231921aacb7906aa) (q (ReplayFast.packedGroup 6 0xa45e14bab847215dc14b4b9fa18e259a5cbc503230d2e36259925097170d4c95f4b8989ee4a2a356c2c50d592e060ff9100830f081c0c34b7983fa2d2235cc1f30d7121661a1911c85530aa442c4b5d803a43fa5adc01d21692d5e00e8db2851300741444b5588a63a0222ec4c708b909c619085430a8247941384b5380ea01bc00f443988a610e229dc35324d111ae29d846a82ff08540bf4b5183fa421a5a4c4b324891ae609386b8968b0cf49264205840a490a5a0c207246d0ae624582b8967334d45a88bfa8ff3121c3fc8d2e966f33a463a824715dd2c5e89c921a95a747f46ba4a238c22357a4ced1ef0a5525ce77f825a90b321648d3894492df46fc9604955a3e2258a47bc921029521661a38345111d1ea6416810711191d363a68963096625423a6c4bd09622552375c1ff1e2518ae6b88479054116b60fe8e788a9b13dc4ac432585b2436a167c4ff09fa21e20c8c9091032239c3a688f681d303a41674097812e3bbc0c883628637311c63e8c1b18f6021463c405780ae04cc1d842f58a7e3942042c5ad010a10cc7fd906c85e7240c7bb88e6856b2d8c643828718e909ee13d801d18922d52154c343069e0d4445a42a38aaa154c6534277803a3712135c01d188e321c13f8b62803b007418d402187a60f34213401d804239f401092550042007417a8276803b09ac01085590a9a0a9c13b867f0b9e152c342913b003a0c2410682a90af60cc4126903f206605ac70e8325025a0b64375832f05450aa68398ed106b20a9a13bc54d04d6008492a824d207e18ac2cf829925f644ec1548b4905e60ad413b83248c5709ac00e80210a9a156432f90728b8b16bc223456b83de07a475d83d902dd153601085338b3a047227ac59d1bb1024e049911284d7008408e80210b3e09aa17ac55f1cfa093476f82bd9d760a7215dcedf02e109ae0108257004239f4126826b0cfe13d4299427987a60f34214426b804239f42af8edf04f2093414e8ebb04d60aec5c580211cfa153215ac2a70b8a007213cc0211cfa09ac15386850042095c13582a704f219fc15a856b2276008400e855f049a3b7c7548e1d064a0bd41ab82bc85eb00842af801d04460d940088fff1be64014753427984d615ac89d82a7004200742af824d1dbe18ac33f8357056a09b415182df04f20c946f982f48c570bcc5a9456b8042095c2b545c58cfe0d5c15e82b48ad700842a6c24d09eb432c6f7431b823a008209bc54d026e360a15ccb51181d0aa67808020850b16646f7426b8b3a008211ac50123e500860108235055243d211ac56b1c6608d403a856b004233fc14282b9003a13d418d808b06ae09aa2b5ceff04690a161528235846a38cc75182350d1208d42e5801d06c200842b1822300223dec0078f83046a0a1412d846307be43642bb8d7925790a16124801d06c200842b1822300223dec81f8f831f9e08d42e284630d0e0f7c1f290d90d0242742b59033050a153c1d484d68ad7073411a84630ad50fde1fb844686ff07fc8c242bd85be0a8e15e82a312e509b6135826d00224b2a192c2bd06fd09de87b82fd0d161a1400e867f06ae158c81f930d0b9e088c6cc854b00260c9416d82771b2e135a15ac2bd226d08d615a867f046915a6969905e864b0af489342f3857a449c082915e846b0ad434582b50d0a08d2168c2d1249d08d601082f3064a0ad487b82fd046a14ca192c2b5004243dc17e82350ac64c342e78685200a2d6a179c2b505e61a1411a83250a650dfe151896e864b0ad41be801c85e7008487b82b50a8e0bcc185899c85e7096c2b191d6846b008415a862b003a43dc01c8d9f05fa096c11982f30412029409a918b08b20ad4315802121ee0bf400e82f306ae1a140dd85690412096c11982350072029409a87a91ad6367c8c58d990d1621641f242f3856a18ac00e802121ee00e46cf82fd04b60c6c511832506fe4784179832e8c5715a415a867f056a1a1400e8021056a43dc3158461133b0af4010913b003a0cc4151899d0b262692315c3df1fb20df412d45c98036030215bce391fc10ad60108cfe846f43b423a4021856a19fc15a868500420ad411b801d06fa18aa010c0211d450ad60108b370b920ada142c36105a24362026c017009908de0108dad1672007415a820d050a49c46cc8131046e061c192428580422b4c58b8deb04360874007853f0ace08ec1424ad1899a17da15acb390d122ce458b8ad3004200745a082b521fa2b44870821d020a159c8964b4186ae086c10e801120c92ce60108b3715a60ade15b85ea966f008486f4b1f84360874007930a962f00846f84ad395a600842e6821c95a74c3434485c895a30af440a45c98042437c2e4821c957b03448c94aada2ce371a15bc463056d03f60e684a6804303f434480fd1c6603f4010801d0b960d823fcc491180914460f481ed20b1008607e8e3300420a64116829b03da40fc124832f039a14447c187f8809b003c0264021804203f401988d904452aae2a582709547080c7894a95a43e12fc25a89de8c0707fc8bf402181fa1a2407e867b0041164e1018e3d0cda40da118c4f713cd008607e8e33003a03f434086030ac640fc2c98f8306ce3f3c1118207001e004c01081c5082e10346e482308ad7484c06880cb174508c600e8367040e1814145813f047e477c2a4856b0462) (ReplayFast.packedGroup 6 0xe9c7ff4ce19f620e024a5cf9512952cc600e891d056225a245cc8b908aa3b921a7c29d153207b4195429786a60d3c46b40219d4600843458f83004219f481f829685b316bc7ab42978042131c16c913517722cc42a3846105523bfc12b930d07be0a5c1538c969663082c2898f9124ce071c053818503123bbc16d823305f50b6633e903f261a33845988f2505b133867e78f90804340fc0104c1792d624ac6a9896493870d0c19c83511385303e2d78b9a80433e0c607867f0041228e1d283de8043228c010844d0ac637bc81e4021981e00845dc88a305fa42b41ea841b0396488400e8249261a0a6467089c709fe140c4b249c7803a21ec158888a9147135c60780210cba0bf44518423082e2ee48568eff04ae0f7c1d28a07216a3a9409d48a38846105c2068515038608249718bb91d2a37cc4518a07143642d44a58c1705be271c49850b5803a0d4464b50ad9146158c9664021981e42b433f838103ca079c0f48bb90a8e158c1118def1dfe4c3400a85cf001e004c19685af05b600848cc50ad89ae105c2068c0f095e158c11180130cfe32241c08b911772145c986801d03d240ec74a82db114633b45038a1b027646ec19d4c0fa15a12bc7e78bf58396488400e9079021a303c5fa84ff213942b632e868c85b3158c111801317724c3416c509da13a0d3c1a2893ea13b22241a188ae954f03440678aa6a12303ac2564d7b9af633ca843cb6315ae033463e507d868e33b283cc88111120594445506d904247c4414505985320a9a42cd1a112c10b6618982d919da0ca442c9058a0cb0c0c919450f8a1e11ea81ac22d22852cc681a8c8888970ef42254b27964e2cc2831c03d219d41664338beaa06b4b3c5f540f381e60b52632cc6511ea12d440b4c65896631923c2c66f0f090ebe16283aea06709145d750279b9208e42215023950a4814483500b95ca03345b850058026408c2a490269fff285422443f7803e28541fb4fe180ee3a2a7e6c37d0d1907260e481ca9d4b0d4c54fca9f1d493e8e02980c0973312046644a1d862628747ae4b199632032c5cc46b780ce1ada738c66f1ce1271e22a8451138d39be0338e6e99c318145d448a399c2347219dc8a3067647da566c243048e2b325cec1f90a592ae655c8bcc96bf2424480850110ed2d0e65c8b9d01962c722e4cb5f219e172408d4ab99572032c5a146f3a426032c3794f918a26072a622cc4507bd3dfe88a8487222d072608c80ed03913db626583189ed3128c72348db906e019c46d4ce199c20b746014f5da55a135a7aacf6700463cae87d8fcc838707b40f481c29e5311fc64f4ad39a6e046409a80ef05f5229e1cd90b2914322844538ad29e1b114c4ea486590ca214a50ac0b9249126d602884489367184c8054579936626d430b8a14875b0eb42bc4d5982aa07c26abc1b5035607c269bc011228934d67768f5499d7114c4ed4bf99ab234e24e6c9cd1a6d2c9e5938b18939b42f45fc8d34866733ac1a38333139934de6b08d370902355a6e5c5871b9508c611889f29183080c76a48a391820cf44514ee59172114c45b4ed19d96385a6d0cda10b813afe6c38e168d47009c02386a28de72d1c3798b9890e7140c4394e5d88c639746e04ea984063db272ecea90a66096c72e4ea988c614cc2f54ea7810e09d2621cf8b2186153a5a7cc430c39023e2cb81f1011e007a54fcb4f019e034454f4ea596ca32340668ad89d03004c8814d87814e02946c34e7982ae39ae8f08f289b2b36545bf4e5591c20d1c48148e791ce43c44654e51a526071a722d14b1a2138e68f785289bff23448f888ca82772224228888280b704ec02d40bd974e032c597405b817a016a6d0cda10729239e1a8834311cd37de77281ca8b7f0e542df903098b71e2430e4335866a316a6f9c0f305b10ad600e82b49ad304746b48deb1bb711841f24173841a05ca6b7cf29003635ba6ebc1e91cd5015e02b83dc9ad335a487081709b8b112405e8ea49b8338049018c7c8e231c4436a4db3803a329c645828716cd36162b38dd69b07019c0fd86b683a316f40e84d7783fa0de26b4cd691b06465c6bb4d839e0a35e600e8c889aef342410e4d7588b24a926b4cf05023a18da6afc01d068638826adcb6b0c16129a699c35116b619bc94c4d2f8baa3b1a62dcc5b13820d044fc4d15a41a24ea15cc2b916712ee62a58bb899ff27dc27989e899d726f419e89f2844f26b4471822712f9333e8fc8e8c940f281c22a84531405319e63384b3096a213a633c9e30982211a632c4c11021318625f8844806b26ac4f389df006a26f262fc4cb09551516227854498bb17542e9889298b70cd44594b7b96f610a2622cdc91c8d06e60dc81af03e130166028c8490ab115442a41ad836e06b40f84c3d996e31146664a1d8f2a135a503ca1d08a2281a602c5dd190d1fe661e87f918092a1e3418a8698b3177c6994bc9818a046207bcbc3090a2f22079c0f701e607c2546c5611519315e2478481179131563028cd098a71c4c75c4c1198223c32624c4771c49311e2718476975b2eb4016802b167531162ee8cce829b05340ff8e54951b2a342e74c31990e31f42ee8c84985720ac25a8952983332441438b6e982f11544924c118a924b725fcc4851aa92ee62a185ce871f0e3c21348b99172114445f4bb7a2aa114c96f4bad96ce))) (q (q (ReplayFast.packedGroup 6 0x22042b9888902760aa4884413b8ae6222425f813b0cf641e209dc689139221ac09d8573111212fc32381ff111648ec3aa875b0dc21acc3bf8d7510fa3ccc43d89c7154a17547af8753117a37942a98f670b523f443694d758ae6222425f923b0eb21af46b1c12517012a9643d89c71c1927264e4813b8ae602e605c813a9393019c2b98889097e3baa43fc2c106f11b6634588808d9f36b457146239b5a35a22b9c573110a1a2c44086230d0e113c5bc45738ae6188e341888c8ae715cc2c7c687111515ce2c7887d0c2615cc34588811aee1c043c68ad48b1f15cc34588811aee1c1439684c722a248941cd90b3110515ce343868b089f222c16288808813113c73d8f9c855b161c31140b991120ab405c43dd88ce126a169cf571ad10ab61f9888708aa222c340867b111a223c344863d055238f205cc889089a111c22180b908aa222c1d282ad110a0e641da83b9015212c455242ad911204ec15687fd05a6135444684cd110a184444482030cf640dc44742d38406113420485730af6166c44683dd078a433422183e707e60fd416988868ae70f941ed8077074a21ac5558885040612dc29487610e0e2724344888085a7080c2bd859b0b1e1654446854f07ba01cc1e28fff072211249738885230212dc169852910fe3ab43aa43dd87ba0e9444284b71ac510262268572855b04ec444844d055a15cc36742ad895e04ec444844d055a0e942048884855b1a24440867b08864b9c1f9887b1f3e0ab41548e2088131a24440888904060e6c340888d08123a240688dc28d9f080c367859d07ca1a241ed805d11020e9444284b9024e3b0473146cf90d61b644428d7524820e94912888d10f60f6c43e84c30af61b3a36cc86b1cde0f6c2bd859b0db22232737c86b073639bc555c681111915ce2778f3509e2221a16bc30905fa1ff46a9887c85ab15cc1f2401b85aa0b5c00d8aaa84cb16a41324ead8e963ab27ecc24f1b592cb65968ae2986f46fc8ac40f59c26385407a816e80ab0a5402a49b59f060ca22b8c515039508f67ec89b504790dee2b88c371a7d08461bd8210a15b470426b50538a2a19aa09ac1350625412e33c919692ab25544a15033a356250268dcd1b09ad129625286d0893b127466d45718ada15c461f4fb1804600a45584f818aa63362608c62d182135660d48d5884e707b41394b219642414a7bdcbcf20662ac2791c08124bd30ee5da8c3b091230ca786d1b912b53bbe3328fe28f2b1e546cb4d3b85d63aea62ccc5909fe13f44474d3985aa0b5c00992c69a6316f44f74cb780b2007a62cc9650a062222624d2331c3a3ff25fac4ff1c7d2e8e7918d708e871d0c69c85531a752e6e62c8d308b3307ec2cc45cd91ae14044684297852e21aa2e5c24519b116661008203109508d611a90f88a2332745d18cb681fb3d4c07e43b1803a4642194cea304aa008601085cb1d46167c31a83e48043008419482f18cae3f8a010cea30b963bbc010867d00420ca42e58ea3098e134c05e868b06ce0d840c4820b0a26151c89a82f10b322e6c83985af065e3ec423c87f885e30d841b3818907be165c1d88f810b9a3dec86c82f10a223e322e6c22d1e7d00862e58ea31dde008432f8f0c869f40fc7124021a09612bc1948ea3004213340b18f0d06520d3c2e68def04462fd4009850b18910d3e1948ea30cba0d3a825c67f1e1b0ca434683291d460c247e680bc8b97172c32b85cb0cf23c32796d03f24413c3681f8329082e3a8c78683091e5a3aac910904b054d3cb62e58329082e3c347518309099a058c1a7841724410d3e15387f908f2092432f834e9e1b172c75183290cbe008240fc81f1039236600e8f2d12cd172e1948bb9202a105c2e583291d460924986903f0de70a6415392208bf748bc4b145cb9d460c24194830b06fa02f22a4d13308aa3c32194c6810b961814751859d08c60f7c1f288d91bde40fc194854909461bca2a4d03f08f21bca194cea30b3a118c1ef83e5214a2364111800f0d0e004c0088def207e172c2fd86890a923cfc7bd86f321b60ca423b8ec911422a7a2a4c3e509ae477c2a48e130de71bcc71245fb8752128c2fd92bca0eb3be465d503d890a3322805d22d06cd3ec684b906b084d21e614b835110f1308e1228c229a530e0c1c28d289f2308044014ba3891e2f1a4fdc5190a3a147c4fd4873874a0ada167c2cf10e6240a5a1c06d1d9d2c8e5918ba3019632fa553cb43154e402a70fc1191f7e42426b3c59f1c3d0a0e14a82828ae715cc1ee4bf997f2359a7abc59f0c6d3aa600e8ea884c7090c13142b9895e0ae2670c47919c1270e4e1892c812f005c04b41378a8604da792c51b24010e861c283a09d4b00dc97446d789761b5a327c3470c9d25be25e896e99c303e41974355804e0d5205ecea31f06008667080211d4a1a2c91c801d232e3c9412a8fcf01793c962b1867f07023c945dc85cf03ca16bc275847513993c962b1867f07022ee42e781e503ce16bc25484eb236a11ea772d07504b53a960108ce10ac63f3c76f82b916662fd42308eee87ef3efc4e643a7874e0fda60bcc17105d3386010840d082e10747778ee50cfe1a2c5c88ce11d493bbe12b825507c93b960108417083a103477f83e504ae0934644801d054e372414c8d01261a19f44a54ea59a0222e48f68a069be725141628968874f) (ReplayFast.packedGroup 6 0xd2a1d3c459074d21fe704809515222d320cec1d70eae1b0c0ce42918baa0a421c4cad718ee31e4642927b21ad04de2a5813682770e2409d486b8aae36ba27cc1fd10fd0b5e27c82d68e67167c399469389fa1a4a141c05105051dd61c38d28832331940c840978022025a2dfc5530b7d08c60e982308e670c3c97c44db8c7a13cc26d46d381320352349c1ff097e14a233bc36d0c2619da313ca0b04dd162618786368ac3383c8094551813a1a3a23ec2031d7a220222bcf3f0aee3e121fbc5610b9d0e7690b8d60804311f40108c1517a60fdc6098457073912b611f8dd8893b011c2ab90d7048a15bc385928d1bba363c0fd91c31ecd008622b8beb1fae00821a5c5dd086636c41a5877488af115c23ecfd7157d115e5e980cb168e034420a8c0287ef49545f5439d864e2fea1a5c56d1b461db4399839d0b1212dc22b41b180921a4c7e241a78c7a13cc7344113806e3a044e48112827304e4256413b842e3fba077c49d19a903062a48a070696252a02acd7b1a15014e02991651dbe150484580550376069c85880371e8603bc19540539ade06c40d38df1037604ec1fb80c10612014c0ab91e11da2010c01b8edf0a86223c13a8a150d1604fc3448ee31f9e06f43358551047e3e0c3138a071a02101427584cd08fa2c9c9468cf287ef09545c840c180a637c46b781bb02760fdc0d886850d1600dc69b8bc91fbe135c06083a51c3d0fde14c8249172104ee0298ee31ade06f46f88f83006e0fdc12481631f7e1b4c07787fd053204ec4358f5c8da7014c1fb816321190fde1fb80531ade06c40d38edf1be2432c6b986d31d4e3b2a369cee31f063f3c1758d6f037a06ec1fb86d30cd600dc7df87fd003a24b46738b2717f20c9c69346d383763bb21fbcfcf1be20bac02983d51ade09540dd81bd1dc617ac33586271912007467e896880a7014c76f8df107ee095468443f79ade02940d881a705d63e0c1fb8ecb0b2e0f821fbcd6f1dc606f41fb4053806e014c740811a80a7014c77181bd095e0fde7c1803707ed014e05281b1095e0bac6f88f831d96361c3698ea500a60f82660ccc11e52328264acc1d15b2011c64a4cdd8e161c4c3868d8f0d523f1a660c48509163302647cc8f192212046454c9595b23254645855725190d560de866a864f009c1aa41e583ca0c9a569c31306320924569495f89d63862321c4210651189e7228cec8a9b257c2a68964859b190c1668f1e83cb07940f6818920c516ce01e90610ace3b9c84c86271ee506e62428c7e81fb03f423c4159840e01cc0368159037216ca5e6cbcd0922123c6654bcd9796122c5e64c739afa3c12317cd7d09aa18bc66e86368c5f13546be8c730c5e33767dd817098e735f46f584d519ba31cc2fb819b040e361c862850d242a303266ec0731afa377a639c4d51d5615ac03989c6864b135492e83248c4f189c192c4d518e60c9431b907102e10c9615284d518e6066c0968eab061a0c3c1038f0b03122c7c10e8df10a860a041ad8325053a3c0a639cc73061e4382639c4d524ba3d2a5eac1891a6a0c9a5a4d2b710a52cd62d48db720052bb61b68369123d2b3609381f309f20b5c0838e8e955716746f583291cfa35a2552c53916ad27260af8e78911f043c74046db99ba3e0c19489c919ca223c7788ce3054a2bb401386da911f223c92a8ce2911f223c4e4cf8319bd271e12b8dde911f33941528aed17aa009436dc35518e51abe2ab8da086ab177c2a9801d06aa14e46d040a380fe1b6c35787772052028c1a09010911b007486a488b959a2cd2444c67f0cf6437a443c03d1f7d22167438de48897112c2234883a23e130c8df48818b32036243ed0b101260712435c687054d1ff6654903d19a91d1e0408f1a8db318c47b946d380d63b2a2c7c5430a7e424a283c5dd1b41113e0e68d711ec90b5e0be8e7482771a0415340b98172222409d858e856718743c987470df64a2209dc0b911121b6416282b30bb202e444484610cfa04ec63e42b38bb202e4444868b1102113c10082b2827702e4444813b0ffa0b5c187830905520d9c30284611a390b5e445886b01722224341868b111a22042c3820120a2141c44184b308ba2212159c0b911121a0c446845311061a2c22e88811692221205cc521017204ec3fe82030a420acc25e84b1111a221492d813315020e6c44180b30cf2316486485d30d02222a159c2b31102080c16b888f0a5a1d84383870885670acc344888a85af0acc33d888a8567176429090790cfe0b5c44682030a5a1d8438385d9111e0acc43e870911021b4c799886b21fa21ee2c3923e8da7080c29682b30eb61acc3aa86e10bb221ec4e38aa50baa379405888bd0ea63d5406c42b385ae0acc4464573874a499216bc5d90a421a1483c413b8ae62224369888b08aa04ec16b8881058a31643c742d785ae1a1444642d78ae62224369888b08aa221c88f87610e0e491c44082d713923c5443e49c98ae6222444386d31116115488f87610e0e491c440875b0d661d5437084c303fe0ba4799887b138e2a942ea8de50ea602c445e80631ece3cac06c488790d61b4c4458573111204ec44781ff139243f422a80671556220c22c80bf088e29841f388871f3e18f451d81d90ef12aae2b98889097e41da4e4c86b10f61b4c445813b111e15cc77488888da72aac34485730172)) (q (ReplayFast.packedGroup 6 0x2964248848f091229fc541847117f229ac1e98719151107560c98003149e1244545419f8a36146428f89fd0316000c1c98a5922ea14342738a5b0859064e00284590676067c0ef8675032603fc28f851914060ea427585190cea147c0ef867103b60754286853b116d0ea628c851f14b217d433881db03aa062c8a388b70ab6271219dca5903be064c00183930a16195c216419f8326077c27281df0326295c002850d098a077c28584ef0cea03fc027867103b6075428c833b033e1b143d186510142259219dc1df0a1a142c33a85190675077e28d85190cea147c1cf89fc832719d42378519073e147c28d89fd07f6147402783ab03263b2c45b80a11291064e28f839f0a3216cc002846f077614741d483bd032626c428d89fd07f203fc0018a5910a61c742fe8a030b22077c4ea830b0c16090447441df8ce2077c822834709162d422c8ca5d0916297a237c519073e147c0c989b10a3627f41fc83fb0a3a03fc001839314b211bc25385f51ea2214c38e8591072200c41f0471d8a32147c50081d5256e470a237c51f03aa146425784cd0996214c8e18a0083270e7c28e819308de3d4a0c9c0050a3a0e7c0c9916b0d8e03c428d85190a3e27f41fd803d196d1b1e8de8f9a8ceb1184002451d8a36147428c89fb07e628222d9c4010009156e1a086c688df19d428f81d503be146426584cd098e28048858852873f116400241938b662962002c00503262912002c00308de000c38e800514f6156c53c871914d229641cf8a73000617d41c984a31fce10a238cc04f000600ac53e455b94b20e7c53980030ab6123c53a862d0cb23f4a002ca59073e29cc2fa8003000a29e438c8fe90c5a1c762478a748e3311bc001400580060014237c49114ed00160018555009e10340028a6e873f122400141e18c523f8a001c46f08b21c740c9846f1f061c641cf8a3f000619d428f851b03aa078428c89fd0316143423181cb231a07144ff833110a608244ea82c506e61c1435a80db028a299480f8a508e3b1184237439f947e118428f851908b20e7a38cc46f08c211644fd47178e2e3f52262c51f0a32118422c88b688df3e0c531439f821a22da0c9cee314b1013e517804f1452104c51c83ff07660f245168a2b146e1c7c1cf404f8326013c38c8a2514b2122c2408a3514623ef428681168327013c0c9848b1469064e02781930e921c542378481146111be38c8a25145e29642fa9021145a0e7c20b8a388327296438c8a25027e013c28e8519098a120430c8a3103263ef2027ca330e3a28e42ab8a2f07a628dc0278a1f1b5a289c11f85df0e421c8c23747218e62013e5198a2f07a628dc86b870b0d22013c1dd8a2a8e3b1c6481f8a248e3328bc5de87350e3a28d45e08a2b0e3212445144719945e147c1e58a1f08260ffc8158a39145a1c64390839e97832ef41dd8a2e977b1c7451a848d14651c76517871d082228a238eca2f005a123c519871d0e6b0f4c51b471d945e155420b840114721c74516471f8e6a1c7a53ecde11b7211ba52cca7d0a3e146452c801d08c22ed622c89489767154c1208daa809f147c28e804e8e3b0e5438e839e96fb1c9c3a5843b0cde137a4ddc63f1375285e50b86a0968706241ab81c686230c440cd4017801e005c5a141538222054c445406b80e201ac44549c78782271c1ec8e5c967f15ec1204b2b803e11c49794b25868a0d0c05c4b17a32e476c3a64ae195c2008258ac1f501710e761ce802095c333542438cc89597045c0004aa389fa2a8a564d22d01712b1e024928c8ad3124401042d18cf22b1c72f856905a22b1e1838b7d18c6492a168c2d11cbd2aee16e8020955f12ec8ad488b840e4bd2137cf0704dd163e22c842e848f081c30042418482090e11f8dac84832b1c2c7823f0486091c1208b1711162b2c5da488b872603fc2478c3b11162ad461f4243958e163c1218b17155e2aec247848911162cac55a8b24955f08fc5654243958e163c11f8243162e2b245578acb9cb6222a564c48f0912222c5658ab515912b1e2c7823f158e091c1208deb18652b1e2c7823f15c2090c6f58ac695c308fc6f58b148b1f2b8411f8deb1bfa2b8458b8bb31ef6123c244858f1ada2ad459f4bb3847e396c2c74b3f98463312570c23f162e37ac56d8aeb1cb63dec247848915c62b8455ac5f5201d172e0b18fbe8b1f2bac2e58c28844309242c78220812b3e1404a8442938f3e146e2400180023e0c5f64001938e2ad40008263849600cc7dc802080032f045f78bf317ae2fc42ef8bb30486155c0008bbd21ca1dac34d8d8f04c500065eb8bf117822ecc2b78bef17e6177c121855721ca43ac77c876b0ede2cfc0008d8f0eee42fc5ab828b0b47168c8454bd7938e39f455a49c797de2fcc5e089c7064e2fc24e3cbc1138e032c59f49c78072271c5eb4bef997a2f0466f8bef0842033c59f4cdf882632f61948bd682d701ac0b54c65858a3b6260ac5052455304e01f8037085d1a5e1268dd8870f0e1c0408696980707d40fd8f9097f717d47e04bf989463fd25f5cb75019a32f203cc03300f12f4e01e81630c6245045694ba1819603445d04bab9ab62eaa5a6c4b70a512d1e59180cd01a22dda593c2451df12afe04d805f00192a860148025005a2a821cec39d242e121c6aa492d88b23e12447cb39057212446b0434b8aa6) (ReplayFast.packedGroup 6 0x54e0a9824684c7098c1468bdf077210445ec43b984c60ee45f4828d082e2f7a1dcc263051a2f7c1dc841916790ee65df83cb17ce098c1468bdf003a10045ee85a707710f2e1e5858f15650f2e14683d717bd0ee601585df0d5d098e5df83b9167a098c1468bdf0796102a131c3b9167a098c77f840a88430934121426397b22fa42108be5051a2f7c13183d309162f8a131cbe704820c9c1318ab288432f645f4855707722cf401583950e1a1c3c3b6877708422f9c2ef8aa50b1510861468bdf07ae102e0658ab28773102c5ec8421177e2fa412183b90b222aca1dcc28d17be39f412583b888430a3420d8bde88170a3420a8bde86973fec815428d851a2f642108b3d0696102c5ee434b851a2f641a5855d07ce168c5f283d1079a05c45f183b70a462f6c21985b30bfa2d2433e80211fa611fc5f045fd8b3e35a22d9c44d0885168e1468bd90842107c59e434b977e0a345ec844d0695163e0658bbe851b168c559858f17d22efc1c982431cfa092c1468be68b4703445df458f88423f3c59e4421819e2efa146cbd90bba15ec5d8856f051a2cf412090ea851b2ec42b78bd90bba15ec5df82411766312c3b7828b051a1ddc5dd85a316ad0ee65f383bf17b615b41e58bd917d20ee459e8bbf003a177c5d9876f0eee21ac2028bdc87732f9c2b68eb90e1a1db45d98bbe8697163c5598bdf17ce0ee41e78bdb17c60d2c5f484210b650d2e00e834b17ba102c2d9c0cf167916465df83271e022f9a2c7c0d117bd156e1048b428487146434282428a3f1d7491d451d822e0082195c17d0c7a14ea121c2430bb2007428f8f4f0656234425e832b0a32007428e855b003a0cac121851f11a248ec3ac878d0bb2080c7a78625111a13f471c455b803a0cac12185d90a3e234422a82031e9e19b46a8451d8cfe235a195c2c30487007412185190d12234a177c3310b25090e28c8685003a090c2ad896705de0d5c05c835912d21a2c904896085df1464342801d0ab6259c34582ef124e0cac7d4867f172225a42c880b886571464342801d0486156c4b382ef124e1a2c44489690a3a49d405c85910b1e43d4305912b0655164600e896103f220ac8638aac8b1f007434589612376476c25b89528a3b0b1c00e855b0a321a144b382ef124e1a2c4b0851d039a47144a98f3b0d2a42ea28ec5190d0a0c54177c11d0a321a1400e82430ab6259c345824105de19fc5c88dad12d202e41a98b3685df00744b082ff05de431c33f927512d246ec05c42438ab6146400e851d017200643428967126625a4121833d05be249c17f8dad1056019c0fd86d712a6163c8bb89608b1f259c30284c1098e2cba121cdf104863c14907451d8a3a156e34485188a3b1464342801d1e9e147c4b084bd0a39147e34585188a3b146400e86851e9e258444491bb12d10b0600e8821101a0b044154519a1be118c28c451b897a30da28cc11d21be3a8c2f5450f847e047411f8b1f0481139e00c860489cb209c9438824898b19bc147448d896e48ea23dc2c7152111be8168db08807083409890a2875300f4927801902350e7e3688c0c86db25847bb894086b72f345e1848d19410b2616486da86ab1cdc2e0433b97422faa0c3c22f030d01460ab815f23c227243d680511d9508ce01b8233027a365c8f0864a85f7466c5e542db87ea110a15ccc7f09062efa021cd892475006600c80430cc619947719262847705540c34003800619da10cc0030ecd078e0018a3c833f000c0f1419380061a7209ac0030d9102de00187648087145400c90570cb637da00cc043003219fc33d82a71911010e0218019033e04d405b8298826b067c00c80430a2a064c09a866b1c1208640db820725b221f210cc1bb03bf3e0c21641938086081c28a81891ef20d6c13481c71f4a3b2a09ac135032506de10381c5218a07b40358e1c8327010c00c819f153202de14d822f03de02dc03b8ed0826b010c10385150b62380c7c78093207e0712021c67b026a010c1ad8193037614540cf8f83085a163c704829b016e3b7c10c85411f7e39841fe4193803214547c18b32826b197c021c5150cd619e405e40198cf63e0c0cf82490cfe191c4da851520a60d6c00c84251c120a64153825704aa08fc65f8cdb15d6336465485dd004e16fa00cc9b520a60d6c28a8f83033e09240c9867f003210b470486f2803326d4829835b033e095c7c187430492095433c81930cfe19f401c8aa9080a37bc6cf829922ea14fc2a182a7008606b400c8eab06260bec07d82db16d6230a021c0a51b0e04d200cc1b704aa08fc22c918b0086006423d90ad15d632a409f928c8367011c2b78cdc832719e484281df03b6414c0d98d5902c208ec0d48515032610b40488ecb0b2e3bc41f041df8cfe077a11dc1630cfe19e40efc03d15a5076e8428328833f43840cf41d59ae608ea0cfc889033e3e0c10d821d2442004c2a1850e833f145457040f79efe03dc88a419383760d52095c2b91672223c2b48c06809f000c095836d0eb21d543a2869d230645a2002c15502ba3a92001c00320ae2962001c675000a11640c98003009e147c28c80a1116d064e002851f0a322ed2001c39f0a32147c28d89fd0326067c0028401080627ec0018a5903aa076c52584850916291c524847117f2290438c83d31499076e28c851f0a3627f44fd80050006))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa391c027164d01e612a8078894b07bc2524721803a02840fa8dcc8e3b085459a45198a3237fa0d8c3850361141e2aa8506814709f40514719832a2e8a343c4b5159916b60ae8d58894b079c252403180623bf2293c3f3204d0e3e5dc8547071d0fae2698170856f0adc480868b04860adc480871f089a149c15b89010e321a1c15b8901245a205c19888e50632042c2d6826311ea41ac1f5471991ca0adc4808719245a19f418c89090c0a41f238cc527056e2404343c67d0e31149e34382b7856e1c8c121852711ca1c7438c41a19d523b5c0ec81a10ead149e39887230a4e242238ec2b70a421c8c5af890910ee1c8438e88fc8e47235415b887709fe19ec48282b7143221da15bc723120a1cd4472824300320adc48447358e461cc634489048e471cc4293c4fd141a235215bc723056d067627f8ff1033a149a343c68712011cc600c8908856f1a1c48084fd1d0a3e1c7108451102e0adc79388ec8e4719ec1a389088e43080c1a6858e8e3b240433d8909069a3a14710844d08a223b41f9887308851c6638c89051212239443b81f72012319437f876908c21c747d988fc8e3f1184020471d8a0a42e421588ec8e33241448488e510ee4964480444f8382113a1b0c4d100ad0d7e1b0801906bd1c46068848f04c51bce6608cc31996120465146d9873642cc42b46d1840207ec42646c98b3e0f9232fc65f054d1a7600c81168d2b3f8c05e467791b2007422b915d003a0ac440d8d53121507c60aa815d03e119d61218ad68ce30804162858e8b6713347b64525824e3c3a1dcc3b90ec51476013855721d113963888f66893b466c28e445792c24b5c4b3424f8486197c2d9849d06160c247a282fd003a18148cb84e5089a252c3188dc908ae3cfc05f8a6109ae093c2a687ab080e3582272c01d232e305c27285250cd7258c49291b11051149627e85250eb21d5c35e878d0ed213f400e866b1ac64434416466b803a249c49486638bbe45ca32fc2430cbe401c18782af060a164409285fd093a419c2b8465f8cbe12742b84591803a164232fc6190c8e1a32318c44d2482252a2d9c49d048600742bd82510b3e3cfc4a584e4855f0074157882a89cb090c00e84e50bfa258c17e8309124a20a48cb91b289cb007412184e505fa0c2460b919709fa14943ac82030d7a146c4168d63125113962b890070406146a24ec243003a006405c867f0b660a6414e8f3f0cf617f424e857b0b3e25bc803449d803a006405c85fd09fe04348b289b51f062dec272849d1cce0f5455c44e5803a006405c85fd09fe252c08681ef162a090c285849d095e0eec29387590d7a1d143c68631143a0c1462f88f709ca1642318c243003a1ccc1819007221a164224ec2a5003a006405c810d0bfa090c31887331d56401c771896f097a2cbc58c8c41093a3592318c019003a045c8258c0b17ee2adc1938c088bfb007442c45f9a5d60f822ecd19701a1172e00c83ca8b67092412145a384ae3b8c1314591923e0b14493458f9b4a49f22b8c01d1be5082e1058513038d148e76d8650889307a4224451184860102245c57126064462242c033007a05c2020ccbf090a01045ac4485890a14447718cbe890b31f4242848b04ae148a243c03d0b950ea607885f507511216242858f090d12162458cbb1bd612122c7d019197d121e2438cbe8a4732ec7c18484890f31f465a8bd3178e12242438c9d1972107c291448b891636b2242c57b07be0f9464e858f178e32fc5fd8cb5090a32e432c86290c09163e2bd83e5193a122465f8cb5156a31f22aec01920a9148e5b680290c62148c2ae8f83085e327475190a51dde08fc12b8c210bb241d22aec567191a1b6416e8c6c8a47159c36c901b18da0b74646448b84aa31f223fc54d154d0d2645c894b06921522219c20303ea22ba205c11704c50f2e08b83ca87c71e3c41043cba336098a0b3c605004103460688afb1a1241ba068c3e301a23f3c68340d180ba35a42058cf1004e155c1ca870f0eee320400e83e30796341411f824d185a034467d83bd080a33d467c8ff902cd102e64083e3082a034467d43ff96fa1dea1f1c05d1b290f2e1e58d0707c632041ff83b3064e33c21ffc57b00ba0f840658d9087c733ec0688c8087970f2c67d83e3019a2dfa1f1c57b00ba47241e5c05d083636521dcc60d0c7202dc86e439f90aa219218fc3e307fe0f8216ac10b159507ae415881b117a20a20c6d0c51c2d03e631a8fcc812f03e48c74057a452015c33e840a80af1a1c33e856308c248a402b80970c6e1a2c0c682d507c906362e785af20e62ee42308057031a07ac20e84230a0a0f6c1cf820f00ee01cc18f816f1c322eaa1cfd22900ae025c31b868b079507ae230922900ae025c31b868b03d50b5620e81eba4ae0ee20c6c0970d1641cc82c8c88812f19f434386831fc5015e219841d06522aac33e92290d16025c5098057079601dc6eb409788661074194859f0c45015e33e8559155641cc34585cf0b5e11842238433083a0ca42118bb92452284c7f1847f00ae07ac24580bd06c6025c0c6914716a612a416a8f37073d122e03b8df480af151c0f88367017a01dc02b447f9fc6083c2fc80bc886719f4914868b24561a0c5558bb906ce396405e440b8d160ca420e86830d0e48ac1e5cfe307730d9c05e428d8b3a188a123c34d253d) (q (ReplayFast.packedGroup 6 0x13406ec68b128101364b481f112c20374284895b0c7a00ec026882b09de411206ec03b009a20ac05c80dd124e1a148e5896681bb02e4493803b009a20ac09284ef12d225047b087010d7a069406581ce809b13bc4b481f112c2090c9168309162a40cc4a090470c7a46b201dc1f112c2086c34582a7007619f407f80b903e22584345894112d240cc2818f610e0a1b140fb927f0346256c065850515fa35c479c804d01b900ee01d882b03e225842e3824283ef02e44b4894103ee49cc499403b83e225843458941027e086c05c810704c600f48ea811501d603b411d84af09a2131c89f89530af225a435c803b210108ee09f80d1095230aa10dc1f112c2249c10d82338d06259a10dc1f112c21a2c4a0801912d248b4415873f0e021e343098ad483e307c4342821b128108c60e3894083e307c41218967097a08c40e3894106120bf441591a3124d08c64b3823b1232086c4a0827312ce07c441581ff1bce1d6435e8243046608c4493423392ce07c441581ff1bce1d6435e821b1282090c5c0810b1fda1dc41e5811f04c6254c02e8b91041241ac17c82331b0109ce25e81f1048601dc7d4820d23b20cc433f82030162254c4b48de70c22481c3ac87550f3e19bc31e863f0f1a1b842bd895b1266482c1128293221a097449390d10c5508ee4b3821b03e2080c6f387590f1a12f412189411e6644344934231957a3c5210dc1c703e313fc27e81df839602e20edc7330485071e0e381db0962254a0edc1c70a4212fc4158f271296076c3c741c7a20e071c87741db8a420dc415386311d062c940eac347039700644b441c7a20e006459241c5964a25020e1c2d9088506ee0028207038d06be52b8465172d06b63a98eb3051d06ae22c8040835311548d481dd0ef106160ee91a8821f45846d640a58e4e229a028c15d02aa39aa01ad22d030a238403b922d127e0064916805104ba081c0c288e1000a419408789f1006a02640d489f113e626ac886878b0dbe02920d4c4af1f5a38ea052c35105110146916810f13e2081c0c288e1000a41944d58613006a014475584af014a3de4310878b0ed224fc0d4903b089e0a820d4c9f313ce08c4053c63d23a10296916818511c2001410390651356043c4f889bd05be06a2028d22d040e0614470800520ca26ac01a80a5014e361c49f92fd035a014400e89bd06723d020c2c23f006a06ac0c28dd9047e090c64241858356061411f8243245a043c4f880350af6161c4f781af0bd63a2c56b41af800a017475f41aba45a061408789f1006a190c0d5857b0b0e17ac4f741ab835612b401a41ab806a190c0c2823f048648b449f80190bd6335c69889f2830b48b408789f1006a00640c283d308c627cc11f8243127e27bc20d85870b7a335a0c2d22d003227cc11f8243127e043c4f88035000a081c23189ef0836161c2de80a5014e335c1eb8ece821f001401a8d7d1be100d60d587510df248b40878035066200141038185038a46340c489e7137a36fc7ac82c71c8626aa0c2d22d03561d2c3cd8035066213bc28a89f30ca218f40c241aba45a06a491681ab09de06bc19289bd030a1e048cf89df08ca393a0d7c1ab0a1a48b44f88035035613bc19889e70c7a19443d0878d035e38ec4ef8611171106be916893f0c8e18144f8810f000a081c099816f095e44344d58d9701f6072a0d5d22d0c8e043c0028207038a46340bb818913ce08c44dd84df137a1e0423289df1c9e181468541858a1a279a087d22d006a0cc40028207003227cc08781c5231a06140c489e7046226ec4de81ab037619443d186fb0f02467c4ef84651f361fe41da839c835727cc3028307035626aa087d22d003200d410381af021e18145079253060e0c3c47081d5048106ae4f385ff0355043e916813f038608fc49f801d049230a41528f8315d632a408786a2839700747c18e24838700141218deb0436087471280130a8643020ddc9ab06460b220d5ce4f0dee277a01ac019245a0014140818b039613bc1038f931c960ccc01a92811bf23e0c7c48fea806b48b419989e7137a001425781ab099e00d44ef84771cbe119c82f8d1e835727cc32289f10c0a0b7c32889ab0f461bec3c0919f13be11947cd83b51c4d06a600c89f2830f02ac36981c282230c5c068410f99521554079d25519b1024625b8f971c5e2d32047cabb192d01467c680f2800b43847c18051061e0064302810f0222055400281ab1f96024418481610606058c175820707c2023c5ea89c31b3a2e4a002c09100a20c241878207000a00640c382a700a6181470589c3192d0016231805103b60014077c2eb0bd500160d4809100a20c240aa8161061e043c088922d040e00643028187054e03bc0208a07142a07c40028f8d031609cc13d847e830f01440aa823b030e473a0d4c1db00a1024602885ad035205840b182eb040e06ec0488ecb0b2e0c7a0ddc1bf037640fc0ef405180a20bac26a8ee30b11014600c80510c0a40fc6884051874e01dc00c860505d608fc02880d1027e33dc5818d0f0aa613d40118053170d13d60248e1100d212cc50b405189ea01dc00c860500a22c0c5c380cb19110e9e03b820723b20e9a27ac07705d6096a1d3c07705d6096c0878111074e391a117c01f045e3d0a108cfcf09ea38ca0adc15b0421115e17e845682d70d4c7b1412f825e) (ReplayFast.packedGroup 6 0x6ee053881503161a4c3b087070e7e238c27e835106fe1a1415b418b920e029c00c881510ea06ec47190a90cfa23fa053c1cb120e029c471818b11f6077c43a922d209223fa0e5c1df0395029e05381bb8cfe241a053c1df10ea48b447f818b11f613c41018685056e379c3ab8769014e01320c5c1df10ea062c0f8850d037507c60ef88750032241c19881f711c6090c0f841f78662077c43a922d11fe0d5c46f863f1c7a0adc18681d483e3077c43a922d11fe006448384fd1c423a142588bb71e4e23ca0efc1df11e607c415b8611096607d40fb868b11c60d1480f41f783e20adc0ef88f303ea23fc27f809083e3077c479868311fe12c40fb41df83be1a2c47181f1120e0d347b08701021a3cba0f8c67d03bf23fc27f81df120e07c48a4867f11c507de34284ff11c6357c46941f191fe12f433c82b683bf23fc27f813303ea0d4c90482b724b60e6c54088eb176e02cc8648ed70cde1d5c3b4929a83ab001431741a18a0206820e5c01910e907262e98e64838f00f484c80051dcd07162cd859d138e06be3448318833700140cd41a59a2e34820d1c00518e505be2ef814d803a00ea09bc63d0c26148a06ec399026e30d204ac85f01a1003e110800f2009013603d882b009a254c04a896103fe3fb44b38685029a03740ea8940829b2504026895300f620ac04a8961097200ec71080dd003213f44b440dd812a258405c84ff128201344a9807b105612e401d81c51c41025611980dd009a254c03d882b00762de203dc09512d201ec4b0922d017201344a9868b245640cc2828f0c812b01ec33e896080f701344a9803b040612c40d2896922b21d543ab87610e961da438381a301720254499807b0c7e0cdc4ad89410a1a0534198929a812b068c05c8203009a254c25881a512d245643aa874b0eb21d1404a852112960c944b3861102de3b244ad41a3840601344a984b1034a25a48ac87590e7a0254290894b0346256c1f981c7035e24ca0e3c20324e5069604a85211296113400c80b90346256c2858f3483470254290894b08a201344a984b10406068c4b382d1124e4a1c3a087551c59068e0be804d12a6119c27f84b100764b0430887a71df61d643aa839b0e8a1b843a5892d093e137416b891903ba1d7c2624095812a02e40e58095017248b44b0804d12a612c401d81df009a254c04a80b9245a258425881a306ae0d744998b4512d1068e0268953012a02e4916896109621a144b386110f2e1d643aa87450e960534286895b02de14544b4416f88ce12c427e9288829b1a144b3922d12c2001402689530ab606ec499818b0f4e256a04ac09512d219f433f804d12a625842588197007607141b64095812a258476b87570ed21d6439e804d12a612c4281810d171639046ea84970c76027c3574095809a254c01d868b12823b6438286fb1cee30544ad404d812a25843458941009a20ac91680b903ea00ec33e89692066140c76c87010b1e1bb44ad81f706ce043423d82e0812b025405c84ff046205343428966829b0134415810d09fe4b0425e87590e7a1254081c4652389025600c896909fa25a404a80b9040612640a68967258212f43ac87570f1a1b0c3b48353171604340818a93034619b431d873b0c3a027c283414d92d20254290804d105604cc01d868515022504819894b1d09040e101852d0eae1da436187590e7a0d4c5c5810d172e040c78992190c7218ec39d846d0aae0d5204ac04d1056080c04a81c712820c3417f8967225e249a04ac04d1056081c0028133099a05ba026c21b12ce06944b081ff03e211344a583a5009a072404a805d029a0f7c2bd851b0395072627e84f112d23dd44ad414d834a07c41cc8393089a252c1d28961009a04fc0e38941041205344b4851506ba122c02981c8829b086c4b381a512c207fc0f8894b074a379c3ac873d027e2e7c8989179124d025602681cb012a08fc0d281f112960e944b0813f04362e7c4b381ff226240dc27e92a10a36249c307814d0eb23e6c084873d08ca40c4249409583e211340d2894b074a02544b0813f04362e7c4b381ff009a00ec3e988d300ce36b400c8acf12d240dc27e851b0cda18343078e390b0a1c720f8c21b12ce06944b081ff0076447c3ad86b303e2234c033823b9e7a3b0a0f8c1a512c2086c4b3803b214e250409f8457034a258410d8967223e1d54370803b214e25040ff867f12d244c481b89270ce604f417c9035044a07c210dc1a512c2013400c896909fa071c342894083bf25041a3836c834b073c026c04d034a40cc09f81de83e7181424e41a58d1606920f8c753123106964b080b9009a25a434984bf0eb21af439e8e571ac62e5c4b3892708ca132c5b5404d817219f44b090a9128204fc1e581a5061601320d2c13f079602e433e89612152250425f810503e6259c24e91c3124e0bf4782404d8602143c469403b83e2258433e82430076069417e8941009a2c94181882b03bf0d9c16a404d809a254c0f88961039f131c914404d848600ec0d282fd12820c0c41581fd009a259c30884bb039d06960f889610d16069415341cf9dea40740ef41a584863c8401d404d83e21a0c4b0403b83e2258433e81a5009a00ec0f889610d0625a44a0892712ce0c4c16f922d12662c5405c83670e721bfc3b48ed31f66256a0d2c1f10d162582026c1f112c2))) (q (q (ReplayFast.packedGroup 6 0x48e432b838e83d301e42da84ef0cba281c8bd86ff0ed219520b3cf8302ce07a491c807905e107a60f481671f0601e432e840d17723f8c5108e15244d07a60b380f51f0601e44da81e90cba10347f181c3244e08dc1f282d300ee08c2169c0791fc602f40df8366846f01e47f189b508960f142768dd70a2e06fc05e41e99f061bca0b3cf8302ce1bcc4da840d088607a4169863683d3197419c416781ea01e411b865d081a2ee46e492a5088e385423a8e1303d207bc286816719c20d8c45083a8846f01e44da82370c6e19e40e182d3878a0b4a11bc0790cae0fdc2fa85af060208da22fc0790b8a173a0e2c079151903be22f80ee835f00f42e4413586de02c409a40ef895214ec92a859d035e03bc0e2453b835e03bc15284a9078a15ac81c428d899a3aac74841c5938e05c20d7c4a90d0216740d785950b3a07143408dad0b3a0a3472e41c5838a12a2077c07901dd14de2c392a30ce6187a299c20d061201dc6e8452385864772287c9bf216626da27ad1f51a9512061e0922688c70f9c26d409589ae02521d4cf83000232442478c8a819f143c1d48b05019e104c58743a995de0ea4585846300022f4c588446395de13d458843a98902123c584800107522c421f8c0811faa065c2d3870b0e1e1c543bb83f1018e136482e40cf8a46033c2878ad908c605ba291c50f07a60bac287800116160f242478b048a1f148c2878ad9003a090c2ce803a8a47033c57789b5161e12a40b78ad88a2b107c54f450f960e2b642f08b0f136a2bba284c3831c463ae217dd19705f5129629984ce84773c1466d41c1a23e1d6c359823a82b73d242954087a0ae00e40298f831bde150c283830d1b3e48849138e2503821294054808702b64782186c5071bde150402982110072415c284912922ca0c349168351055d1426108801d0076141c7ed8df11e023f3c029905720b20c2417e849d06ae34e436d9125103d141e7808fcf0422415c21084dd9a2205bc6874421a0ae322220cc4210d550ee62db83b8864f10640678fd9064e092426e8e5b000213d6244848f16122ad458544dd819e0c9c588441984923c1464b441583ea05f429d40cf99d20a9458684dd171e033c20c84151a251066067841909ea014c00040cf8a0e34940678fcf171d033e64980cf1a31141e649801d095216d4590803a89eb124469144dd8196324a267c46309511316138822289770234750905a897312a42ce8510895b01dc12144a980f217aa007c249001d127e03c85ce8927027c2dd8e10831b00140c6448b800a46321edce8b07bd01e677f89b508c608446e04075805a4412037c48b07be386c1ed8dad00de01e44b9848b07be36b4340801d0076386c037807509262ffc0298d370c9610a4217868520d621fc82c44938d0a042c157448b89aa0f6a23fc12102461a6219ed11f0eae1da43ac878d09860cf48b185df11050aae55e82aa88fb120c010447b9ce226721aac4bf06a911de418810511210c7e08b831f04c511b600c88b288d70aa40c489c288af193c1a38784889f46945e54115822a475484884d6889312cc49d44218b4e15b41c285530ec601241c287150d1e11ac942925e87eb14fc76f428d8aea0a342d043d79f0609621ded08304b309641de8d2d136a33ba12cc2590842010212cc041048609640208243077a34b44da897284b30964589855f1bde01040658b94877b16d40208d2b0bd605ba1d3c30b05fa0c2460b439d96aa3d6c6f1437f99fa30c21b6c4490a6d0d7605882b10ef10d5627e916d0d2506de00281b686a3042c01043398d022a320c7c2430616063a19bc04d22ba236422a82b110363c54485433395761b6a194c2d124aa0342191c4b710b50c7e0858806862f34544a1430d849e422a180c3f514410b4616883d3079a077c316905710c610ba17cc8b9073e041413142e18efe39ca16cc66d169d0b5605985d31b4e3a7a168cc110c5a4bda14fc29f00810b26059845108f90b1e1638b010cea0b2406885a31dc605c41268ac315ae00742ce803b0bc22bdc2cf83c9077a11845788af30dba155c1c6849921110b2633a859d058e2c041e98af715ae00742f0803a858f077c33a40c5822e057c06242bb84063daa150c13315010a5e0028e16852719bc2f341678b62189a097c64702cd01c60028207025e4a9c038860083e301dc0f842898266066a140c4531b9d09ce0028b4082a701b403981528467001456841eb822e2ac20c7c01d0486093c01d82fd22ba04ae22a867681eb26d43118eff1f061a1433f818f07ca077c5558c0f03d602f407a8427212e04aa07acf8301e9063e33f8f830d0a105c231818e83d7158c15d418f8ac63b7c7f1812a81eb0ca434581eb081a197407a81bf172103d628b81171f521a2410683651772295c07880f5031e374a118c243191107ae3448329046219a420b868b03d608cc54692268467090c36490711ead07ae3348331081a105c27785b51fc6489c00e8243009a15948cb8d4d1f2a178c6e481eb16621bac8ae42318652197434286891f521a52110cbcd06b6328a10dc4cd1c3507de122806883e3001497041df8b3a167c17841cb90f20a5a0ddc8d1101a235c0e588c88317090c7828aea814f029c40a818b03be06ec471810b22361cfa0ddc68b0375077e0c5835111a506ee47f81bb11a5072e31f833d1e99) (ReplayFast.packedGroup 6 0x69e03c8bb8834b0d8400a419d848a06ca0cdc063157d05ce0fc819c82c30014188415982c205620b6c4ef06b5059e02e8b46826f071c0f2412d84e6081c28680051d5617dc90a80f59f063032060cf83244d022e6c3819a80f7022c4da82431d9a090c0458309136a007403d865f245a0304128867d05520d9c2308b208183022c12183090cbe0c0c89a824301160c2418782a7053a07bc32f84ad245a083c0b6867d007a046c07882a906ce181484281a48117076c0454097800a05c2045c0f5012e19fc803812d0bfa12f400e807b025a005404580970cfe090c06080190172482c1168d0d0b2217f480390a1173904b604b8019048601dc72485c7025a36ea04bc243026e3ea40b3922d0552134c04b8cec82cf022c00a8166826f04dc345900a82cf181426e4137826e030412180770aca375c01e800505360d9c1b2826902e504de00a808b20aa1372060c1370d1600741218689009a457433f8fa906621a1406084af00ee059c05c81f51662371c3ab87690a022364549865102de178416c41678116090c12d81370d16005434286890cfe059c0028c4905ea13720b3c20d026f0a9c07ac08b099d030612180c1041a081c153867b00ee05c41b38ee3055233b2060c08b048612b46eb8df502e2096c97783f51ff9022e92e8243018219fc7d4808b01ea0a6414d825303da07bc75d8297007a0d9484c832e822700748db40f584861674060801d00f61a1446c84af0af61a2c8ae86250a3e1e4a045c4af01821a1433f8fa90d160074121859d00f6022c1ab80b901ea23648ae91bb166103d6175824300ee093415e408b818219fc7d4808b000a0d92045ce0904860304345801500ee093475d90d3011609e2060c0c1095a34ea060c2430b3a0a9c126829c817b112458d404388aa010c95540a1840210ca037c0a100de00dc03c8bb90182405405e836109aa0e7c08b8350817b00dc05e84d3002902f6050807917724054060806f136a045c05e82f90d160d9a060c0c1245a0052060c0a100f22ee480a806f01821a0c1cf903f06a1030603c80a11772405405e833100de3e0c01b84af136a16d40608a07073e286c1a8810b212e1aec9598b868183131c2898b331c2a0152050c67d00290216298842680df015c01d89b51a0100ee01b86570075015e2308014806f015c00a403188aa38d491d4015806e00540188f83007601bc02084171e5901be01b80310076005403c806f0ab20f041ec8c0f20e632b45758cb318a203340428b770d2e30a2037c06f2086113400a80311f0601bc1ed80a1074a00dc01d8079177238947098013043d0286226801500623e0c03783db006e00ec03c8bb70482410c7b48e2480df158c22680370062005403c89b50b9e41cc03785af04b60f0c18d406f889a3e0c03780a104960f7a050c037006200ec00a8f831ed20d3a037c079006241cc01b803b002a3e0c2a389b503860e9422f8f1d03de08f417b84791dbe389201dc07903c100c600a803700763e0c32e8031014201bc32b8b7680df00640898657244100c60378019002a01e42da88bf0cfe22bc018804108b222dc84e838a8063006432e8015006200da037c015006e01bc32e80190063195c7c189b52442044c0188e0080df01bc33f80150076006401b84af00f2030445883431eed030600a804108b200dc00c806f0cfe080c25785b50a8a0594454406f936a141c00a803b0cba13fc0508b708077006405c8015136a00ec32e84ff190500ee03c804d007600542da806f008211644a485e50efa1e3401b84d512c613344a884af1f2d01be4da865d002a3e0c01b84cd00f2013400c844d1f2a01bc33f8665127e2c9463a406f8ffa488482081131e2100ee4da85ca802b26d400e80150b9601e400e803b0562005401b84af0b6a01bc2b180c10a9a03d426b8fe3017a0cc409b915d122a247410181a6826f01e45dc8547152e007401d8243136a16d481a8299044a059c4b2896312b204dc4924167803a48ec10187590d7a059c0f482ab1246069c49541e992ba069c4b54167905e069c41340f580f22ee42a38243136a158c54b801d00760b1425784cb252203d41168f1d0d0a17f42cc8571127624e42c8893d15da174c30b8f2481eb01e407a40c180f2151c5dc8243136a01bc2b1854f0b5e00dc060863309964a44876841d082e311407ac685054d030603c85471772158c2a78f8b003a00547f1849c80df01e400e803b05620054121823f006e0f641ea83c3079e01bc26b8fe30932070c4a58d3d22b6086c61c4015848601dc01b8079003a00ec00a85fd08aa030400c80b909fe195c32e8ba90836353a060c4d500f21a3200ac243006e340c33f80791772151c198801d007612bc2da801516622a8c8ae4015848626d403b8563002a40fc75d4037806e090c4da80c1207e1592060c037048626d40608f57003a465c4da80d081833e0c01b903f0486077c03c8eff07ca105c54689b50486025c00e8079003219fc05c85fd14220aba01bc037082e104c91c8ee30441025e7718564806f01e40208f8302ce03d401b80191772030404b850d03d2489c70c81bf191d07a603c80191772405a04bc07900322ee42a386f32472088404b8ee112bd00de7c181e9081e108c74086f3247208842ff8037097507a60b3804100f203d445c81f5069215244a58f8303d2)) (q (ReplayFast.packedGroup 6 0x3b7c010409d95360a1c067402780020b747c1802721c20082013c01d00022bac000801d19520b74000801d004200f466c8001003a12bc01b807d1f021d3c385827716ee0a1c64b84c50db6009c3918c89049230a2013c217004e0e0c00e84af006e01f47c085b91af20924614856f09ca011c284809d05961a3a000c2dd095e01bc00e8ee31e0a159c59d803700fa41c47c18b591f622ac45e180130aae0e541a78bcf07c20f9400082e708b20f0c12d8ee50aee310c2ff8c56878709240ce8bae80033b8c143800105ce0d9a1a7d25504c50b9e342860485bb0b7407f84af1f06007491342dd80de120c2478567003a3e0c30485f5193d077e01b807c80df0b9c037801d01fe003a037c65b1e0a41c433c801d05ba00547e4806f03be116c1a742dd85ce41c47c19057003a01f41e18f05049236cc1c1855715420f141ca870b05ba31a40678b65183a085c07083cf808e154216ec01d05ba0a1c5b043c58ace19e47b943c3a0ae0ad2173c019022e098c34e82e707530074007439f8776489a173c01d136a01f434e864724aa0e7c5e783a9167609fc1528f831e0a0b9c5588fb1178608fc12486e90b7e2ebc3708de50d3d0ea634e89b5073e021c000439f803a01f414390571675028e051829082db13bc0b68ee324710e3e0688c0520f60f3416882eb0ad231da1bed25504810d960fe83790e021af47f98e8c86c733ac0fb4361821612d4292435b8216084a1a4c04d08aa245a105c355069200e41ad8fdb041636a4047868b054d0d6e67e814c8417014c0a6801d061a03e4590868b08d6082a1aac9b51f9e37021a7cf830ac60d2400a84270b5e19f424f4349867610821a1cc3106770cec1a18f8315b50d0e19d83431f06415c654434380823e0c0668b668677010419d83490686415c66c4349808226d403e85dd014e09241a4905700a60d3c560930115610d3e3918c28869301042ee83490e4603345a5434995823c5c54d434395ce03345b9433b847e09040048f05001d0ce6806800e866f352461e4321894a143a0b9c4a502e50c6e25284dc8623129419b40a7894a029a180c4a50cbd05be252816e829b12940a6404d894a01320d9c4a503650be625286d085eb129481142f1894a148a16cc4a50a910b4e252839e844f129411342cd894a33fa163c4a512950a9e25282a68583129416042bf894a401a15ec4a51fed0abe25291ea85571294891429f894a3df214dc4a51c550a66252868c84f312944be4273894a20e2138c4a513ad09b6252898684d312944c84265894a22c212cc4a51359095625289f484a712944f74251894a26fa127c4a510b909162528840847b1294404423b894a27a211bc4a5134508c6252889a845b1294426421f894a2782109c4a510d107de25289f6839b12944d2418f894a265a095c5dd00f903e6252807b04860134127865f22ba1a1417e812a811f129403d818f0cbd021629a8084801f3e0c654811d19b2155401080f9039a3224047800f18520a940fb8aea839b322407c8f831952047466c855500420a9457581cd185207de023810b2519073625282a515d626d403e80f91f0632a408e8cd9004200b41248fdb014e2ddc2ee8eb906fa010438986a903ee123c7f28cd1077632b207cc4a51f0607340478c892442489c298866101f107de09f8145063218d466841cd823a09040078c88823b047412b8c88833f15bc02385610b19023e04786da8287096468d8d44824b129416182bf1161020e03e85dd19b100ee7d4803a80fb01f47718cda80fb321c03e925519ad01f666d8f83054604946538bd1071a1c2c1c18c8715d2009403e823f167e01846c2800f16ea0cec6388491042e0384669868f01021004658407d9f060a8c0928ca717a20e3438986a90e16363c1c18ae9004a295410f8c270426011c8828f6720fe01f480981f705d2184c14580b116ea05040a181cd0c424b6c3478793189e020c0cf421f990e092411d41cd81c6038466381cd18e104966d68255190d01f62b780c3019203340118047042629541518ca707063c643a78ef9251a1c2c6c78f67045204947af877d0f061bc40cf914f01ce01f210ed1db2081086e92a82d10c4508466b484af0486002c28c806720d9078e05780da838702cc0588f4723f2429c4194199909600d4457411586ce0aa4067403b8d0a0452005c00b1f062bc2005cb03001600ec580400b96063b8c1c982630332002a00dc321003609b4138821d1e660d7a0ccc1c31e0206620e1c69704222bfc0b78ad68333397457f8ad70482096c446400b81fe2a74578802b0aae1224248871116062be457e81c30bea2bfc1ca870b0e261a4438a86b103c612642518af30ada0e8c0058667019e066456b41e388ea3f9c26c8f2315e906b61cd878682ff1754058836f040614b4018885b1a5e22f402187550ec2017c03186e11bca1d4c2d4807f035a05e60bf8179256106b60f181931ece11fc36a4179816205e2051c047014505e60bd81790359028e2d4807f004601a493586a10d4a1a6c3b180a3059a0992107c8bb0a5a19cc7184207815600c2077c8af08a2115445480ef116107c63398e7e82e7090c77b80a682b312fc0b9415382b2054a0f6c10b06a907a622c8a8e83cb133429941e189720a7a0edc4d503e1070e92a82c680f301e46074051800a01420d9c07b055d) (ReplayFast.packedGroup 6 0x9140f3873d092a119430c86050042045c29081f9037a08bc5b586c701262c8a117c229040607bc048824e845312f40f782031bce1d643c6910d0452283440e81ef0452283422a84bd0406379c3ac873d092a11943ad877f0eaa1c9c3c6873b0c32079c30280211a6e045c0f18521002a07e40de822b09ae04f47cd86c71aae47fc1cd83c11a963e8c85985371e66203a115c393002a35943778d4d005610046a18c530d623f52114c4bd03de080c6f387590e7a1254232878d221a1d5439381e71086088c0488860844704f47cd91ff0db107e66a78d610d8e135a0f7c1e7097a13f4109923b0eb21e34886884302ca2144417801d10b648fc41e85871e6620620f3c1e3097a006411e923b0eb21e34886880103ce059440141e7847a02e400e885b247e1ffc2c38f330ff5078e25e85210c32065c08681f909fe045c010873b0c0a0e4c0f181e705a6196460384d701260b4445141e78c0a04340cb81170cb22ff20f1c44d25821d6c35987570d8613fc25e810d0c32065c08b80210c0a452433f87211041077e30884b30c41017e05985d3058a08041b487050dfa1c0c35a872d0efe0a0421d85e500be15b42dd85b70a7a163431c876b016e1a4430a83a2839f0ac42ea86e50f061d4c2f382250af60716025825a834311641de41778b6e05dc36686cb0d52364c0d08f6f057602b41f741a19bc61d6c3bf86b30eaa1c9c101809f200242cc7ce8fe5050105e6080904c80c301840f141778afa17447da416f8c260ab20b1c5a50c7a19046da415f899a4892078c46701e1055e03b809680ff1d4c023807f004605e2095c04b0015043e26a80c18346001406040f7950207bc74a40f389962a0450283a503de1194231844481e31d043a5928881ab0d3427d8670817700041e54087817627e412a809d13e2115404388b30342250a043c0bb13f2095404e89f108aa13f46f1875b0efe03542e9808681ab02744f88255017627e427e8de30eae1da428689d91d2e270419f8942817711b404e89f104aa115405d8177032a47a40868bf48177095404e89f123123a6c1f389d909fe0e7204ec255217214144ec84530ba619f44fc80bb02ee13ac1f3809c8177305442781fb0176270433e8255217227642e980b308a60dac0788b550e5e1ca409386c313c6073c06a89f881e33054427867d13f202ec4e083e723f622cc19a81fb0c7e299a06ac8b3066a3a4a05dc67d04aa42e44ec81950a0a13ac1f38b550e4e1dec2e98453010e27e204ecb550e4e1dec043cb5b128500be212802f085d012e8388093006e0a9473e809d1a2236b411f807704960004644804d0bc205bc68083bf00960a9c0d9828b01a233dc5578c2e80970a9473e86371912021c3458d11000201340b7824b047e3e0c8cb837b173634fc61f804b01762e1c75c870b1b1e08a4115828b05d20c4205dc30d1911027604982a51cfa18dc04e868b057e322204ecdad013a024c1528e7d0c6e00dc02e8077000201344b1882d232e02e43d484ff0352113c15f8a7120d6021a04ec093054a39f431b8f83006e1d0c02e81971b5a01dc12580010032013414f896b12c620b48cb869309fa080c3ad835d0d66246c79f894d01660a040e480d50e8e2e6a043c68b0002092c043409387b20f541528001009a3bfc1bf4087870202ec0f3810f062101be000804c8067178c0954027800a2b1200dc10b20d9004e026882d1052161c91e401189c63f9c623854b2135000600980530002006c019802702c6055c0af82b504d63b7c87085412416024c0088274804f004c029801b003a01f416580131f06009a01dcb91007500ce1758012803740fc009c01d0026006c079801d0026322200dc0131f0601bc00d857b003a322401989b500f901be043801d00263e0c6548df10a0e09241528def0abe150411f801d1f9e01f4009801d15d633646148c97008e147485f827d0516422c6284013803601bc0e2801b00de415c009860480373e0c1d480f120ae3c1411f90710ace007403e813f01ee092400d809d1b66155c9468047183a0a1c5a5401b875203c42b3905701ee0004009801d2036006a07bc013003a0ad46f6801a81e33f844da83eb0029033e7288040813b007404e401ba32a03da009c0010c52007403e80011f061354968803280230a543134001803a006c00081df1f0600441818f0521c2489a008c1df136a033c00d800102aa03c477185671e0a37e47558223061e0c2400880131afe08bc1af832f1d560a74137422f84f60a747ee40f1803a3e0c078922682ab092458f40f1803a077c7c189b50036000401e90e102aa057476f8541195209dc00e8a0b0c4e08bc0788b9883bf033c00d8001003a05c4070cee31911033e00d800100ee36b200dc01b054a034200dc0d1003a2dbc5718023019e00dc03e827f189a3e0c650801b07063ae4637870b042e33447718f051796092407083cf1849033e00e80cf03bd0b2e00e8ee316ee00747718287192d033e00e8c18804f007401e8ee3004d00ce00e8f810b6a000413b8b7719a232a41438c97019e004c01e80330042389457592ed0e9e1b6c385821701c22bac712922116ee0b2c21483df0946311a165d22119520e0c015839f080232b48178cb2819f00745bb8287192e0ea4013d06b1f7e1ff2000c001003a009c1528c88804f009c2af800105ba)))) (q (q (ReplayFast.packedGroup 6 0x2fc932926107ce1e64459410988ce13c46f1875b0d6601843bf87550e96373c779839d0bca0194040816305ae137c0c0904c820713340af8f53114e276207ac05b00e6037404389eb09e2378c3aa87270eb21d144d780f513c604cc266810113b242cc1cd84aa8203034c06f40f1810e27ac2788de30eb61dfc3aa874b0eb21d14857829313b202fc07889af1e4e278c07ac4b1250d03c604389eb0262057c4f1878105ae270493088b281bb016c06e81e681bf0e940de40dd8586161c25e923e81b30e0c0d087ec80e7016c01781e711ba213c160887a80db212c6c189d480b700bc12a825301a6079c06c826501ba037c0fb806d00b608b2036c4fd000a08cc099805d00e601b444582ef030d037e06c801904c9037606c82650032095410f8611005e094c101903703ed0366017825504a6034c0f384ff097a1e5c3ac873d0d7a080c086929d241a12541168103043d034e01781e705b2034c12982550406036413284bd258213fc3ac80910d7a087c94e83a523b608b206cc0d304aa00bc1298203097a00640fb91590eb21e3416c910d03be096410f8ec9074a48942d9879481a7115404ec02f000224fa02dc06700b502360848178805f19f401781f7011a08ec31e809d245a1054132409d8d0600bc0f3822d00ce0be4046867d055607dc11d863d04aa050426084c7022248a45b5826508ca041c360408d8a0a48ac341802f03ce08b40338dad05f2095485c867d03ee13040a084c724522ca42818124805f19f40f3802f08ba42e404684d30d060b0c04e89eb13ba12cc62a409d811a48ac2778683245a00bc22e80df03ce027445588b30c2212cc23385870565027606c80de811b079c06f802f0862117485c808d013a1a0c427409d813a079c03384b503ce037c017843108ba42e4046824301a600044a140d389a21b3a04ec1e701be00bc218845d2172023434189e2811b18642c38c67058602343f7884713ba07ec03392e50c7a13dc0a887930f16042408086bf0d6a1bec3b4814f0c9a07740eb812301a60e1c270408d8b0e1844936861d10921e2427b80f080b70c64095402f805e024c26384d309a212bc06f846103ce016c4e889e31b06211a02dc05b13b202744f5884f08a618f427b8067163a1a1c28988b280b70b0c2c3926d0c22211430e845300b500be121802f01be079c04689d1245222a434189d90b0e49b430884b3108a187491587930a0a1bec73b89d2811b114c38f402fa452037c017808d0d0627ac45980d98c7a1052046c683013900be0f381d101b214149158619006e48a4230867d03de3d4c5b5813d075611c404683fb07f203d459580dd182600bc6ed821b0901036606c89d2811b00dc2308505084a0e6404641ef83a248a40f381ef01b30b0c06c41ef9152274c4d48505239648ac42241d183de037c91488a903a224e20f7c24303ce03662c380372452118422980b3077a39cc16a83930f060f9c93786b50e5a026485980d90736132460140df8cfa079c54280df245a48ac2698683116a13bc28289f913da05f40f789e508ba37ec8ed89db06c611941cd80b307fe3e720f7c67d08c207bc1b1851083df19f423081e701be1a0c4fc84b30c22161c915850513da48b445a8c5b08ce12cc3a0874b24221e641cd83e70885037e33e80df0d0627e206fc67d10a2037c22e81ee8283095417c814083df07dc6c189da824b099435b88a881eb079c09280f505e9049e0938107096a05220a0c1e7045a087c03386d681bf214493689e48187030c0c9814101be4b220f3c001119506f6496818988b207820a1c885247504e6787910f127d04be11d821f2156094207ac117021a04ba02dc2e10f21007e1d28459219a0b6c02d83ad07be0e5c1cc854f027211cc00f4045a4d6011402484a0819f04840d84089a5c600e46f8408388aa3eaa01cc50700720d5c1ac830b061200040f94039807206240448053136a082412b905700021a2c02680f90106033a044cb910073459401c80890659025628584591e69008630c8521097a050c07a80950042093c91d81650eb2211c3c682fd03dd00860de802108ca080c3088fa1206e115400c821281eb12f40f381f8804306f430c85210286135c01080ff0032181407a41ef8c4a161c40841bd8286078c101823d255e20120a1c1430032050c01081e3097a08f40b2867f10cd050e0f181ef0eae1d6c3b4877f0286202c11e84551a6602e20a1c143037a03ec6b5802101fe08a4286855a84531864111c521053106f625e81ef0eb21e3488681bd0ec21c1c10186190c0a008407f83331b2e164c1ba862506b621442c382fd1031050e30c8605004203fc25e8521028607e60de910d0f261d740f7c4bd040648ec9508212837b091442184fd141a20720a1cf9b16d61b1c04983a5076a0f041698142804312f40f381ef03f2080c6f387590eaa1d8439e878d0e4e1c1c24a910d08ca00840de8709107e08b409e8f9b073642cc8ff8844837b084c1118842804307e40f384bd0042084c0b28850804318640f381f9097a148426b86050042045c0f782031bce1d6439e849508ca1cec1c989cd037e348400a8d65037a2e9c14387610e0e078c384822d08aa08aa0fcc1ef097a14841018de70eb21cf43c68495221a1194114824503f20b4c8d7822e83f312f40f782031bce1d643c6910d0452) (q (ReplayFast.packedGroup 6 0x214429589e501561d5492d80a513b502d604e8455040600a402d81e70002290c3ad8ed50d66018425880ab0169021e4e989dd010e42ca05ac4b114861d54393893b24b60e6c8598938815b0e6c2bd85f88157027422a80df08b2277474c8976811b0c844dc80878736496a030c02f00522a5404e84550486037c63085d309fa49e404e820308aa14ac3aa872703ce090c030802f00522a5424c80df18c22d5477990af21663c8c2bf8267074501b600281a308f900a6014804f8cf2016a014c06d013a00bc01480a1009e08d4294875b0d661d54393805b0486079c000808d03ee1fdc3fa88b501ba27b4043885101562794727925b01f60e6c72f90b30c163cfc4ed40ab8eb61acc030877f0eaa1d2c16b879907ba0a4c32085ab0b0615fc08483a0811b00a4027802f0a2e027405082350a521d6c35981e700da016c046823b115a3b540438979109202ac056892d087a13546a340ad80da01ca055c04f005208ec04e82350486274c0789076811b01b404e802f0052028402782350a521d6c3bf86b30eaa1d2c393805b0486079c000808d04ca1edc05683e7015622a477990770bca42bc859806587d2019404540ad84ca18f451d84db03b21194233909f1156393c40140ab814214a41328ed5112249941cd83dd074a22aa046c02f00520274027823500b6023428b824309aa332a046c09d005e00a4050804f046a14a43aa874b1d3a0f9c452806d0eb61acc393824303ce39dc2348087045a1ecc76a808d108e21142b98830811b3bcc83b90af21660fa404f81b0810f090c03381a9030a05ca036c09d08aa00bc16c802901de027422680a1009e08d429487550e96016c0fb823b114a03cc14d4029813a0004036802880e711647d781e0805300a400089448053013c04e81d3009e000449e8087013a48ec3ad86b30406079c76a805b0486000401480991de6243c28884051f5e24e2014c20324761d6c35980610eaa1d2c0cb804108b2023405581d903ba02b40598e6d01b21fac014884503aa054c0394029a4761d6435e820300ce05246c5802901c64132046d23b0eb61acc3aa874b0e4e080c0cb80310576427c02e806500e61ecc42281c90a8a42bc85983e9011710647ea4087809e027402d824303ee08ec1018fa70eb61acc020845904e202cc83b817300ba08b41928233025d013e05a809d04860004101804f00da14b43ad86b3255602c4487406d88aa0132027c04f03ce019c04e80b5048600bc03682c901a501b6027809d00da02d402e82430116099402180b3010d022e02d808d09aa022a036c0b5013a090c0f3806d03ee037402180b31d8a276a036c02f03ea02d404e824303ce371c7b7806d017e0b641388ed512e902fe02d8243009e079c033809d0312113422a8527045a492c26a8227184901b6121809d016a3dbc000806c816b02740f380db01ba02fc6e387550e4e1b84027805b0486019c06681e108b203d471b8279045a09c412884d5016a175c0ca871904ba0e6c07e832e81eb078422c81e700ce02746e3850103ea090c76a8975106203c607890ae81bb07dc4c0923b08aa230205fc05b0486013c06d802309b202740f3800100ce03340f080bf04ca043c11640bf840614b476a80bf08b225d206dc09d01b6013c01184d90486000476280dd04ca02fc45440dd8002013406d80dd1d8a00bc05084d9013a090c0f3800101ea276c2e98e650a8a22ec2d38f230b06366a07acec5013a013c12180010a0203c4857893881e3016c26a805d03ce15ec0688307212a182c59f40dd809e079c00080671041036e027809900ba027412181e7000202340cb802309b2019c11680bf01a73b1442240bf8406174c73285450e2e3c8a046c05b00e713540d1812c809f0274121907700e6013c7628270809f090c04e804f00e6023483b923b08aa00c43ac875b03ba1af435980d701321434762848b1f322112046d077010f3b144544073813a013c121807304ca023444840738486027405f8073010d02fe0fb8981011b02c401840878486012c57140738126143427e8ae4809f00bc0fa809d00b601cc22682d908aa3a6429383f303ee09e407b91590162087c3ac804f0d7a0964093924b045901ce0fa8243013a14b43ad86b301b602c483b800100e606244ba4073a0ee01b6762893880b700bc03989f100b6079c036819900ce4672036c02f00e627c402d81e705e2034c036884b010e38ec04689d51f3a1e0c39690b30736476a046c02f00e627c404381011c75021e039802f00b6079c4f8858705e2034c04389df017e02346e5829312f603743c986fb05ae3b144f340dd805e01cc0f3805b13e2021c4ef8611055902362c3808c817f161c17889d51f3a02363be878d1445021e039802f00da212c4f8805b03ce1334043877d0f061e34396816f135648947a988a713a9021e039802f13e2079c178805b01a63e7406f89d480db00bc03989f103ce016c069813f24da01b406f89de80e7016c06981e700e6021c2c38882810f034c02d807303fe00bc09f88dd0a5a1d6c35987590d7a079c0008243010e1fc43f9806113d6019c84f84f101ae077405681a9011a0522039c05b01a6079c000807301ba090c04387f10fe6080c4f584f11bc61d5476a87270e9625fc07885830afe03d4098810313c61e0423384b11382126c1cd810913b2) (ReplayFast.packedGroup 6 0x1b6342803f810e01bc036802900aa090c0468201007e043c41b88db09f21c0438286bd0d6a0d8408581470502263c08f8a81130900fe036808d0486226401f8dad106e236c08381ea807f02340368899005208040438055048613541bc87010de2043401f830712da0df4112823905da496c4c7403f807e098c72d8636811b021c037802900aa090c22a81651aba4a0c25784bf09fa19e441e808d113d021e0378029010e025c04e845503c211647a3824300aa00a404e845502ca357494a84af113a01740b0409d897a059204bc029010e01bc03680150486025c04e92bb06320e3a043c02900de01b402a8243133e08042c3837920a21c044c2878d1446263c7938dad010e20da04ec06f00aa00a49118243214e078422c8832812f01546d68243010e20ea046c2430181021676c87050eba14041a68e210d2612c41398f2704d101b6341806d0052090c11b8b8d04d2131c03682430052118402a8607046202146d68273010f0c647264085840219f40e6922b009214140c7406d88c2078433e802900022474229891121722454341802f01aa02e2032c0d10012098a02ac001118900fe2cf82431ace047433c924f0bea0ae4194403da4aa0f341e88d6900aa159401f807b0b3e00f41db83c90002010416390cd07221d34068405580aa0f341e88d690b3e00f41db83c900ca000416390cd073202a48cb8b1a80cb0f241c983d680b30084416405580020f341e880971ad2167c01e85d880930d34281858e807b0f349148049079200f40208001009a114c1e683b700b21a0c02a894c80b3000405c804d08a619f402a894f069a140c8e98671104648c44a3405586da101c2214049879200f40208001009a114c1e6868b076e0f4401489390b3e0db422e8943083e02f201ec03d07921a2c1db8001009a2d747c283931272114c1eb403d80020b14026403b96aa23a2019c97b133e2e344c7400da0da248409c400980121a2c0068011054d0026004803300963b7c86590e08067023c006400980123e0c006803300f6045a019cee3007a00147df811901d600cc6ab8054806700f4025817500660f7c00a8ee300a6012421681bf007611640df8019050604dc4e18cec809300f4002811901da34dc7df843f08023b7c2a084e907f900ce0ba80151dc6014c025803d00020eec1da80590aee10bc2148033000a06d46808bc908820b1a019c3b50776045c08d91df08820312006cf83001a00f401980051b1900ce443800d8066003464181b918ed00ce2438ee3001a012c175833b078e1ff2006c093001a14bc175833b00a63702006c2eb0002005403e804b00a6003419d8041009200cc2a9806500f21c34387876d0eee170429c858b047e396c0b38aea80cb2d8c025801500fa00040668adb076a101c56e846f15bd0126006804b05d60cec642400d8822014c025801500fa0bac000800d194a2dcc2ab807900ca1004657400d88220eec20080150546014c025807d0eea003402480790e1601b43488adf205632aa024cc9b15b62d9c64c85a701020d2a006c775002a0a8c0e38053009601f4000808514a6326c56d8b67193231ac2d38023010215b40248435086e085c04386ab0ee63f542e180c9032e191c28b84d91e461c946c9800d0d96039c07285f10bde0862043c217009215b4348876302763f142f68c9f09323852042c0530096005403e807900da32cc5e98c7a80f33ae43a78a9a80db005403e85a7038e014c02580010e161c3c3488777018e191c0328a9b16c22da410b856d1f8a1d8c24c85ed0be6493c70a8ba480cb1c4c358802b07e101860f88a6c80b70a9c03e405780be4142019c44d06aa00ca008c0110cfa0004026846109a2024c02b83550c0a13d202bc46100ae1344269867d00020f3402d842f0a2607ca02dc3cd00ae19f403c80848023118402b84c7012619f4000805b05a20f341e082eb1f0a488471280110a0a11d40d3842880b701341aa834280af118433e805709a2134c33e800103e61a2c142802e80af024c105404f814e00a476e90b311d100be027802f0631013e0178dad0002013c02d805706a9016e026824308c20dfc10d8c88809f090c6d68001009a0054108844d180a3764843402f8486139c002800e80530274017805b048600a40278061010e019403684f11bc61d543a587270962080c04688ab06562792046ce4f24b60a84232839b2166276c45288a880db019404e802f00b6090c014804f00c2021c2788de30eaa1d2c39384bf08aa12bc54a88511006037c4528c6108ca42cc1cd84a680cb0274017805b048600a40278061010e13c46f1875b0efe1acc3aa874b0e4e12c425f84550406079c000819700da2a5442887b301be3184859839d215e3bcc6e780650bc901b6192806d233e26e4150808c810f136410182cd097e12c4116821f1c9e496c150846507360b64138852b01661d543ad8b7d0d6605f46e7826500ba08ca030c09d0406013c01484af00b6090c017806103ee12fc27e84b1045a087c92d82a107360b64138852b016643243ab875b0cde1da43598dcf00ba0a245c5826480c3000404e8029009e02944a284550406016c0f384fd1dd212c429587550eb61c9c3598061016a02ac04340b59f06001401484af0486143411040a5813a1154101804f0052016c0f380b5116a12fc27f84b11ee2))) (q (q (ReplayFast.packedGroup 6 0x9e00385d503ca01ec345836f00aa009c02b800112ae1f5c4b587d90c2212dc058820308aa1234021814300621d5412f8023016e011418e81290325015e4e789370646272a013c0070d1601542ea81e500f60dbc01380010f8a24bc3e38935096e1234058820308aa010c30887551a5e02dc324803e804f001c000807703ca0c2402b80b9000a0a5c70e805d09de361c013405d8e9a080c14b811f0baa01ec29487550ec21b84058804302860d7409a8099042a098403f8183031a14343e84057861214041a0817b00ae159407f84551c7d015e25783ec80ab175403b81e5061201540988297000202e462c896512c624c47db895080ab015400085fa80ab00044b24049859e378a01fc0b10baa378c827835d0eaa154c2be86e10dea028c6f2403987721aaa003c039000d00ce2308336804303440a2812a803b12fc0f686031ac64a6c24b86391d721c2c17286e701d1001e030806f06e22d7400080210172007433e800700da48a4302800906a10076010806d000e35dc09f801d113200cc3808c01000d00ce1a38082804300fc0368007027e00746bb87050d8a0204036803f009201c4003813f003a008477a87e300de35dc382872d0d6a07f41b880950066070c4c28ccf1c52220421c805521650126036800723a6008201fc06d000e01bc6bb87050d8a00fc33e80490fca1f9c4d3816b133242e44c4845300ad012633e8007068a01bc6bb87050e5a1ad40fe8ef500921fa44c9845d1316114c3d284392166373c82880558136027c0674049a3a6001e036806f06e2001c0248c030ffe0af400e8379106e1bfc33e8769107a3ecc41a8461217214142158832809301bc162800700ba012433e91e300de227c91584ef0a0a19c444b4049800e017433e91e306e61c143628049182a37a44cd4049800e017433e91e3009201bc1b986ff0ed23ecc04287030efe1c143968c15007e01544c18453216639cc03b84d3015a48aa042d0b9171a11744c640498cfa01b40378371007e22741d889a7040202144c490b900922662042c3730e061dfc382872d0d6a0804229838b0f4a42cc6e784931ce5017603680850043267c010805c810b021c04e806e80670dc4157806d00de11342298985151e00ca040cde91329001e0368081245a001c041c01900e301744d04007a45a01b41b8803f00aa001c1578077046600ca00ec01d00b901b6037806d00e213f41a38eae80e3020c33c806d107a12fc03840838cf201b401f805500de076c8f18eaf09fa13fc44f407182ca01ba036c0010d06245a035c05f1ce500e6036803900d619f4043406b80d619e401c806d80021a2c48b8685000d008611b867f12fe006444e84ff068a3aba00ec02100da080c00e806b04f21f7c3f088310986447c3ac86bd0032224423b8eb522a604844b784ff02b2160439d819b0e261d3a010c02100322274854883a8043006403680210986447c0b2876100321c1c8e3823080db1154036823704e601ac261809504f2063c00c928f046101ae33f805d800e00e6000891c8043078c3ff4007800e0076000891a800f00740038021007209cc13c82050986429c83d826900da13cc0f4818e80730084003801d0406191c22a80390fc21f7c41884c3223e1d643aa878d0e4e4aa40e0820f1aa225dc2c0857d0ce6183476385b70d961c6c7e190b312ea11641d286051a7900e600e805c8043001c00e802100710186000890e8043008422a8203007e0154906805d12ee01dc119405d88aa080c1b4837902ca1e3c22b80610dfa192430d8082804300fc02a8279258a01dc1198268800f007401c802100de00fc02a8309011604fc101845500d6021491d8ec70a8a1d643ab875b0cde1d143b486b30efe17a403880992556035c057805d000e01a414b86a102660004348890b122640ac758407180e206dc1988652811700fc02a84af02ad021601f805500d6001404485bd121a0b7c485406b800a04c46cc840300ba01ac2578206804300fc02a806f08aa008488f92c31aa61d643ab875b0dda1da43bf8d331226242c09e82fd05c60bda040c001103500760a6801d0c8e088a00ec07b0072115400e852101f2206c5c8833d06ae044a01cc039113a02041018085011a146c27e84bd0eae1da43ac878d0cc608c2040c085046211543da8203011a1d543ad87270e961acc3bf809109fa11ec2de804108b2224c1408ef321662d5401180810115024622a85e703563172046c23108aa00fc02a911f091a1ffc0f28894810b224411883af08aa12f48f840838bb602da01cc08d0072020c13c8247010a01b2041c039011a49644bf84550fc214043ef82030c8e0d4c72b8e4102b6020c2dd863902ee0e744ba845907e618146a04039811a024475b891b0406140422a835302b618e472085bb1cae448401c87db0fba05dc020839d08b225c201cc03f00aa3adc101850108aa0d4c0ad86391c8216ec7d58e570a42005401c87c30f8224540bb839d122211641f98f83085102462808203046e395c139803f00aa07940488268811b053428084551bc61d5c3b483530a02390432885df0cda00743ce891a810709e4041897880db1154036403f847e00fa043c001122d01b6228826c807f000401f8055048601b448d8001010e01343458349122e010422c8911097a1022043c20303f607d448b8ac91035) (ReplayFast.packedGroup 6 0x34916867d06ce0aa403d8f831916012c09f823f002200dc03e8c971dc605c41938c948023001c269800d800e006c92e800700f6003403b82491f06004402880228023006c003800d00ee092409f823f00223aac017400d800e006c006817100f6038200dc01b24aa001c000801b061e133418184af009a01ec010805d0061008600d800700f605a419d813f047e0004187800900860eec257844d12aa0c0c0268015014202e401a820f021a0a8c024401b895e0004003807b00ca043405c855d1911003603b800780364954003801b001a06cc2cf82bf0982034200dc00d003600a415f8007006e06cc26080208053003400d86830601008618080330299006e003800d006e06cc0108ee30635001e006803f0036001c180401b895e003401481b2801b006c92a801b009609247c1800d00a6008e7718cd918522ddc4da807d1f022bac654802b033a3ae2006cf83001a008c01e402d82162f2a011c01b136a01f42a9802306260ba47c1800d0096092411f802d001e415c022848f183e2b6c0238f67211e404a016c9b500fa154c000804d194230945e58b2d005a06741c640239f06012c00d8249136a08fc01180531dc6336403e8f811952186403e80790e1a1db4703856f1851008e7c1800d004600f66528bcf091e3332011c6191f06012c00d8249136a01f411f85530046003c82b8045091e013a011c01b1f060924006823f1942309403a8bca801b006c011800d0cfa4032006c0230036024c19d83bb089a00341898ab52439008e004800e801b12bc00d8001060a132c268906d0216003200dc23f003600f402b80370256093417580210045006e000804d003600dc1bf8c051f0631dc6448ee304c60084248805e8037016c00d86051911006e2578001009a06942688c050035017e23083e31051016e00c80ba80af0b4408e402380fa31dc60d85570d45005e17f8309041a005c09f8eab0045013e56d819f183d01265588bc3158e2f12013c1c5004d01165d6804b15622f3c59d8bc307863ae2021c3c70675008e729802f04820042002c28b000900461458022800f0044003403f85160a9a01dcf3f000d00e67998006805f0a74003401b80360192010c02104c500a60858064804f090400ec02f007e00e427e801d004e00a401780010172010c0dd80a71bc61d543938455011203fc0049069119e00ec46384bf22f900ee0538f53244a0e6c85988cc8073010c01c401d8086007401cc00111ad00760178043004e029c00088d10b9a44840538de30eae1da43ac873d0dda1af422a8197039645bc082801c805f1a2c014c0290d0600e2014c02f056e009c01480a7248e1c1439687010f1a0b1401c803b09822de4886887110da11748a888a710dd00ee15b80270052474c15b80270052029c92387050e5a0b1401c804303221304263845d022223bc45391508073090c0218027007200fc01481fd014e0de4382875d009100e6121804300723954013803b089a12fc8f880288077010422a80a68073029c01c8455007d00e6014802703fa0ddc3808745032e010c0228f7705e600e403980df037a0fcc478839b1e1223e201cc0a700520d940318f770f7a1efc0fe83770e061dfc382872d06d2000402788e900760e2c3d28e730ba63f542dd805f0ada00e201dc03b014d011602180272572204c30c80a7005207f41bb87030efe037c02289030f7e1ef403588e8808b07f41bb87050eba4a5a021c67d0cfe006433c8319063e009c33f80290256029c021814502c9010e00c840a807f0004468402780022032011c02700020a9c03780230cfa006405c803f0052234422a8d5c807f008c33c8023004e00fc02282a7000219f4257874d0086010458b82a70766088432c9226808b0a9c000867d095e1d3400c8045035e3b8c0ae8c88808b19f40d5804380ee11341638a8f140a0a341d2821c807f009c0378001004619f400a805b003202e40508007054e00fc18180d1099a015449f896324a2254201fc0b1006a11540b2804312aa1f2c3e484ff007d00d602b893e8047009c03782a70002001c02280350045015622a805524750176100816500af258c4d98924806b01dc11981db245a00d44a2896512d6255c25b8164806b08cc018834700ad00c601a84550061015e119922d06e61c04356878d12c6077c4a84031806a080c18b4023804e011403b806f054e000400380b9162a0454154836700ae01743e587c9004600c449f405d800e009c03785d5054e3b6437e86e100ba005402d85bb0ea6011c9468f83191501762ea84d30ea600dc1128f831929015e0138367055200040228077000e01bc2ea82a7128a0dcc37e86e10ea6089402b84d3006e325423085152455015e013806f000225144b28c591d5d01563ae81ce808b01bc1538001000e00a410088d711ce1ce435688d1245a0d9c018ca87192d009e003868b0062029c00088d10f721eec34282b70cfe009c46b40318cfe00163458007000a01bc3428001105220bc3d787b1105a009e27e85d5056249e401f90b680470ac428080270682008a013c455056202c41b785011dae008c1ae82bb0eaa05ec04f809b018638fa002c68500de1a2c0138001000a00c405c4005800a0222018c1e506121d34086806480471754058927906ba42dc6f185b700461d543708291051e011c70286a700d1)) (q (ReplayFast.packedGroup 4 0x14001800b08aa0e9c00c80b924761d6435e808f0082080c17e8009047e04140a583bb02aa2f146de8bae8017001c0008025000b01bc00380010042000c002845500aa00e42e58c16800b000400f4003800e000403780150016008c047830b05fa01f4013820308aa00140258f8324aa055401d83e107360034416881d1046174c05990b321921cac3248002801b0004047800d1dc6465c668400d801a130c016400d800201bc22a8203129a174c059816d21910016003800100460c2c04782fd004e191c11f804b24aa055400284bf0019009e00380010046009617e830b0cd5008e000800b00421762005c6470012002c04783388017001c0378009095e08fc00a804b1f06008c01c80270406115429687590f1a002c01280cb0a0e37045c283d317050096037800904c6002c0128027002a01f402b804118ee16ec64283950e1a0eec3b6838918f242ec8124027800e00044148263020a02e43428b9106ae17ea011c00100de3e0c02584af002a0ac42ea805500ae009c11287530dc61e3401089631f2e0dfc1dd838880431a14003401f800e19fc4b2401b80ce004a008c48516b10036026923b0eaa1c9c3ac87450286085422a817f070a1f548598f310f9a007c3e74007800e090c78290e1001d001e003807b001a015c92e400d800e) (ReplayFast.packedGroup 3 0x10d16001a000c00521c2001c0008009000600140258deb24aa005a004c0030c460016003800300020c2403d80111911000e003867f0012000403d9055001d0006000806f0006090c6d6801d0042001418a800b0316019c414882d08aa161c020801308b21b744118f53016606b2005c00100de000c010801d1b5a090c257818b00ce20a422a8012800b01bc00080030042007412180150c46015c09584af180a006a001c06f000e00040058455001a00840018005011e0e9c00c869d05f500160008021232e0012005c0010042465c005400d80020084257800b00b201bc0038001095e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26123 : (runProg 6 (evenMask 217) (s26123,get4 s26123 0) p26123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h26 h28 h42 h58 h82 h86 h88 h90 h100 h102 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26123 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4908,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 (R u8 Z766 8) 15),Z5833,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R u102 Z1952 102),Z7156,(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R Z3012 u106 106)⟩,⟨⟨(R u1 Z201 1),(R Z5077 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1090,(R Z6671 u58 58),Z1090,Z1090⟩,⟨(R u42 Z2138 42),(R (R Z7507 u28 28) u88 88),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u42 Z463 42),Z5308,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1427,(R Z6827 u28 28),Z1427,Z1427⟩,⟨Z2364,(R (R Z7672 u28 28) u58 58),Z2364,Z2364⟩,Z3616⟩,⟨⟨(R u15 Z631 15),Z5463,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z6978 u28 28),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,Z2658,Z3830⟩⟩,⟨⟨⟨Z35,(R Z4941 u86 86),Z35,Z35⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5959,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1969 102),(R Z7313 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u8 Z261 8),Z5127,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1184,Z6721,Z1184,Z1184⟩,⟨Z2214,(R Z7526 u88 88),Z2214,Z2214⟩,Z3351⟩,⟨⟨(R u15 Z513 15),(R Z5346 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,Z6867,Z1478,Z1478⟩,⟨Z2454,(R Z7726 u58 58),Z2454,Z2454⟩,Z3665⟩,⟨⟨Z695,Z5505,Z695,Z695⟩,⟨(R Z1788 u36 36),Z7020,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2695,Z3876⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4988,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z976,Z6135,Z976,Z976⟩,⟨Z2016,(R Z7391 u58 58),Z2016,Z2016⟩,(R u63 Z3136 63)⟩,⟨⟨(R Z349 u72 72),Z5189,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1200,(R Z6765 u88 88),Z1200,Z1200⟩,⟨(R u42 Z2258 42),(R Z7552 u88 88),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3439⟩,⟨⟨Z567,(R Z5370 u86 86),Z567,Z567⟩,⟨Z1510,Z6891,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z7802 u58 58),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3716⟩,⟨⟨Z717,Z5661,Z717,Z717⟩,⟨(R u100 Z1852 100),(R Z7084 u88 88),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R Z2776 u38 38),(R Z4253 u86 86)⟩⟩,⟨⟨⟨(R u8 Z147 8),Z5046,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1038,(R (R Z6491 u28 28) u58 58),Z1038,Z1038⟩,⟨(R u102 (R u100 Z2067 100) 102),Z7441,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,(R u128 Z3219 128)⟩,⟨⟨(R u1 Z414 1),Z5264,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),(R Z6800 u88 88),(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩,⟨Z2319,(R Z7617 u58 58),Z2319,Z2319⟩,Z3536⟩,⟨⟨Z605,(R Z5412 u86 86),Z605,Z605⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6946 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z7845 u58 58),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3764⟩,⟨⟨(R u15 Z739 15),Z5740,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1868 100),(R Z7112 u28 28),(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2875,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4918,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z5853,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),Z7164,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨(R u65 Z225 65),(R Z5084 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1097 u18 18),Z6691,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u42 Z2145 42),(R (R (R Z7511 u28 28) u58 58) u88 88),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u42 Z474 42),Z5312,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1437,Z6833,Z1437,Z1437⟩,⟨Z2378,(R (R Z7681 u28 28) u58 58),Z2378,Z2378⟩,Z3620⟩,⟨⟨(R u79 Z647 79),Z5486,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2668 u36 36),Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4948 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,Z6063,Z940,Z940⟩,⟨(R u102 Z1973 102),(R (R Z7319 u58 58) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u128 Z3109 128)⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z5140,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u8 Z1188 8),Z6728,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z7530 u58 58) u88 88),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3359⟩,⟨⟨(R u15 Z525 15),(R Z5350 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1495 u95 95) u125 125),Z6874,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2477 u64 64),Z7733,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3682⟩,⟨⟨Z703,Z5600,Z703,Z703⟩,⟨(R u100 Z1799 100),(R Z7033 u58 58),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u49 Z2707 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5007,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z998 82),Z6151,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z7400 u88 88),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,Z3185⟩,⟨⟨(R u8 Z364 8),(R Z5196 u86 86),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u26 Z1236 26),Z6773,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2275,(R (R Z7556 u58 58) u88 88),Z2275,Z2275⟩,Z3460⟩,⟨⟨Z587,(R Z5393 u86 86),Z587,Z587⟩,⟨Z1514,Z6917,Z1514,Z1514⟩,⟨(R u113 Z2531 113),Z7824,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3725⟩,⟨⟨Z721,Z5693,Z721,Z721⟩,⟨(R u100 Z1856 100),(R Z7089 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u102 Z2791 102),(R Z4269 u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5055,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1063,Z6575,Z1063,Z1063⟩,⟨(R u42 Z2090 42),(R Z7490 u88 88),(R u42 Z2090 42),(R u42 Z2090 42)⟩,Z3223⟩,⟨⟨(R u1 Z426 1),Z5288,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z6804 u88 88),Z1341,Z1341⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z7640 u28 28),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3563⟩,⟨⟨Z611,(R Z5416 u86 86),Z611,Z611⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6950 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7852 u58 58),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3774⟩,⟨⟨(R u79 Z744 79),Z5744,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1886,(R Z7116 u28 28),Z1886,Z1886⟩,(R Z2885 u64 64),Z4365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4931,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u72 72),Z5858,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u102 Z1961 102),Z7170,(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u65 Z233 65),Z5091,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R Z6707 u58 58),Z1154,Z1154⟩,⟨(R u42 Z2154 42),(R Z7517 u88 88),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3318⟩,⟨⟨Z496,(R Z5319 u86 86),Z496,Z496⟩,⟨(R Z1442 u90 90),(R Z6838 u58 58),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u102 Z2388 102),(R (R Z7687 u28 28) u58 58),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3639⟩,⟨⟨(R u79 Z658 79),Z5496,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6990,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u100 Z2681 100),Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4955,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z950,Z6079,Z950,Z950⟩,⟨Z1977,Z7351,Z1977,Z1977⟩,Z3113⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z5145,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u8 Z1192 8),(R Z6734 u88 88),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u42 Z2243 42),(R Z7544 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3380⟩,⟨⟨(R u79 Z544 79),(R Z5359 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1500,(R Z6880 u58 58),Z1500,Z1500⟩,⟨(R u128 Z2492 128),Z7760,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3689⟩,⟨⟨Z708,Z5628,Z708,Z708⟩,⟨Z1817,(R Z7056 u28 28),Z1817,Z1817⟩,(R u113 Z2733 113),(R Z4059 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5011,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R Z6167 u58 58),Z1005,Z1005⟩,⟨(R u8 Z2039 8),(R (R Z7410 u58 58) u88 88),(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R (R Z3200 u58 58) u64 64)⟩,⟨⟨(R u8 Z372 8),(R Z5204 u86 86),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1274,(R Z6781 u28 28),Z1274,Z1274⟩,⟨(R u100 Z2285 100),(R (R Z7560 u58 58) u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3500⟩,⟨⟨(R Z591 u28 28),(R Z5404 u86 86),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u26 Z1518 26),Z6930,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2541,(R Z7831 u58 58),Z2541,Z2541⟩,Z3741⟩,⟨⟨(R u15 Z727 15),Z5726,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1860 100),(R Z7093 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u63 Z2811 63),(R Z4295 u86 86)⟩⟩,⟨⟨⟨Z181,Z5067,Z181,Z181⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6627 u58 58),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2122,(R Z7499 u88 88),Z2122,Z2122⟩,(R u63 Z3239 63)⟩,⟨⟨(R u65 Z441 65),Z5299,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z6819 u28 28),Z1370,Z1370⟩,⟨(R u42 Z2349 42),(R Z7647 u28 28),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3575⟩,⟨⟨Z615,Z5446,Z615,Z615⟩,⟨Z1606,(R Z6955 u88 88),Z1606,Z1606⟩,(R u49 Z2610 49),Z3799⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5748,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1896 u38 38),Z7125,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2930 49),Z4545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4936,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z906 82),Z5864,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1965 102),Z7305,(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z3071⟩,⟨⟨Z247,Z5098,Z247,Z247⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z6716,(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2189,(R Z7522 u88 88),Z2189,Z2189⟩,Z3325⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5324 u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1446 u90 90),(R Z6847 u58 58),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7715,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3645⟩,⟨⟨Z688,Z5501,Z688,Z688⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z7000 u58 58),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u100 Z2689 100),Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4963,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z966 u81 81),Z6095,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2001,(R Z7382 u58 58),Z2001,Z2001⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z341 79),Z5169,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u8 Z1196 8),Z6744,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2249,(R Z7548 u88 88),Z2249,Z2249⟩,Z3432⟩,⟨⟨(R u79 Z555 79),(R Z5365 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1505 26),Z6885,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2514 49),(R Z7767 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3707⟩,⟨⟨Z713,Z5657,Z713,Z713⟩,⟨(R u100 Z1848 100),(R Z7067 u58 58),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2757,(R Z4189 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5042,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1012 82),(R (R Z6399 u58 58) u88 88),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z7430 u28 28),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,(R u128 Z3215 128)⟩,⟨⟨(R u8 Z377 8),Z5211,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6795 u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2295,(R (R Z7565 u58 58) u88 88),Z2295,Z2295⟩,Z3517⟩,⟨⟨Z599,(R Z5408 u86 86),Z599,Z599⟩,⟨Z1530,Z6935,Z1530,Z1530⟩,⟨(R u113 Z2568 113),(R Z7841 u58 58),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3760⟩,⟨⟨(R u15 Z732 15),Z5730,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1864 100),(R Z7108 u28 28),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2859,(R Z4311 u86 86)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5072,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1080,Z6643,Z1080,Z1080⟩,⟨(R Z2133 u106 106),(R (R Z7503 u28 28) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u65 Z450 65),Z5303,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z6823 u28 28),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u42 Z2355 42),(R Z7662 u28 28),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3596⟩,⟨⟨(R u15 Z619 15),Z5459,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6971 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨⟨(R u15 Z762 15),Z5752,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),Z7135,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2958 113),Z4636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4910,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 (R u8 Z767 8) 15),Z5834,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R u102 Z1953 102),(R Z7157 u58 58),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R Z3013 u90 90)⟩,⟨⟨(R u1 Z211 1),(R Z5080 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1091,Z6675,Z1091,Z1091⟩,⟨(R u42 Z2140 42),(R (R Z7508 u28 28) u88 88),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u26 Z465 26),Z5309,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1428,(R (R Z6828 u28 28) u58 58),Z1428,Z1428⟩,⟨(R u42 Z2367 42),(R (R Z7677 u28 28) u58 58),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3617⟩,⟨⟨(R u15 Z634 15),Z5483,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6979 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2660,Z3831⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4944 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z6027 u58 58),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1970 102),(R Z7314 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R (R Z3096 u28 28) u64 64)⟩,⟨⟨(R Z272 u38 38),Z5134,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u8 Z1185 8),Z6724,(R u8 Z1185 8),(R u8 Z1185 8)⟩,⟨Z2217,(R Z7527 u88 88),Z2217,Z2217⟩,Z3352⟩,⟨⟨(R u15 Z517 15),(R Z5347 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1479,(R Z6868 u58 58),Z1479,Z1479⟩,⟨Z2465,Z7727,Z2465,Z2465⟩,Z3668⟩,⟨⟨Z696,Z5506,Z696,Z696⟩,⟨(R Z1789 u36 36),(R Z7021 u58 58),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2700,Z3878⟩⟩,⟨⟨⟨Z88,Z4990,Z88,Z88⟩,⟨Z977,Z6139,Z977,Z977⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z7396 u58 58),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u8 Z354 8),Z5192,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1201 8),(R Z6767 u28 28),(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2261,(R Z7553 u88 88),Z2261,Z2261⟩,Z3452⟩,⟨⟨Z576,(R Z5371 u86 86),Z576,Z576⟩,⟨(R u26 Z1511 26),Z6897,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2527 113),(R Z7811 u58 58),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3718⟩,⟨⟨Z718,Z5662,Z718,Z718⟩,⟨(R u100 Z1853 100),(R Z7085 u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2778 u38 38),(R Z4255 u86 86)⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5047,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1046,Z6543,Z1046,Z1046⟩,⟨(R u102 (R u100 Z2068 100) 102),Z7442,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,Z3220⟩,⟨⟨(R u1 Z415 1),Z5265,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z6801 u88 88),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨Z2326,(R Z7631 u58 58),Z2326,Z2326⟩,Z3539⟩,⟨⟨Z607,(R Z5413 u86 86),Z607,Z607⟩,⟨(R Z1550 u86 86),(R (R Z6947 u28 28) u88 88),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7846,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3765⟩,⟨⟨(R u15 Z741 15),Z5741,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1869 100),(R Z7113 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2878,Z4353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4920,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),Z5854,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),Z7165,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨(R u65 Z226 65),(R Z5085 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z6695,Z1129,Z1129⟩,⟨(R u42 Z2147 42),(R Z7512 u88 88),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),(R Z5314 u86 86),(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,⟨Z1438,Z6834,Z1438,Z1438⟩,⟨(R u102 Z2382 102),(R (R Z7684 u28 28) u58 58),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3632⟩,⟨⟨(R u79 Z648 79),Z5487,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6985,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2670 u36 36),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4949 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z6067,Z941,Z941⟩,⟨(R u102 Z1974 102),(R Z7332 u28 28),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u128 Z3110 128)⟩,⟨⟨Z300,Z5142,Z300,Z300⟩,⟨Z1189,Z6729,Z1189,Z1189⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z7531 u88 88),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3372⟩,⟨⟨(R u15 Z531 15),(R Z5351 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1496 u95 95) u125 125),Z6875,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2478 u64 64),Z7751,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3684⟩,⟨⟨Z704,Z5604,Z704,Z704⟩,⟨(R u100 Z1800 100),Z7034,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u49 Z2717 49),Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5008,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z999 82),Z6155,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7401 u88 88),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,Z3197⟩,⟨⟨(R u8 Z365 8),(R Z5197 u86 86),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1251,Z6774,Z1251,Z1251⟩,⟨(R u100 Z2276 100),(R Z7557 u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3465⟩,⟨⟨(R Z588 u28 28),(R Z5394 u86 86),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1515,(R Z6918 u88 88),Z1515,Z1515⟩,⟨(R u113 Z2534 113),Z7825,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3733⟩,⟨⟨Z722,Z5697,Z722,Z722⟩,⟨(R u100 Z1857 100),(R Z7090 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u102 Z2793 102),(R Z4271 u86 86)⟩⟩,⟨⟨⟨Z175,(R Z5057 u86 86),Z175,Z175⟩,⟨(R (R Z1070 u81 81) u86 86),Z6587,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2099,(R Z7491 u88 88),Z2099,Z2099⟩,(R Z3228 u125 125)⟩,⟨⟨(R u65 Z434 65),Z5289,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1364 u28 28),(R (R Z6805 u58 58) u88 88),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7641 u28 28),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3564⟩,⟨⟨Z612,(R Z5417 u86 86),Z612,Z612⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6951 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2594,Z3793⟩,⟨⟨(R u79 Z747 79),Z5745,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),(R (R Z7117 u28 28) u58 58),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R Z2908 u88 88) u119 119),Z4521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4933,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5859,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1962 102),(R Z7171 u58 58),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u65 Z237 65),Z5094,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R Z6711 u58 58),Z1155,Z1155⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z7519 u88 88),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,Z3319⟩,⟨⟨(R Z506 u90 90),(R Z5321 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1443 u90 90),Z6841,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u102 Z2389 102),Z7694,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3641⟩,⟨⟨(R u79 Z659 79),Z5498,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z6991 u58 58),Z1712,Z1712⟩,(R u100 Z2683 100),Z3863⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4958,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z951,Z6083,Z951,Z951⟩,⟨Z1978,Z7359,Z1978,Z1978⟩,(R u128 Z3114 128)⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z5146,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1193,(R Z6736 u28 28),Z1193,Z1193⟩,⟨(R u42 Z2245 42),(R (R Z7545 u58 58) u88 88),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3395⟩,⟨⟨(R u79 Z545 79),(R Z5360 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1501 26),Z6881,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2493,Z7761,Z2493,Z2493⟩,Z3690⟩,⟨⟨Z709,Z5640,Z709,Z709⟩,⟨(R u100 Z1845 100),Z7057,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2745 113),Z4077⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R Z6361 u88 88),Z1006,Z1006⟩,⟨(R u8 Z2040 8),(R Z7423 u28 28),(R u8 Z2040 8),(R u8 Z2040 8)⟩,(R Z3201 u64 64)⟩,⟨⟨(R u8 Z374 8),(R Z5205 u86 86),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1280,Z6782,Z1280,Z1280⟩,⟨(R u100 Z2286 100),(R Z7562 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3501⟩,⟨⟨Z593,(R Z5405 u86 86),Z593,Z593⟩,⟨(R u26 Z1519 26),(R Z6931 u58 58),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2542 49),(R Z7832 u58 58),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3756⟩,⟨⟨(R u15 Z728 15),Z5727,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1861 100),(R (R Z7094 u58 58) u88 88),(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u63 Z2814 63),(R Z4303 u86 86)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5069,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1075 u81 81),Z6631,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2125,(R (R Z7500 u58 58) u88 88),Z2125,Z2125⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z446 65),Z5300,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z6820 u28 28),Z1381,Z1381⟩,⟨Z2351,(R (R Z7651 u28 28) u58 58),Z2351,Z2351⟩,Z3578⟩,⟨⟨Z616,Z5451,Z616,Z616⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6956 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u113 Z2623 113),Z3810⟩,⟨⟨(R u15 Z759 15),Z5749,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1899 102),Z7126,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u49 Z2932 49),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4937 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z5869,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1966 102),(R (R Z7308 u28 28) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z3079⟩,⟨⟨(R u8 Z249 8),Z5099,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z6717 u88 88),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2210,(R Z7523 u88 88),Z2210,Z2210⟩,Z3326⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5325 u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,Z6864,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7716,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3649⟩,⟨⟨Z692,Z5502,Z692,Z692⟩,⟨Z1765,Z7017,Z1765,Z1765⟩,(R u100 Z2690 100),Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4964,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u81 81),(R Z6099 u58 58),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2002,Z7385,Z2002,Z2002⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z343 79),Z5178,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1197,Z6745,Z1197,Z1197⟩,⟨Z2252,(R Z7549 u88 88),Z2252,Z2252⟩,Z3433⟩,⟨⟨(R u79 Z556 79),(R Z5367 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1506 26),(R Z6887 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2522 49),(R Z7768 u58 58),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3708⟩,⟨⟨Z714,Z5658,Z714,Z714⟩,⟨(R u100 Z1849 100),(R Z7070 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2764,(R Z4191 u86 86)⟩⟩,⟨⟨⟨Z139,Z5043,Z139,Z139⟩,⟨(R Z1021 u88 88),(R Z6447 u58 58),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z2058 102),(R Z7432 u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u128 Z3216 128)⟩,⟨⟨(R u8 Z378 8),Z5218,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6796 u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2316,(R (R Z7566 u58 58) u88 88),Z2316,Z2316⟩,Z3521⟩,⟨⟨Z601,(R Z5409 u86 86),Z601,Z601⟩,⟨Z1536,Z6936,Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R Z7842 u58 58),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3761⟩,⟨⟨(R u15 Z734 15),Z5731,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1865 100),(R Z7109 u28 28),(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2860,Z4321⟩⟩,⟨⟨⟨Z194,(R Z5073 u86 86),Z194,Z194⟩,⟨Z1084,Z6647,Z1084,Z1084⟩,⟨(R Z2134 u106 106),(R (R Z7504 u28 28) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u65 Z452 65),Z5304,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z6824 u28 28),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2358,(R Z7668 u28 28),Z2358,Z2358⟩,Z3613⟩,⟨⟨(R u15 Z621 15),Z5460,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1644,(R Z6972 u28 28),Z1644,Z1644⟩,Z2647,Z3826⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z5824,(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨(R u102 Z1906 102),(R Z7136 u58 58),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z2961 u123 123) u125 125),Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z768 15),Z5835,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1954 102),(R Z7162 u58 58),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨(R u1 Z213 1),(R Z5082 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1092,Z6679,Z1092,Z1092⟩,⟨(R u42 Z2141 42),(R (R Z7509 u28 28) u88 88),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u26 Z471 26),Z5310,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1429,Z6829,Z1429,Z1429⟩,⟨(R u102 Z2376 102),(R Z7679 u28 28),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3618⟩,⟨⟨(R u79 Z645 79),Z5484,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6980 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2662,Z3832⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4946 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z6031,Z917,Z917⟩,⟨(R u102 Z1971 102),(R Z7315 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u102 Z282 102),Z5136,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1186,Z6726,Z1186,Z1186⟩,⟨Z2219,(R Z7528 u88 88),Z2219,Z2219⟩,Z3353⟩,⟨⟨(R u15 Z518 15),(R Z5348 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1481,Z6871,Z1481,Z1481⟩,⟨(R Z2475 u64 64),Z7730,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3670⟩,⟨⟨Z697,Z5507,Z697,Z697⟩,⟨(R u100 Z1796 100),(R Z7026 u58 58),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u49 Z2705 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5004,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z980,Z6143,Z980,Z980⟩,⟨(R Z2025 u111 111),(R Z7397 u58 58),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u8 Z359 8),(R Z5193 u86 86),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1202 8),Z6768,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R Z2267 u36 36),(R Z7554 u88 88),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3456⟩,⟨⟨Z580,(R Z5372 u86 86),Z580,Z580⟩,⟨(R u26 Z1512 26),Z6898,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2528 113),(R Z7822 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3719⟩,⟨⟨Z719,Z5683,Z719,Z719⟩,⟨(R u100 Z1854 100),(R Z7086 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u102 Z2782 102),(R Z4265 u86 86)⟩⟩,⟨⟨⟨(R u8 Z153 8),Z5051,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨Z1048,Z6551,Z1048,Z1048⟩,⟨Z2083,Z7451,Z2083,Z2083⟩,Z3221⟩,⟨⟨(R u1 Z420 1),Z5266,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R u26 (R Z1313 u18 18) 26) u58 58),(R Z6802 u88 88),(R (R u26 (R Z1313 u18 18) 26) u58 58),(R (R u26 (R Z1313 u18 18) 26) u58 58)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7632 u58 58),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3542⟩,⟨⟨Z608,(R Z5414 u86 86),Z608,Z608⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6948 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),(R Z7848 u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3767⟩,⟨⟨(R u79 Z742 79),Z5742,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1870 100),(R Z7114 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R Z2883 u64 64),Z4361⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4921 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z5855,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1958 102),(R Z7166 u58 58),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u65 Z227 65),(R Z5086 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,(R Z6699 u58 58),Z1130,Z1130⟩,⟨(R u42 Z2149 42),(R Z7515 u88 88),(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u128 Z3316 128)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z5315 u86 86),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1439,Z6836,Z1439,Z1439⟩,⟨(R u102 Z2383 102),(R Z7685 u28 28),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3633⟩,⟨⟨(R u79 Z656 79),Z5494,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6988,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2671 u36 36),Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4950 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z948,Z6071,Z948,Z948⟩,⟨(R u102 Z1975 102),(R Z7338 u28 28),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z3111⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z5143,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u8 Z1190 8),(R Z6730 u58 58),(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R (R Z2241 u111 111) u123 123),(R (R Z7538 u58 58) u88 88),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3373⟩,⟨⟨(R u79 Z539 79),(R Z5352 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z6876,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R Z2479 u64 64),Z7752,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3686⟩,⟨⟨Z705,Z5605,Z705,Z705⟩,⟨Z1808,(R Z7035 u58 58),Z1808,Z1808⟩,(R u49 Z2719 49),Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5009,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1000 82),Z6159,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2030,(R Z7406 u88 88),Z2030,Z2030⟩,(R (R Z3198 u58 58) u64 64)⟩,⟨⟨(R u8 Z366 8),(R Z5200 u86 86),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1254,(R Z6778 u58 58),Z1254,Z1254⟩,⟨(R u100 Z2277 100),(R Z7558 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3467⟩,⟨⟨(R Z589 u28 28),(R Z5395 u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1516,Z6921,Z1516,Z1516⟩,⟨(R u113 Z2537 113),(R Z7826 u58 58),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3735⟩,⟨⟨Z723,Z5704,Z723,Z723⟩,⟨(R u100 Z1858 100),(R Z7091 u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u102 Z2796 102),(R Z4283 u86 86)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5060,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z6599 u58 58),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2109,(R Z7494 u88 88),Z2109,Z2109⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z437 65),Z5290,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1366 u28 28),(R Z6817 u58 58),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z7642 u28 28) u58 58),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3566⟩,⟨⟨Z613,Z5439,Z613,Z613⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6952 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2597 49),Z3794⟩,⟨⟨(R u79 Z748 79),Z5746,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z7118,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2912,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5860,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1963 102),(R Z7172 u58 58),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u65 Z239 65),Z5096,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z6713,Z1167,Z1167⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z7520 u88 88),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,Z3320⟩,⟨⟨(R Z507 u106 106),(R Z5322 u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1444 u90 90),Z6845,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u102 Z2394 102),Z7695,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3642⟩,⟨⟨(R u79 Z660 79),Z5499,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6994,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u100 Z2685 100),Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4961,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,Z6087,Z952,Z952⟩,⟨Z1989,(R Z7361 u58 58),Z1989,Z1989⟩,(R u128 Z3116 128)⟩,⟨⟨(R u15 Z320 15),Z5147,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u8 Z1194 8),Z6737,(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u42 Z2246 42),(R Z7546 u88 88),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3397⟩,⟨⟨(R u79 Z550 79),(R Z5361 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1503,(R Z6882 u58 58),Z1503,Z1503⟩,⟨(R u128 Z2497 128),(R Z7762 u58 58),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3697⟩,⟨⟨Z710,Z5650,Z710,Z710⟩,⟨(R u100 Z1846 100),Z7065,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2753,Z4129⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5033,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1010 82),(R Z6393 u88 88),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u8 Z2050 8),(R Z7424 u28 28),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R (R Z3203 u58 58) u64 64)⟩,⟨⟨(R u8 Z375 8),(R Z5206 u86 86),(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6791,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u100 Z2288 100),(R (R Z7563 u58 58) u88 88),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3505⟩,⟨⟨Z594,(R Z5406 u86 86),Z594,Z594⟩,⟨Z1520,(R Z6932 u88 88),Z1520,Z1520⟩,⟨(R u49 Z2544 49),(R Z7836 u58 58),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3758⟩,⟨⟨(R u15 Z730 15),Z5728,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1862 100),(R Z7106 u58 58),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u63 Z2815 63),(R Z4307 u86 86)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5070,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1078,Z6635,Z1078,Z1078⟩,⟨(R Z2130 u106 106),(R (R Z7501 u28 28) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z447 65),Z5301,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z6821 u28 28),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z2352,(R Z7655 u28 28),Z2352,Z2352⟩,Z3589⟩,⟨⟨Z617,Z5456,Z617,Z617⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6957 u88 88),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u113 Z2624 113),Z3811⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z5750,(R u15 (R u8 Z760 8) 15),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u102 Z1900 102),(R Z7127 u58 58),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2946 113),Z4549⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4939 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z5870,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1967 102),(R Z7309 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u8 Z250 8),Z5100,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z6719 u28 28),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2211,(R Z7524 u88 88),Z2211,Z2211⟩,Z3327⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5326 u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1467,Z6865,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7717 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3661⟩,⟨⟨Z693,Z5503,Z693,Z693⟩,⟨(R Z1786 u36 36),Z7018,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u100 Z2692 100),Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4965,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z969 u81 81),(R Z6123 u28 28),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2004,(R Z7387 u58 58),Z2004,Z2004⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z344 79),Z5179,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u8 Z1198 8),Z6746,(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R u42 Z2254 42),(R Z7550 u88 88),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3434⟩,⟨⟨(R u79 Z557 79),(R Z5368 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1507 26),(R Z6889 u28 28),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2524 49),(R Z7781 u58 58),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3710⟩,⟨⟨Z715,Z5659,Z715,Z715⟩,⟨(R u100 Z1850 100),Z7071,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2768,Z4237⟩⟩,⟨⟨⟨Z141,Z5044,Z141,Z141⟩,⟨Z1023,(R Z6475 u28 28),Z1023,Z1023⟩,⟨(R u100 Z2061 100),(R (R Z7433 u28 28) u58 58),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u128 Z3217 128)⟩,⟨⟨(R u8 Z379 8),Z5219,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u26 Z1294 26),(R Z6797 u88 88),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2317,(R (R Z7577 u28 28) u58 58),Z2317,Z2317⟩,Z3524⟩,⟨⟨Z603,(R Z5410 u86 86),Z603,Z603⟩,⟨Z1542,Z6943,Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z7843,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3762⟩,⟨⟨(R u15 Z735 15),Z5738,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1866 100),(R Z7110 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2871,Z4323⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5075 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1085,(R Z6651 u58 58),Z1085,Z1085⟩,⟨Z2135,(R (R Z7505 u28 28) u88 88),Z2135,Z2135⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z455,Z5305,Z455,Z455⟩,⟨Z1425,(R Z6825 u28 28),Z1425,Z1425⟩,⟨(R u42 Z2360 42),(R Z7670 u28 28),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3614⟩,⟨⟨(R u15 Z622 15),Z5461,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u128 Z1645 128),(R Z6975 u28 28),(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2652,Z3828⟩,⟨⟨(R u15 Z764 15),Z5828,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,Z7154,Z1923,Z1923⟩,Z2992,(R Z4905 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4917,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z785 79),Z5836,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1955 102),Z7163,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨(R u65 Z221 65),(R Z5083 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R Z6687 u58 58),Z1096,Z1096⟩,⟨(R u42 Z2143 42),(R (R Z7510 u28 28) u88 88),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u42 Z472 42),Z5311,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1430,Z6832,Z1430,Z1430⟩,⟨Z2377,(R Z7680 u28 28),Z2377,Z2377⟩,Z3619⟩,⟨⟨(R u79 Z646 79),Z5485,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6981 u28 28) u58 58),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2665,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4947 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z6047 u88 88),Z922,Z922⟩,⟨(R u102 Z1972 102),(R Z7318 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u128 Z3108 128)⟩,⟨⟨(R u102 Z291 102),Z5137,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1187,Z6727,Z1187,Z1187⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7529 u88 88),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3357⟩,⟨⟨(R u15 Z519 15),(R Z5349 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u95 95),(R Z6873 u58 58),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2476,(R Z7732 u58 58),Z2476,Z2476⟩,Z3680⟩,⟨⟨Z702,Z5508,Z702,Z702⟩,⟨(R u100 Z1798 100),(R Z7030 u58 58),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u49 Z2706 49),Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5006,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z6147,Z989,Z989⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z7399 u28 28) u88 88),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,Z3177⟩,⟨⟨(R u8 Z360 8),(R Z5195 u86 86),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1235,Z6769,Z1235,Z1235⟩,⟨(R u100 Z2273 100),(R Z7555 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3458⟩,⟨⟨(R Z586 u28 28),(R Z5392 u86 86),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u26 Z1513 26),(R Z6900 u58 58),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2530 113),Z7823,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3722⟩,⟨⟨Z720,Z5684,Z720,Z720⟩,⟨(R u100 Z1855 100),(R Z7088 u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u102 Z2787 102),(R Z4267 u86 86)⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5052,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1049,(R Z6567 u58 58),Z1049,Z1049⟩,⟨(R u42 Z2084 42),Z7486,(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3222⟩,⟨⟨(R u1 Z423 1),Z5267,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),(R Z6803 u88 88),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58)⟩,⟨(R Z2343 u111 111),(R Z7633 u28 28),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3553⟩,⟨⟨Z610,(R Z5415 u86 86),Z610,Z610⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6949 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7850 u58 58),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3773⟩,⟨⟨(R u79 Z743 79),Z5743,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R Z7115 u28 28),Z1871,Z1871⟩,(R Z2884 u64 64),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4929,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z5856,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1960 102),(R Z7169 u58 58),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u65 Z232 65),(R Z5087 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,Z6703,Z1153,Z1153⟩,⟨(R u42 Z2151 42),(R Z7516 u88 88),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3317⟩,⟨⟨Z486,(R Z5316 u86 86),Z486,Z486⟩,⟨Z1440,Z6837,Z1440,Z1440⟩,⟨Z2384,(R (R Z7686 u28 28) u58 58),Z2384,Z2384⟩,Z3635⟩,⟨⟨(R u79 Z657 79),Z5495,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6989,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u100 Z2679 100),Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4951 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z949,Z6075,Z949,Z949⟩,⟨(R u102 Z1976 102),(R Z7340 u28 28),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z3112⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z5144,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1191,Z6732,Z1191,Z1191⟩,⟨Z2242,(R Z7543 u88 88),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u79 Z543 79),(R Z5357 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6877 u58 58),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2491,(R Z7758 u58 58),Z2491,Z2491⟩,Z3688⟩,⟨⟨Z707,Z5606,Z707,Z707⟩,⟨Z1809,(R Z7054 u88 88),Z1809,Z1809⟩,(R u113 Z2732 113),(R Z4057 u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5010,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,Z6163,Z1004,Z1004⟩,⟨Z2038,(R Z7409 u88 88),Z2038,Z2038⟩,(R (R Z3199 u58 58) u64 64)⟩,⟨⟨(R u8 Z369 8),(R Z5202 u86 86),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1261,(R Z6779 u88 88),Z1261,Z1261⟩,⟨Z2278,(R Z7559 u88 88),Z2278,Z2278⟩,Z3498⟩,⟨⟨(R Z590 u28 28),(R Z5396 u86 86),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u26 Z1517 26),Z6925,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7829 u58 58),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3739⟩,⟨⟨(R u15 Z726 15),Z5707,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1859 100),(R Z7092 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R Z2801 u86 86),(R Z4291 u86 86)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z5065,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6603,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2121,(R Z7496 u88 88),Z2121,Z2121⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z440 65),Z5291,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R Z6818 u28 28),Z1369,Z1369⟩,⟨Z2348,(R Z7645 u28 28),Z2348,Z2348⟩,Z3572⟩,⟨⟨Z614,Z5440,Z614,Z614⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6954 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2598 49),Z3795⟩,⟨⟨(R u79 Z751 79),Z5747,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),Z7121,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2927 49),Z4529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4935,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5863,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1964 102),Z7296,(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u63 Z3037 63)⟩,⟨⟨Z244,Z5097,Z244,Z244⟩,⟨(R (R Z1176 u88 88) u95 95),Z6715,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R Z7521 u58 58) u88 88),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,Z3321⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5323 u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1445,Z6846,Z1445,Z1445⟩,⟨(R Z2397 u106 106),(R Z7696 u58 58),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3644⟩,⟨⟨Z671,Z5500,Z671,Z671⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6999,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u100 Z2687 100),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4962,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z6091,Z960,Z960⟩,⟨Z1990,Z7365,Z1990,Z1990⟩,(R Z3121 u123 123)⟩,⟨⟨(R u79 Z340 79),Z5168,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1195,Z6743,Z1195,Z1195⟩,⟨Z2248,(R Z7547 u88 88),Z2248,Z2248⟩,Z3399⟩,⟨⟨(R u79 Z551 79),(R Z5362 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z6883 u58 58),Z1504,Z1504⟩,⟨(R Z2502 u111 111),(R Z7765 u58 58),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3704⟩,⟨⟨Z711,Z5655,Z711,Z711⟩,⟨(R u100 Z1847 100),Z7066,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2755,Z4145⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5035,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u82 Z1011 82),(R Z6395 u88 88),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7429 u28 28),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u128 Z3214 128)⟩,⟨⟨(R u8 Z376 8),(R Z5207 u86 86),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6794 u28 28) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2291 u106 106),(R Z7564 u88 88),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3506⟩,⟨⟨Z595,(R Z5407 u86 86),Z595,Z595⟩,⟨Z1529,(R Z6934 u28 28),Z1529,Z1529⟩,⟨(R u49 Z2547 49),(R Z7839 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3759⟩,⟨⟨(R u15 Z731 15),Z5729,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1863 100),(R Z7107 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u63 Z2826 63),(R Z4309 u86 86)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5071,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1079,Z6639,Z1079,Z1079⟩,⟨(R Z2131 u106 106),(R (R Z7502 u28 28) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨(R u65 Z449 65),Z5302,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z6822 u28 28),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u42 Z2354 42),(R (R Z7659 u28 28) u58 58),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3593⟩,⟨⟨Z618,Z5458,Z618,Z618⟩,⟨(R Z1630 u64 64),(R (R Z6958 u58 58) u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u113 Z2636 113),Z3813⟩,⟨⟨(R u15 Z761 15),Z5751,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),Z7132,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2947 113),Z4551⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4940 u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5955,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1968 102),(R Z7310 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u8 Z258 8),Z5101,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1183,Z6720,Z1183,Z1183⟩,⟨Z2212,(R Z7525 u88 88),Z2212,Z2212⟩,Z3328⟩,⟨⟨Z512,(R Z5341 u86 86),Z512,Z512⟩,⟨Z1470,Z6866,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7722 u58 58),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3663⟩,⟨⟨Z694,Z5504,Z694,Z694⟩,⟨(R Z1787 u36 36),Z7019,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u100 Z2693 100),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4980,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z6131,Z970,Z970⟩,⟨Z2007,Z7389,Z2007,Z2007⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z346 79),Z5187,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u8 Z1199 8),(R Z6747 u58 58),(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R u42 Z2255 42),(R (R Z7551 u58 58) u88 88),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3437⟩,⟨⟨Z565,(R Z5369 u86 86),Z565,Z565⟩,⟨Z1509,Z6890,Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z7788,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3715⟩,⟨⟨Z716,Z5660,Z716,Z716⟩,⟨(R u100 Z1851 100),(R (R Z7083 u28 28) u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2774 u38 38),Z4239⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5045,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1037,(R Z6479 u28 28),Z1037,Z1037⟩,⟨(R u100 Z2062 100),Z7434,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u128 Z3218 128)⟩,⟨⟨(R u1 Z408 1),Z5255,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),(R Z6798 u88 88),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58)⟩,⟨Z2318,(R Z7596 u58 58),Z2318,Z2318⟩,Z3528⟩,⟨⟨Z604,(R Z5411 u86 86),Z604,Z604⟩,⟨(R (R Z1547 u86 86) u90 90),Z6944,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7844,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3763⟩,⟨⟨(R u15 Z737 15),Z5739,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1867 100),(R Z7111 u28 28),(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2872,Z4325⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5076 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,Z6659,Z1086,Z1086⟩,⟨(R u42 Z2137 42),(R (R Z7506 u28 28) u88 88),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z459,Z5307,Z459,Z459⟩,⟨Z1426,(R Z6826 u28 28),Z1426,Z1426⟩,⟨(R u42 Z2361 42),(R Z7671 u28 28),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3615⟩,⟨⟨(R u15 Z630 15),Z5462,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u128 Z1648 128),(R Z6977 u28 28),(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2654,Z3829⟩,⟨⟨(R u15 Z765 15),Z5832,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1951 102),Z7155,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3002,Z4906⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26123 ok26123)
