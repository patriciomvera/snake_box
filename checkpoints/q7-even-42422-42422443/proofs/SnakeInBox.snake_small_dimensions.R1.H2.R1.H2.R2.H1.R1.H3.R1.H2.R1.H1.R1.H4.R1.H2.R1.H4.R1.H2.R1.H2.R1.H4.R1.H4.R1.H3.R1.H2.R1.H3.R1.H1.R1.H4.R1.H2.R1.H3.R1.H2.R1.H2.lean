import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s38120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 6124985639985762959368) (lf 57349)) (node (lf 1319063) (lf 13691805816) (lf 9002893914660080746552) (lf 1319063)) (node (lf 11953940565910645915652) (lf 5772050472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 945860934235734024) (lf 1957999) (lf 1957999))) (node (node (lf 1188972292462395396) (lf 3252619) (lf 8560280116893024223240) (lf 1188972292462395396)) (node (lf 10920940896786378440712) (lf 79170474672144) (lf 9003056058540317540434) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 13690994740) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 945860935041040404) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 927848736091652124) (lf 7748434233061047418900) (lf 1187857)) (node (lf 31339638579221) (lf 981863891657768976) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 112163071623232) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 882803389875388466) (lf 1056891) (lf 1056891))) (node (node (lf 1319049) (lf 131948912074804) (lf 7748515307749944885286) (lf 1319049)) (node (lf 138001260109979) (lf 85769960718364) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 113257751511118) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 1044957722250641476) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3391829) (lf 6936723444023752441864) (lf 1597575)) (node (lf 4362346525) (lf 131954482479188) (lf 7748515319844572790844) (lf 4362346525)) (node (lf 1630405) (lf 138546787581992) (lf 1630405) (lf 1630405)) (node (lf 8855513644349823500462) (lf 1004384090159480844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3383707) (lf 9002677717688710758412) (lf 13624254603)) (node (lf 12684976269) (lf 79170608988176) (lf 12684976269) (lf 12684976269)) (node (lf 1513271053890732048) (lf 6443155508) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 13872528070710259515448) (lf 1004400584578973734) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 100066497314856) (lf 8560136008302017871892) (lf 5570453523)) (node (lf 1499191) (lf 85768349745180) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 105559559422016) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 860290895269298232) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 100066497855542) (lf 8117396148228301717546) (lf 14698111123)) (node (lf 68723839311901) (lf 113254932578344) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274567) (lf 1135039055815114836) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 108858899685446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3293533) (lf 8560090965708674318344) (lf 4630683653)) (node (lf 160535408967720) (lf 131952334995552) (lf 9003002003250161090620) (lf 160535408967720)) (node (lf 12175328519692063694914) (lf 1080976072432812078) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 945860934504169484) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 783715955024183312) (lf 9002857861673805905932) (lf 9731940491)) (node (lf 16040452239) (lf 864770298930003984) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 864791192066850870) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 1098983323579875366) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 138549404860456) (lf 990873289130475540) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 1134992876326256668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 1135020369486250062) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969217) (lf 1099000916973879352) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 8560118010396182773810) (lf 85837127663781805736280076)) (node (lf 516151) (lf 100063611633704) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 122606687084582) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 1004423677276291154) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8560136001704948105224) (lf 9597689991)) (node (lf 127005875364007) (lf 918820095554453520) (lf 1098986069003436100) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 864793387331960884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 1004393986301149204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 107212048171024) (lf 7231871355800711905300) (lf 3154255887)) (node (lf 63225878470707) (lf 8043708236831480463376) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544308438262509764628) (lf 8855301948771138011194) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672658288700) (lf 1004418177033715754) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1499287) (lf 1135002774548742190) (lf 8560090982201348735014) (lf 1499287)) (node (lf 12886417590) (lf 112160655720476) (lf 12886417590) (lf 12886417590)) (node (lf 13060808272824844976194) (lf 131955086524528) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3178761) (lf 1098981670956818492) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730829) (lf 1080971125838446656) (lf 9003056040948131495986) (lf 121508719730829)) (node (lf 17248559289) (lf 1080969471201902632) (lf 17248559289) (lf 17248559289)) (node (lf 8255266891) (lf 1004396184519131144) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 127550597431391) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 90119) (lf 3342667) (lf 6936642379230459625480) (lf 90119)) (node (lf 1269911) (lf 113262784593998) (lf 9002902921859335503928) (lf 1269911)) (node (lf 1026932878448541828) (lf 8053751848) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960495) (lf 1004423672310235144) (lf 7449960495) (lf 7449960495))) (node (node (lf 1122439) (lf 3449251) (lf 9003056017858387312648) (lf 1122439)) (node (lf 1342130966965370923) (lf 1080943082922639376) (lf 1098999263142969436) (lf 1342130966965370923)) (node (lf 1071978770998051014) (lf 113255335444532) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 1044940126843371540) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 981874339434151964) (lf 6936804515414115024916) (lf 1140957193)) (node (lf 3557187605) (lf 1080943083460100112) (lf 3557187605) (lf 3557187605)) (node (lf 138003407855819) (lf 1135019269169315904) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 1004413779524010034) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 138551552344116) (lf 9002956955159259398182) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9298140883638609985564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 119852807929940) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 1098986069003108415) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3359063) (lf 747672312182259720) (lf 1335443)) (node (lf 6510092321) (lf 138551552344148) (lf 9002893916859104002108) (lf 6510092321)) (node (lf 1630345) (lf 95663149187118) (lf 1630345) (lf 1630345)) (node (lf 7584211049) (lf 860285394758287372) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624369291) (lf 3506559) (lf 9002758782482003574796) (lf 13624369291)) (node (lf 25841409253391) (lf 79172890689552) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757764691) (lf 119854821228596) (lf 63227757764691) (lf 63227757764691)) (node (lf 2056315) (lf 1004406082137194534) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 13691543592) (lf 8117450179329202356244) (lf 14161191059)) (node (lf 65424633258007) (lf 783712102841171996) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725987057693) (lf 1080969471202164800) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 891817741928415288) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 112162669617210) (lf 7231970447087142141994) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 6442876968) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 131948912312406) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 1004418179181199434) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 7305739390291907379208) (lf 13221568645)) (node (lf 1368103) (lf 138549404860512) (lf 9002902928456405270596) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 95663954755630) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 990868890211549196) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472331) (lf 837759150552727568) (lf 9002920912068589207564) (lf 13758472331)) (node (lf 1581231) (lf 8855301925681393827856) (lf 1581231) (lf 1581231)) (node (lf 51132995624981) (lf 927841586850152502) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 1004400584847409194) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981059645553156100) (lf 837765199141748782) (lf 1098959680724369428) (lf 10182981059645553156100)) (node (lf 1515577) (lf 8855274910680699322396) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 131955086458964) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 1004411581171810364) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186389) (lf 112163072270400) (lf 8117414167024857743410) (lf 103914386186389)) (node (lf 1564855) (lf 102260219002920) (lf 1564855) (lf 1564855)) (node (lf 66528037642281) (lf 122609103093823) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 115455969452114) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 7453367386077380771848) (lf 11208351879)) (node (lf 1035923583015338118) (lf 8043483056850111528976) (lf 9002956972751445442630) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1080966172666970164) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329300533) (lf 1004400583371014164) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3154239495) (lf 1134996725959720976) (lf 747678909252026388) (lf 3154239495)) (node (lf 11289920813158069854226) (lf 79170609250320) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12617996332616565440534) (lf 112162669264954) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067245789) (lf 1044928579018416170) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416376981) (lf 107214866432052) (lf 7231952430489609371686) (lf 12416376981)) (node (lf 33539064422427) (lf 112160655999004) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876163) (lf 981897974504915022) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1004411581708681284) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615939724) (lf 1135014321366990912) (lf 7453331383668640809016) (lf 8117414157133615939724)) (node (lf 581699) (lf 13690896424) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 1004403881100640264) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 1099005867393450088) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7748299118475156291592) (lf 1106053)) (node (lf 1237135) (lf 1080977171206242382) (lf 8117513249515194957880) (lf 1237135)) (node (lf 12027736550504854511682) (lf 119853210615848) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194343) (lf 105012488142856) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3219847) (lf 6789068428839538032652) (lf 2885787659)) (node (lf 11745452171) (lf 918829991159250960) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 1080977167783411764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880247) (lf 81371108990996) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 1080953531236483100) (lf 7748461254658811691028) (lf 9731940489)) (node (lf 33538930286613) (lf 819740897712603164) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 8855365002464456196160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1044940128856637490) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 112163273752630) (lf 9003056034351061729318) (lf 6107144219)) (node (lf 35738222026805) (lf 1134992876326813724) (lf 35738222026805) (lf 35738222026805)) (node (lf 958565) (lf 119853210615892) (lf 958565) (lf 958565)) (node (lf 3490079) (lf 909835982755938374) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3359067) (lf 7231889363602151653384) (lf 872488965)) (node (lf 1319057) (lf 131954482479190) (lf 9002902924058358759484) (lf 1319057)) (node (lf 15637979273) (lf 837765194645454894) (lf 15637979273) (lf 15637979273)) (node (lf 17248952553) (lf 860290892316508172) (lf 17248952553) (lf 17248952553))) (node (node (lf 15944059559947) (lf 10939293736) (lf 7231952416195958210572) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 8043600150440423374864) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020456222141603906) (lf 138546787385396) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 1004413778718703654) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 13086916648) (lf 8560181044298291658772) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 837755296490618908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766861) (lf 9298239982621621616704) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067577) (lf 945857083193573432) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129505521677) (lf 107214866645050) (lf 846770195682263082) (lf 51129505521677)) (node (lf 139100906021021) (lf 837769590141796392) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257831) (lf 119854821277786) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 1044946171204460618) (lf 3359023) (lf 3359023)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 8560117987306438590472) (lf 882786900221427845)) (node (lf 30239321546759) (lf 1135039058432458864) (lf 8117513256112264724548) (lf 30239321546759)) (node (lf 129207314784459) (lf 95665565466670) (lf 129207314784459) (lf 129207314784459)) (node (lf 16309182643) (lf 1044957718492545036) (lf 16309182643) (lf 16309182643))) (node (node (lf 112710479126669) (lf 112161125957648) (lf 9003001976861882023948) (lf 112710479126669)) (node (lf 1974465) (lf 112159850397712) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 1135007169977679926) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 1004406082405629994) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 95668451049518) (lf 8560054953404329705510) (lf 1237015)) (node (lf 35737953558569) (lf 7600923335263932383260) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 13690994774) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 990895278490615868) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 105564055699520) (lf 8117450195821876772914) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 102262634922024) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860028456) (lf 12818677855) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440955) (lf 1044956066809110620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 882780301003620360) (lf 13356032135)) (node (lf 2751782921) (lf 9297861653864642740240) (lf 8117513259410799607882) (lf 2751782921)) (node (lf 120960038027404) (lf 927847081589604404) (lf 120960038027404) (lf 120960038027404)) (node (lf 112434528969722038816768052) (lf 860290892853379092) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745239183) (lf 819744752848519196) (lf 6936741465019331723284) (lf 11745239183)) (node (lf 133602945163411) (lf 79172890951696) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 102261024522298) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 122606955888682) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1515671) (lf 113260637044788) (lf 828753598149492774) (lf 1515671)) (node (lf 67623924883483) (lf 8043708243428550230044) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892547) (lf 1135020364117213262) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 945863686705791044) (lf 3293453) (lf 3293453))) (node (node (lf 270359) (lf 13691805782) (lf 846777892263657528) (lf 270359)) (node (lf 1630403) (lf 13691191336) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 882780300131205128) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293509) (lf 5460866824533992112136) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3162451) (lf 9002677715489687502856) (lf 1597573)) (node (lf 1826959) (lf 119857706909780) (lf 9003002001051137835064) (lf 1826959)) (node (lf 15503843527) (lf 8053850152) (lf 15503843527) (lf 15503843527)) (node (lf 16040943791) (lf 1098953083654496264) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3441021) (lf 7748299120674179547148) (lf 5033517067)) (node (lf 15771984011) (lf 864770297587728400) (lf 15771984011) (lf 15771984011)) (node (lf 7584096273) (lf 131948912214068) (lf 7584096273) (lf 7584096273)) (node (lf 70926621122665) (lf 1099000914557960212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 9002839851673342902292) (lf 3422724115)) (node (lf 7852236853) (lf 927827290380107804) (lf 7852236853) (lf 7852236853)) (node (lf 53332555817045) (lf 105559559405632) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056439) (lf 97863783407666) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 981884785264377910) (lf 9002812842170206535722) (lf 10537361547)) (node (lf 68723570860085) (lf 100059182432296) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 131948912312404) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 1004423676470984774) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 6789203534629336137736) (lf 1409392645)) (node (lf 1466531) (lf 119859854442586) (lf 8560235109484052758588) (lf 1466531)) (node (lf 58829979639883) (lf 864786792409727022) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 1004410478438940684) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930122) (lf 13691543619) (lf 9002839847275296391180) (lf 1206980094371930122)) (node (lf 11745452175) (lf 837748701971038224) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 918836590779252790) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 1044926379995160614) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801122323) (lf 10939531304) (lf 8117513229723985657876) (lf 46732801122323)) (node (lf 101717107859607) (lf 85767544537116) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944780) (lf 981897982155374670) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658034801) (lf 105015709368376) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 9003001993354556440618) (lf 51131384569869)) (node (lf 16980091037) (lf 100061329932328) (lf 16980091037) (lf 16980091037)) (node (lf 16577781927) (lf 1135039055815114848) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 1098989372571549770) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 7305757404690416893960) (lf 2617319431)) (node (lf 10847144912193109426215) (lf 6420169578360718196752) (lf 8560280149878373056580) (lf 10847144912193109426215)) (node (lf 8634058124478226456770) (lf 100061195714612) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528306159701) (lf 1098983321835044876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13758472325) (lf 107212048089104) (lf 6272640663966070390804) (lf 13758472325)) (node (lf 32439284441139) (lf 112159850692624) (lf 32439284441139) (lf 32439284441139)) (node (lf 12544308438262509879364) (lf 7600923351756606799930) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329235005) (lf 1004411579963850794) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 95668451147822) (lf 6936777503711955402790) (lf 5838659591)) (node (lf 66524816023605) (lf 864776898415689756) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 1135026966556016730) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 105015977803836) (lf 3285391) (lf 3285391))) (node (node (lf 121508719763613) (lf 981890282822516800) (lf 9002902918560800620594) (lf 121508719763613)) (node (lf 12953559225) (lf 105558753935400) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 666607518017028104) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 1098999263142838335) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293829) (lf 3178869) (lf 9002920909869565952008) (lf 22541129293829)) (node (lf 3825541129) (lf 837748699420753936) (lf 9003056054142271029322) (lf 3825541129)) (node (lf 5302214727) (lf 105561169854516) (lf 5302214727) (lf 5302214727)) (node (lf 16913441010) (lf 882786897200971796) (lf 16913441010) (lf 16913441010))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 6936777493816350752788) (lf 11745222791)) (node (lf 1089971177395601554) (lf 79172890968080) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104575551798932480008470554) (lf 1080966172667281466) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153060609606975676) (lf 1004403883919212594) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416360585) (lf 119859854393396) (lf 8117414160427787976742) (lf 12416360585)) (node (lf 103916399648923) (lf 9298086840443081441308) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990851) (lf 1135020364117229646) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 990899676537126980) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 13690994755) (lf 7748515317645549535288) (lf 188431)) (node (lf 1459221260487139394) (lf 113256140750888) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639371844329750628) (lf 1004411577682149384) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227975) (lf 7231754255613330292744) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 6272559592575707807752) (lf 90117)) (node (lf 1319055) (lf 138552156643452) (lf 8117459206319666413624) (lf 1319055)) (node (lf 15369609413) (lf 119852807913512) (lf 15369609413) (lf 15369609413)) (node (lf 7584211023) (lf 945830694914506760) (lf 7584211023) (lf 7584211023))) (node (node (lf 1188972292932182022) (lf 3375481) (lf 990866692060708872) (lf 1188972292932182022)) (node (lf 1400875) (lf 79170608889872) (lf 1098993765584830546) (lf 1400875)) (node (lf 113813078204559) (lf 131955086458932) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 1004418175557320724) (lf 8121147507) (lf 8121147507))) (node (node (lf 9346855575561) (lf 89620667334684) (lf 8560090972305744085012) (lf 9346855575561)) (node (lf 64325255864371) (lf 9298140877041540218896) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 112163071721536) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 1004410480989077554) (lf 1056887) (lf 1056887))) (node (node (lf 1515681) (lf 10939727924) (lf 8560172046994641551398) (lf 1515681)) (node (lf 138001260044443) (lf 1134992876326518812) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 1135020364117311566) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 107764958199876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3424597) (lf 7231871349203642138632) (lf 1204363)) (node (lf 6509830173) (lf 10939727956) (lf 8117450201319434911804) (lf 6509830173)) (node (lf 15637995717) (lf 819750793317351470) (lf 15637995717) (lf 15637995717)) (node (lf 1974385) (lf 860278797688422412) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3408255) (lf 6567788564747913576460) (lf 11476787339)) (node (lf 1548429) (lf 981863889644191760) (lf 1548429) (lf 1548429)) (node (lf 184725470445584) (lf 131948912230452) (lf 184725470445584) (lf 184725470445584)) (node (lf 13872496543863466164280) (lf 860288695038050342) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 107214597963816) (lf 846758101054357524) (lf 10134659219)) (node (lf 31339772796967) (lf 1080949679992406044) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1080969471202082880) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 1004406083345154104) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 1135007172595253302) (lf 8560118005998136262698) (lf 12550627467)) (node (lf 68723570810909) (lf 5637570600) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 138546787582036) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 122608834936902) (lf 3309863) (lf 3309863)))) (node (node (node (lf 565253) (lf 3342685) (lf 9002812823478508863496) (lf 565253)) (node (lf 160535408869380) (lf 131954482479200) (lf 1044938474891575356) (lf 160535408869380)) (node (lf 12175256455500754599946) (lf 927837186387722286) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 945832893937762316) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787531) (lf 89619861766160) (lf 7748515293456293724172) (lf 112709673787531)) (node (lf 96218744414351) (lf 864770299064221712) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 112162400632886) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315739) (lf 1098969576328912934) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 95668450787374) (lf 9003001981259928535060) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 7084387479601361141788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297830044) (lf 13690912852) (lf 138553297830044) (lf 138553297830044)) (node (lf 8657838145) (lf 882810542942093372) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 102265521111098) (lf 828760195219259442) (lf 85837127663780156267462668)) (node (lf 516143) (lf 1135007169977434152) (lf 516143) (lf 516143)) (node (lf 62129454243881) (lf 122607895044152) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359031) (lf 1044950569250971730) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3228009) (lf 846751503984590856) (lf 10134560903)) (node (lf 127005875298439) (lf 7600761199080276983824) (lf 9002920943954426413126) (lf 127005875298439)) (node (lf 121509793849541) (lf 112162668757044) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528306045013) (lf 860280997248581652) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 1080953530431176720) (lf 7453232284685629177876) (lf 5301739535)) (node (lf 63225610002451) (lf 927820694518611984) (lf 63225610002451) (lf 63225610002451)) (node (lf 65426781003847) (lf 9298023806540972556346) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672121417788) (lf 990896932791222314) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 100066497314868) (lf 801732000385220646) (lf 12282159251)) (node (lf 1531963) (lf 981896879422521372) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1135039061183922288) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1099000917242314812) (lf 3211529) (lf 3211529))) (node (node (lf 6936696433977169445004) (lf 105564055994432) (lf 1098976173398786098) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 105561169854504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181262891) (lf 860285394489851912) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 127558314983528) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3490127) (lf 7231790284410349322248) (lf 155655)) (node (lf 1269903) (lf 981897981551394894) (lf 8117477220718175928376) (lf 1269903)) (node (lf 1630279) (lf 138546787287080) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 1044940126038065160) (lf 7449927727) (lf 7449927727))) (node (node (lf 1122437) (lf 3506553) (lf 1098953083654602760) (lf 1122437)) (node (lf 1342130966160039946) (lf 79172890591248) (lf 1099005860212736104) (lf 1342130966160039946)) (node (lf 999912930287337614) (lf 113255469662260) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896951) (lf 1044916484390510612) (lf 7986896951) (lf 7986896951))) (node (node (lf 2214731785) (lf 981891931620196380) (lf 7231952420594004721684) (lf 2214731785)) (node (lf 7852171315) (lf 9298239956233342550032) (lf 7852171315) (lf 7852171315)) (node (lf 120410684874907) (lf 927847081992372288) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 945860937054306354) (lf 974959) (lf 974959))) (node (node (lf 1946378259) (lf 837769597188259894) (lf 8560280133385698639910) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 1080949679992864796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 6443155540) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 1098986074036666436) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3408215) (lf 9002758780282980319240) (lf 1597587)) (node (lf 1319069) (lf 119859854393430) (lf 8117459208518689669180) (lf 1319069)) (node (lf 15637995657) (lf 95663954493486) (lf 15637995657) (lf 15637995657)) (node (lf 70926084186217) (lf 801717705861644300) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 3539327) (lf 6789203536828359393292) (lf 13624500363)) (node (lf 61026049810471) (lf 1134986279256490000) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026200147) (lf 1135026961187029044) (lf 63228026200147) (lf 63228026200147)) (node (lf 8389615731) (lf 882796792805621798) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013723795) (lf 113260637044776) (lf 8560172037099036901396) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 783712103512260636) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 105561170116672) (lf 68725718556701) (lf 68725718556701)) (node (lf 1827007) (lf 1004411580903374904) (lf 1827007) (lf 1827007))) (node (node (lf 1286173) (lf 112163273785402) (lf 7453331375972059414570) (lf 1286173)) (node (lf 139101174472891) (lf 131948911951912) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040927463) (lf 8053850198) (lf 16040927463) (lf 16040927463)) (node (lf 3244331) (lf 990902975072010314) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7453313342881852227592) (lf 10000375941)) (node (lf 30239724216359) (lf 138551552344160) (lf 8117477227315245695044) (lf 30239724216359)) (node (lf 120410416455883) (lf 1080959575597416494) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880243) (lf 1004423672578670604) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 878304191582781456) (lf 8117513225325939146764) (lf 86321394720901)) (node (lf 1433745) (lf 864770301345923088) (lf 1433745) (lf 1433745)) (node (lf 64327135158341) (lf 100062001266742) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 860288695306485802) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312403) (lf 864786796906020910) (lf 6567806593440074252326) (lf 10537312403)) (node (lf 35737953558581) (lf 837755300651417628) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 13691191380) (lf 778327) (lf 778327)) (node (lf 141304157569216) (lf 1004413780195098684) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 121506572230805) (lf 112163273834560) (lf 8560136024794692288562) (lf 121506572230805)) (node (lf 1564847) (lf 981886979388424232) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 122609640030271) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 122609640243282) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 7748515291257270468616) (lf 13355835527)) (node (lf 1035927981061849222) (lf 702640713149677584) (lf 990900776921169990) (lf 1035927981061849222)) (node (lf 120960038027460) (lf 102262634922036) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727329169461) (lf 860288693830090772) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301985295) (lf 89620666974236) (lf 9002758786880050085908) (lf 5301985295)) (node (lf 11289920815357093109778) (lf 981863889644453904) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12618104422856248672278) (lf 1135019268766662714) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245757) (lf 1044957720505810986) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237141) (lf 105564055535668) (lf 7748461264554416341030) (lf 1237141)) (node (lf 67624059232299) (lf 1135019266753396764) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876131) (lf 113256140800078) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 909834889686761540) (lf 3178765) (lf 3178765))) (node (node (lf 8117414155484147122316) (lf 113263389466702) (lf 7748479288848530505784) (lf 8117414155484147122316)) (node (lf 614467) (lf 13690912808) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 860290892048072712) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 134153237332076) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 8117233999950018412552) (lf 1138821)) (node (lf 1564823) (lf 113262784872526) (lf 9002956965054864048184) (lf 1564823)) (node (lf 12027664488512300269574) (lf 1080983764853276712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194319) (lf 74774039224328) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3375485) (lf 6936642381429482881036) (lf 5033271307)) (node (lf 15772016811) (lf 783705505637187600) (lf 15772016811) (lf 15772016811)) (node (lf 7584096335) (lf 113257751363636) (lf 7584096335) (lf 7584096335)) (node (lf 16577781943) (lf 122605479493652) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 1080971123422527516) (lf 8117396136133673811988) (lf 10805715085)) (node (lf 3825639445) (lf 837755296490520604) (lf 3825639445) (lf 3825639445)) (node (lf 9224371956933029609626) (lf 927847084408291392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 1044932977064927282) (lf 2105583) (lf 2105583))) (node (node (lf 3959644179) (lf 927841589735833654) (lf 1098969576329019430) (lf 3959644179)) (node (lf 35738222026781) (lf 112161863352360) (lf 35738222026781) (lf 35738222026781)) (node (lf 827461) (lf 1080983764853276756) (lf 827461) (lf 827461)) (node (lf 3178789) (lf 1004413780866187334) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 8117333079141820743688) (lf 1409359877)) (node (lf 1581217) (lf 138549404860502) (lf 8117477222917199183932) (lf 1581217)) (node (lf 1908873) (lf 8855274920576303972398) (lf 1908873) (lf 1908873)) (node (lf 140753663541480) (lf 846753702135431180) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944059559941) (lf 100066497421366) (lf 7305739392490930634764) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 819734305072136208) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 131949449314356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332443) (lf 945860936248999974) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 10939449384) (lf 9002902902068126203924) (lf 14161436819)) (node (lf 101717107957927) (lf 864776894657495068) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733389981) (lf 1135012667536113728) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067569) (lf 1004418177973239864) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 102265520832570) (lf 8117450191423830261802) (lf 33537050976269)) (node (lf 12953559197) (lf 864791188308672552) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 1135026961187078234) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 1044957722653294666) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3162467) (lf 828737105475076104) (lf 1105927)) (node (lf 30239724199943) (lf 138549404860536) (lf 8560235113882099269700) (lf 30239724199943)) (node (lf 120410282221707) (lf 837769590141796404) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224480056519836713138) (lf 105012756578316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758505101) (lf 112163273441296) (lf 1044912086612508684) (lf 13758505101)) (node (lf 1974417) (lf 112159850414096) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 100062001283126) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926889558125) (lf 882810541734133802) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691175955) (lf 107214061338670) (lf 765703203366191142) (lf 3691175955)) (node (lf 66524816023607) (lf 864776895999770652) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321697) (lf 131955086458966) (lf 6510321697) (lf 6510321697)) (node (lf 3219847) (lf 1004423675799896124) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 107215269298240) (lf 882803390747803698) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 1135009369000722472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145191) (lf 630578720997998600) (lf 16175145191) (lf 16175145191)) (node (lf 3506491) (lf 1044957723861254236) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 9002893888271801679880) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 783705503087001616) (lf 9002956974950468698186) (lf 7046766631)) (node (lf 990904631520952460) (lf 105558753935412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676543674628493180980) (lf 846758100181942292) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892722831) (lf 837759151358033948) (lf 8560054943508725055508) (lf 13892722831)) (node (lf 133603213598867) (lf 1134986279256752144) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278171) (lf 1080966172667183162) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224522429) (lf 1098983323848310826) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805747849) (lf 13086916660) (lf 9002839861568947552294) (lf 10805747849)) (node (lf 94905178124558541550665754) (lf 927827291588378652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 981897974504931406) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 945863680263340100) (lf 3326221) (lf 3326221))) (node (node (lf 270351) (lf 119860458971226) (lf 9002857885863061717048) (lf 270351)) (node (lf 1663171) (lf 138552156323880) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 1004410478170505224) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 6124949611188743929864) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 6272640657369000624136) (lf 1138823)) (node (lf 8191210140627507527822) (lf 119859854393428) (lf 1044936275868319800) (lf 8191210140627507527822)) (node (lf 13893165191) (lf 138546787385384) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 1099000913752653832) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3506557) (lf 8117234002149041668108) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 112159850135568) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 184725470445646) (lf 8053751860) (lf 184725470445646) (lf 184725470445646)) (node (lf 66528306077753) (lf 860280998456541222) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 95668450738216) (lf 7231970434992514236436) (lf 5570207763)) (node (lf 64325524299797) (lf 85767544438812) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057755) (lf 1080969471202066496) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 122607492759602) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 100066497658934) (lf 6936804527508742930474) (lf 12550643867)) (node (lf 68723570860061) (lf 102258474123304) (lf 68723570860061) (lf 68723570860061)) (node (lf 134155989721284) (lf 8053850196) (lf 134155989721284) (lf 134155989721284)) (node (lf 3309861) (lf 1044943978019749958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3539291) (lf 6936777487219280986120) (lf 106501)) (node (lf 3557105669) (lf 1080983770423492698) (lf 9002956967253887303740) (lf 3557105669)) (node (lf 50033081278475) (lf 927853685101936686) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986896979) (lf 891789698409218060) (lf 7986896979) (lf 7986896979))) (node (node (lf 1206980094170578948) (lf 734172510832263184) (lf 7748479264659274694668) (lf 1206980094170578948)) (node (lf 16040452267) (lf 9297996761853464100880) (lf 16040452267) (lf 16040452267)) (node (lf 133055538421954) (lf 7600923349557583544374) (lf 133055538421954) (lf 133055538421954)) (node (lf 16980599027) (lf 1044957720237375526) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190509573) (lf 6442999848) (lf 8560235087493820203028) (lf 46731190509573)) (node (lf 135802102669479) (lf 85768349843484) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510666272924) (lf 113263388655694) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034785) (lf 101162318291000) (lf 8658034785) (lf 8658034785))) (node (node (lf 85835946946058649289785356) (lf 102265520914490) (lf 9003056036550084984874) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 981884780365135912) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15503777959) (lf 138546787582048) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 1098989367538212938) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 7453331357280361742344) (lf 4764803079)) (node (lf 10847144907794660253702) (lf 702640710196887568) (lf 9003002007648207601732) (lf 10847144907794660253702)) (node (lf 8043708269824413548682) (lf 100062001020980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528306159669) (lf 1098955282677751820) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13758603405) (lf 981874338628845584) (lf 6567788569145960087572) (lf 13758603405)) (node (lf 63225610018867) (lf 1135019265948090384) (lf 63225610018867) (lf 63225610018867)) (node (lf 12544200348022960848916) (lf 864793388674187322) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68726792364093) (lf 909832139498405930) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 107214061436974) (lf 7231925408891845099558) (lf 5838921751)) (node (lf 66524279119913) (lf 9298023790048298139676) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 131955086458976) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 103361341546556) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 981891934036115520) (lf 9002920932959310135346) (lf 103914386137229)) (node (lf 141300197728441) (lf 105558888153128) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742795) (lf 1004384089891045384) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 1098999263142862940) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740061023700435124228) (lf 3277173) (lf 8117513223126915891208) (lf 9740061023700435124228)) (node (lf 7046897705) (lf 864770297587630096) (lf 8560280157574954451026) (lf 7046897705)) (node (lf 7449731143) (lf 1135012667535654964) (lf 7449731143) (lf 7449731143)) (node (lf 16443654372) (lf 1004410478975811604) (lf 16443654372) (lf 16443654372))) (node (node (lf 13892706439) (lf 112161126055964) (lf 7231925398996240449556) (lf 13892706439)) (node (lf 1089973376418857106) (lf 1134986279256768528) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 1135009369001033786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 860290894866645042) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1220745) (lf 10939531316) (lf 8560136018197622521894) (lf 1220745)) (node (lf 138001394393267) (lf 981870486714220572) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 981897974907617358) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 1004423676336767044) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 13691805792) (lf 8117450199120411656248) (lf 778255)) (node (lf 1459212463387459588) (lf 1080977167783411752) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441600868458) (lf 909832137216704520) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293511) (lf 8117197971152999383048) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 6567707497755597504520) (lf 155653)) (node (lf 1564833) (lf 138552156905596) (lf 8560181064089500958776) (lf 1564833)) (node (lf 13758931077) (lf 6443139112) (lf 13758931077) (lf 13758931077)) (node (lf 7584210991) (lf 1004418174752014344) (lf 7584210991) (lf 7584210991))) (node (node (lf 1188972292932182020) (lf 3408249) (lf 9003001974662858768392) (lf 1188972292932182020)) (node (lf 32438747488267) (lf 981863889644093456) (lf 1044956067077619804) (lf 32438747488267)) (node (lf 131405532717199) (lf 13691191348) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147495) (lf 990873288258060308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973577) (lf 107212853379100) (lf 801722104780570644) (lf 1140973577)) (node (lf 4094074931) (lf 79172891050000) (lf 4094074931) (lf 4094074931)) (node (lf 121510733373595) (lf 1080976073640771648) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 891817741525762098) (lf 1056879) (lf 1056879))) (node (node (lf 1515657) (lf 13087211572) (lf 9002893904764476096550) (lf 1515657)) (node (lf 7010609527555859234970) (lf 85768350122012) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 1080977168320561230) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 107759388057668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3490133) (lf 8117315064743311228936) (lf 1335435)) (node (lf 4362346513) (lf 13087211604) (lf 8560172059089269456956) (lf 4362346513)) (node (lf 13356277897) (lf 837765192095268910) (lf 13356277897) (lf 13356277897)) (node (lf 62129856946281) (lf 1004393985764278284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3441023) (lf 6789149493632830849036) (lf 13624270987)) (node (lf 12617859212) (lf 79171280076816) (lf 12617859212) (lf 12617859212)) (node (lf 1728595) (lf 119853210615860) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417144) (lf 1004403883113906214) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 102265520603176) (lf 9002857866071852417044) (lf 10403094675)) (node (lf 30239992635415) (lf 85769960357916) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 981890278326222912) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 882810542673657912) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 828755797172748330) (lf 14698111115)) (node (lf 11658900734477227950108) (lf 5771788328) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986798663) (lf 119853210615894) (lf 7986798663) (lf 7986798663)) (node (lf 3375401) (lf 1098987168514957382) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 6936804508817045258248) (lf 9463472261)) (node (lf 1315106070263562244) (lf 10939727968) (lf 9003056046445689634876) (lf 1315106070263562244)) (node (lf 12175328513094792527882) (lf 95663283666990) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 1004418175020449804) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 79169333919760) (lf 8117450174931155845132) (lf 10537246859)) (node (lf 131403384938639) (lf 8043645186436697161744) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 927841584434233398) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 1099000915765919782) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645083369476) (lf 107214061076526) (lf 1044916484659019796) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 918836589034422300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 119860458373204) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 882808887433527356) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 9002839868166017318962) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 864793387331960872) (lf 1581247) (lf 1581247)) (node (lf 66527500754985) (lf 107764958093380) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 1044957723190165586) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 9002857859474782650376) (lf 11208302727)) (node (lf 819750800901554310) (lf 702640712344371216) (lf 8117513257211776352326) (lf 819750800901554310)) (node (lf 112713566560397) (lf 102260219002932) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528306044981) (lf 1004396185324437524) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3154239499) (lf 89619862323216) (lf 7748380189865518874644) (lf 3154239499)) (node (lf 63225878437907) (lf 927820696129224720) (lf 63225878437907) (lf 63225878437907)) (node (lf 47834326425623) (lf 112162669068346) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852565098911132447113276) (lf 1004423674591936554) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159239) (lf 107214597963828) (lf 9002812839971183280166) (lf 12282159239)) (node (lf 33539064487979) (lf 112160655802396) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 138552156323960) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 891820491177246788) (lf 3227913) (lf 3227913))) (node (node (lf 8117288054694580748428) (lf 107215269593152) (lf 7231970454783723536440) (lf 8117288054694580748428)) (node (lf 1597507) (lf 1135012667535654952) (lf 1597507) (lf 1597507)) (node (lf 16040943819) (lf 1004400582565707784) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 1099005865245966440) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 7305577260705321746440) (lf 155659)) (node (lf 1564827) (lf 113260637192270) (lf 909828287046959160) (lf 1564827)) (node (lf 47834057990151) (lf 6443155496) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 1044909887320743944) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187977) (lf 3539321) (lf 6124985642184786214924) (lf 1187977)) (node (lf 1342130966965346314) (lf 1134986279256391696) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1071978770998050958) (lf 981897974504865844) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986798647) (lf 1044957719029415956) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035172900632860393480) (lf 89620667432988) (lf 7305739396888977145876) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 1134986279257047056) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 927847082126590016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 1004418177570586674) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378251) (lf 864791194952532022) (lf 9003001991155533185062) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 85769960816668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 893029) (lf 131948912230484) (lf 893029) (lf 893029)) (node (lf 3440927) (lf 1098986069003329604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 6789167505832317108232) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 10939531350) (lf 8560181066288524214332) (lf 10805813393)) (node (lf 1908933) (lf 1080959575597154350) (lf 1908933) (lf 1908933)) (node (lf 7584194665) (lf 860288693293219852) (lf 7584194665) (lf 7584194665))) (node (node (lf 7453250302387237781643) (lf 89619861889040) (lf 7231925394598193938444) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 7084369458605781860368) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026216531) (lf 131948912312372) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389615723) (lf 1004410480183771174) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161207443) (lf 113262784528424) (lf 9002893894868871446548) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8855220867485170778140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861204) (lf 1135012667535917120) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445859000902036996286) (lf 909832140437930040) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129237069837) (lf 927843788759089210) (lf 8117414162626811232298) (lf 51129237069837)) (node (lf 12685107357) (lf 8053489704) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 138546787385430) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 1004423676739420234) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 7748461248061741924360) (lf 13221601413)) (node (lf 25841275035655) (lf 131952335061104) (lf 909834884116725828) (lf 25841275035655)) (node (lf 129206509478091) (lf 95665565368366) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315731) (lf 1044940126306500620) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 9002956940865608237068) (lf 9731940485)) (node (lf 1974447) (lf 9298023783451228373008) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 1080963973643927606) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 1004403883382341674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312389) (lf 878307492130979886) (lf 6789167522324991524902) (lf 10537312389)) (node (lf 31339772813353) (lf 9297996768450533867548) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 138552156323924) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 945859282216828988) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 927847087293972544) (lf 846774593728774194) (lf 121506572230797)) (node (lf 1581121) (lf 102261024309288) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040680) (lf 122610311200831) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359035) (lf 1098993770618060882) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 8117450172732132589576) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 9003002008747719229510) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 1135009369000722484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676557187077582389332) (lf 828743701672427540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 6567806583544469602324) (lf 9731956875)) (node (lf 102816619585683) (lf 79171280338960) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248573974) (lf 927843784262795322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067049149) (lf 105014769844266) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416376969) (lf 13691543604) (lf 8117396146029278461990) (lf 12416376969)) (node (lf 32439015923739) (lf 927827290783072284) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 1080977167783460942) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 909834883244310596) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615890572) (lf 13691543636) (lf 8117414170323392626744) (lf 8117414157133615890572)) (node (lf 680003) (lf 13690994728) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 1004406080123928584) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 134148204101727) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3293521) (lf 8559955857719852957704) (lf 1204357)) (node (lf 1826967) (lf 1135020366734786638) (lf 8560280143281303289912) (lf 1826967)) (node (lf 12027736546106338197510) (lf 119854821228584) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194287) (lf 122604674187272) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3391869) (lf 7231790286609372577804) (lf 2885902347)) (node (lf 12550758539) (lf 8043564121643404345360) (lf 12550758539) (lf 12550758539)) (node (lf 6510206993) (lf 119852807913524) (lf 6510206993) (lf 6510206993)) (node (lf 135805928259766) (lf 1098983322371915796) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 720655664502898824) (lf 89620667629596) (lf 8560117993903508357140) (lf 720655664502898824)) (node (lf 7852204085) (lf 864776894657396764) (lf 7852204085) (lf 7852204085)) (node (lf 9224371956382669815962) (lf 9298086860234290741312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 1044957721042681906) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 100066497560630) (lf 6789203553321033809962) (lf 6107389979)) (node (lf 68723839311931) (lf 95663149137960) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443580645) (lf 119854821228628) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 1004418178912763974) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73733) (lf 3440987) (lf 8560054936911655288840) (lf 73733)) (node (lf 1368227) (lf 138551552344150) (lf 8560199080687033729084) (lf 1368227)) (node (lf 127556637982856) (lf 837765196256067630) (lf 127556637982856) (lf 127556637982856)) (node (lf 1990771) (lf 882810539720867852) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 102265520676922) (lf 8117396131735627300876) (lf 9887580933094851559428)) (node (lf 11142328850567594819598) (lf 7084387473004291375120) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 1135039055815114804) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255332411) (lf 1004418176765280294) (lf 8255332411) (lf 8255332411))) (node (node (lf 7748434236364146507923) (lf 13086933032) (lf 7748542319452104507412) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 112160655441948) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 113263388557390) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 1004423675531460664) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 107214866661434) (lf 9002956957358282653738) (lf 51129237020685)) (node (lf 16980123837) (lf 927841584031383592) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 9298239996915272777818) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 111057922941002) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3195235) (lf 9002839845076273135624) (lf 1006706695)) (node (lf 56628540203047) (lf 138551552344184) (lf 945863681135755332) (lf 56628540203047)) (node (lf 129206375243915) (lf 864791188308672564) (lf 129206375243915) (lf 129206375243915)) (node (lf 2007157) (lf 76973062479884) (lf 2007157) (lf 2007157))) (node (node (lf 10537246853) (lf 927831143100301328) (lf 9003056020057410568204) (lf 10537246853)) (node (lf 131954281660560) (lf 112159850496016) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 100063611977782) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 882798991828877354) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 981880387217866798) (lf 9002776811174164250662) (lf 5838659603)) (node (lf 66524279136297) (lf 864776896805077020) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 119860458422362) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 1044938474623066172) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 105564055715904) (lf 9002893911361545863218) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 112163071459368) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175145189) (lf 1004379691844468744) (lf 16175145189) (lf 16175145189)) (node (lf 3522875) (lf 120953527591004) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3285391) (lf 9002902895471056437256) (lf 1122313)) (node (lf 57728185999399) (lf 79168327188496) (lf 990902975944425546) (lf 57728185999399)) (node (lf 120960037978252) (lf 105559559241780) (lf 120960037978252) (lf 120960037978252)) (node (lf 138554908754148) (lf 1004406080929234964) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 878304192388087836) (lf 9002776801278559600660) (lf 11745222795)) (node (lf 837769598262853778) (lf 79171280355344) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978123) (lf 1135009369000935482) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 1099000916034355242) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416458901) (lf 13086933044) (lf 7231970444888118886438) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 8855364982673246896156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 113256140816462) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 1004418178778546244) (lf 3408145) (lf 3408145))) (node (node (lf 221207) (lf 119860459233370) (lf 7305793459875714990136) (lf 221207)) (node (lf 1728707) (lf 113255335444520) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 891817738707189768) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 6789032397843495747592) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 6567788562548890320904) (lf 1204359)) (node (lf 1318945) (lf 10939531348) (lf 9003056044246666379320) (lf 1318945)) (node (lf 15503777927) (lf 131949449314344) (lf 15503777927) (lf 15503777927)) (node (lf 16040911023) (lf 860268902083624972) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3539325) (lf 8559955859918876213260) (lf 10403029131)) (node (lf 1548459) (lf 927820693310439440) (lf 1548459) (lf 1548459)) (node (lf 184724396556304) (lf 138546787287092) (lf 184724396556304) (lf 184724396556304)) (node (lf 13872528070710259515496) (lf 860285396503117862) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3422740499) (lf 10939170856) (lf 7305757411287486660628) (lf 3422740499)) (node (lf 7852171285) (lf 85767678656540) (lf 7852171285) (lf 7852171285)) (node (lf 53332555816989) (lf 105561170018368) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 1098983324385181746) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 107214598307894) (lf 7231952432688632627242) (lf 14698127515)) (node (lf 35738221977629) (lf 105557411659816) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 138546787385428) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1044943972181205062) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3244381) (lf 7231925392399170682888) (lf 4630618117)) (node (lf 6778429481) (lf 1135026963804553306) (lf 8560280145480326545468) (lf 6778429481)) (node (lf 58829174300683) (lf 112161863663662) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255332435) (lf 1004411577950584844) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206980094371930116) (lf 878287698908119056) (lf 8117414146134136815628) (lf 1206980094371930116)) (node (lf 11745419407) (lf 918839886764048400) (lf 11745419407) (lf 11745419407)) (node (lf 119860928987282) (lf 864791189650931766) (lf 119860928987282) (lf 119860928987282)) (node (lf 16980599019) (lf 105014501408806) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 131952334995496) (lf 9002956945263654748180) (lf 46732801187861)) (node (lf 135801968418983) (lf 1080949679992504348) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 1080977173957705806) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034753) (lf 122607895412792) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 107214866743354) (lf 6936804531906789441586) (lf 85837127537679366701088780)) (node (lf 532543) (lf 100062001020968) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 1135039055815180400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227955) (lf 1099000918181838922) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 7748479262460251439112) (lf 4764917767)) (node (lf 10847144912192706764806) (lf 6862891436130552741904) (lf 1044942872938086468) (lf 10847144912192706764806)) (node (lf 8634004080183119200394) (lf 100063611633716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867109) (lf 1099000914021089292) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7526974222789667537028) (lf 981891930814890000) (lf 6789149498030877360148) (lf 7526974222789667537028)) (node (lf 32439150206995) (lf 927820693713305616) (lf 32439150206995) (lf 32439150206995)) (node (lf 12544308438262509879316) (lf 8043645209526441345082) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672658419804) (lf 1004413778987139114) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237139) (lf 1080959579020197934) (lf 7453286337776762372134) (lf 1237139)) (node (lf 66524816023593) (lf 927853683893977116) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 13691191392) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 122608163848252) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 105564055797824) (lf 9002956961756329164850) (lf 121506572181645)) (node (lf 17248559293) (lf 981890277923356712) (lf 17248559293) (lf 17248559293)) (node (lf 7315742763) (lf 1004393985495842824) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 1099000919389798492) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188959098322862084) (lf 3309941) (lf 8560235080896750436360) (lf 1188959098322862084)) (node (lf 7046766601) (lf 112159850037264) (lf 9003002015344788996178) (lf 7046766601)) (node (lf 61028197556295) (lf 113263388508212) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908754148) (lf 1004411578487455764) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892968591) (lf 112163273539612) (lf 7305712375291212873748) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 981863890047156240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 1135009369001230394) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 1004406082942500914) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1515669) (lf 13087014964) (lf 846767996659007526) (lf 1515669)) (node (lf 102816351084699) (lf 85768350105628) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 8855419053356566134862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 1044942878508122180) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 131955086876784) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 113257751363624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1639378441399517284) (lf 909801897895477256) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342663) (lf 8559919828922833928200) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548869) (lf 3293515) (lf 6789068426640514777096) (lf 548869)) (node (lf 1826977) (lf 113262784577614) (lf 891813888537444408) (lf 1826977)) (node (lf 15369543813) (lf 131948912214056) (lf 15369543813) (lf 15369543813)) (node (lf 7449960527) (lf 990866691188293640) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731907719) (lf 3424633) (lf 1044909887589253128) (lf 9731907719)) (node (lf 58827831894059) (lf 79171279978512) (lf 9003056064037875679324) (lf 58827831894059)) (node (lf 131405532684431) (lf 138552156323892) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147479) (lf 1004423673115541524) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 107212853395484) (lf 9002812830075578630164) (lf 18143082815497)) (node (lf 64325524299827) (lf 1134986279256850448) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139035) (lf 112163071918144) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007735) (lf 1004411580500721714) (lf 1007735) (lf 1007735))) (node (node (lf 828750302433935496) (lf 138549404860468) (lf 891803992932794406) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 981870487116922908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 860261) (lf 9298239990318203011150) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 122608700719172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3539285) (lf 8560036922513145774088) (lf 1597579)) (node (lf 6509830161) (lf 138549404860500) (lf 882808888305942588) (lf 6509830161)) (node (lf 1908935) (lf 864786790262145070) (lf 1908935) (lf 1908935)) (node (lf 7584211053) (lf 860280996711710732) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476885643) (lf 3473791) (lf 8560036924712169029644) (lf 11476885643)) (node (lf 1433647) (lf 1080943082922737680) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1080983764853276724) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710125199416) (lf 860290894061338662) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 105564055535656) (lf 7748515297854340235284) (lf 12013707411)) (node (lf 65424633258023) (lf 1134992876326158364) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 9298140903429819285568) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 1004410481391730744) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 9002839863767970807850) (lf 14698373275)) (node (lf 12953559227) (lf 119852807651368) (lf 12953559227) (lf 12953559227)) (node (lf 7986798631) (lf 1080983764853276758) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 1099000917913403462) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 7231952413996934955016) (lf 10000343173)) (node (lf 160535408967684) (lf 13087211616) (lf 1098981670956924988) (lf 160535408967684)) (node (lf 12175328519691862294538) (lf 981880382318870574) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 990896930777956364) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093899) (lf 819744752043212816) (lf 9002893890470824935436) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 864770299735310352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 927841584568451126) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 860285396771553322) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371454885892) (lf 819750800632234030) (lf 9003056024455457079316) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 837755299040804892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 13690994772) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 1004410481660166204) (lf 17249050817) (lf 17249050817))) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 7231970451485188653106) (lf 86322065875085)) (node (lf 1564859) (lf 112162668757032) (lf 1564859) (lf 1564859)) (node (lf 66528037642341) (lf 122608834625599) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473719) (lf 115461539594322) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 7305793433487435923464) (lf 13355786375)) (node (lf 1035927981531652258) (lf 702640712478588944) (lf 8560235114981610897478) (lf 1035927981531652258)) (node (lf 121509793849485) (lf 102261024309300) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528305913909) (lf 860285395295158292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301723147) (lf 107212048367632) (lf 8560036929110215540756) (lf 5301723147)) (node (lf 11289920815357227335731) (lf 9298086833846011674640) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12618104422856248672326) (lf 1080976073238118458) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 114852675792886373586534460) (lf 1044940128319766570) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10134659209) (lf 102265520603188) (lf 6936804525309719674918) (lf 10134659209)) (node (lf 67624059232307) (lf 1080976071224852508) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 113255469711438) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 891820484734795844) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939732) (lf 1135012670153392192) (lf 7305757431078695960632) (lf 8117414157133615939732)) (node (lf 565315) (lf 113263388508200) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 860288693024784392) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 1099005860212703327) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211601) (lf 7453151213295266594824) (lf 9518817189505810874372)) (node (lf 1826971) (lf 113262784675918) (lf 9002920936257845018680) (lf 1826971)) (node (lf 56630687883271) (lf 131948912230440) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194347) (lf 1044957718224109576) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 3187075) (lf 6567707499954620760076) (lf 1138699)) (node (lf 12550791339) (lf 783705503489703952) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998018190) (lf 113256140750900) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986667575) (lf 105013293449236) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 107212853477404) (lf 7453313349478921994260) (lf 9731956877)) (node (lf 4094107701) (lf 85765396955164) (lf 4094107701) (lf 4094107701)) (node (lf 8191345281055680184474) (lf 927847082797678656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 1004423675128807474) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 112162401181750) (lf 1044926380263669798) (lf 3959660571)) (node (lf 1548349) (lf 1134992876326617116) (lf 1548349) (lf 1548349)) (node (lf 7852564549) (lf 138546787303508) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 1099000917779185732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3490135) (lf 6936741458422261956616) (lf 1089541)) (node (lf 12953329821) (lf 13087014998) (lf 891816087560699964) (lf 12953329821)) (node (lf 1613961) (lf 95665565106222) (lf 1613961) (lf 1613961)) (node (lf 16175194345) (lf 1004403881369075724) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 89620667195420) (lf 9002812825677532119052) (lf 1155085)) (node (lf 11142112669538808283150) (lf 819734302790434832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 8053850164) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 1004411579695415334) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 10939433000) (lf 7748524305053594992660) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 819740897712701468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 1080969471739166784) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105473) (lf 1004413779926663224) (lf 2105473) (lf 2105473))) (node (node (lf 18143888187405) (lf 927848738104918074) (lf 8560136020396645777450) (lf 18143888187405)) (node (lf 16980091067) (lf 138546787024936) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 1080983764853325914) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 1044946177043005514) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8117396129536604045320) (lf 13221666949)) (node (lf 56628003282983) (lf 131954482544752) (lf 9002920942854914785348) (lf 56628003282983)) (node (lf 113813212455051) (lf 1135002771931168814) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315699) (lf 1044912086343999500) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 878307490117713936) (lf 8560280119092047478796) (lf 10537279629)) (node (lf 1581201) (lf 927853683088670736) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 100063611879478) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 860290894329774122) (lf 2072701) (lf 2072701))) (node (node (lf 85771907383428) (lf 112161864310830) (lf 6936741474914936373286) (lf 85771907383428)) (node (lf 66524279136309) (lf 918839887569354780) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 119860458373206) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1004418178241675324) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 927848738507571264) (lf 9002857882564526833714) (lf 121508719730843)) (node (lf 11806208975238779568160) (lf 1080966172666970152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 127558314950719) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391803) (lf 1099000918718709842) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 8560172030501967134728) (lf 13355901063)) (node (lf 3825541159) (lf 702640714760290320) (lf 9003056051943247773766) (lf 3825541159)) (node (lf 112713499443340) (lf 112163071459380) (lf 112713499443340) (lf 112713499443340)) (node (lf 112434676557187077582389300) (lf 1004403881905946644) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956871) (lf 89620667072540) (lf 6789167512429386874900) (lf 9731956871)) (node (lf 133603213631667) (lf 1080943082922999824) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 8855364999165921312826) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 93465736896554) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237129) (lf 13691805748) (lf 8560118003799113007142) (lf 1237129)) (node (lf 67623924949035) (lf 927827290917290012) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 113257751412814) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 1004413780731969604) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 13691805780) (lf 8560136028093227171896) (lf 270363)) (node (lf 1614019) (lf 131955086458920) (lf 1614019) (lf 1614019)) (node (lf 1126030764498567338) (lf 882810539452432392) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3260741) (lf 134155384815724) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 666607518889443336) (lf 1335429)) (node (lf 1564815) (lf 13086933076) (lf 990893080339775544) (lf 1564815)) (node (lf 12027736550504384708614) (lf 131948912312360) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943823) (lf 1098983321566609416) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3416479) (lf 7305577262904345001996) (lf 5033385995)) (node (lf 15772115115) (lf 837748699420852240) (lf 15772115115) (lf 15772115115)) (node (lf 7583948817) (lf 6443139124) (lf 7583948817) (lf 7583948817)) (node (lf 66528440393833) (lf 1098959680724262932) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 828743702544842772) (lf 1204243)) (node (lf 4094074901) (lf 112160655343644) (lf 4094074901) (lf 4094074901)) (node (lf 1810525) (lf 981890277923520576) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 105015306715186) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 107214598209590) (lf 6936777505910978658346) (lf 10537361555)) (node (lf 33539064504349) (lf 95663954444328) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 1135026961187029076) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 990900776048754758) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 9002776794681489833992) (lf 4630585349)) (node (lf 1400995) (lf 119857706958938) (lf 8117513251714218213436) (lf 1400995)) (node (lf 1663051) (lf 864786791604420654) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 882782499154460684) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206973497100812292) (lf 105564055560256) (lf 8560117989505461846028) (lf 1206973497100812292)) (node (lf 11745452199) (lf 8043618164838932889616) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 138546787582004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255266907) (lf 1004423674323501094) (lf 8255266907) (lf 8255266907))) (node (node (lf 1220629) (lf 119857706909736) (lf 9002920916466635718676) (lf 1220629)) (node (lf 135802102669491) (lf 927827290380206108) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053652125) (lf 113263388573774) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067521) (lf 1044957721445335096) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 981886984287633466) (lf 8560280135584721895466) (lf 51131384569877)) (node (lf 139101174472861) (lf 100061195714600) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 131949449314400) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 122609103372362) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 7231970428395444469768) (lf 1543577607)) (node (lf 10846928735012546469894) (lf 702640709391581200) (lf 9002956971651933814852) (lf 10846928735012546469894)) (node (lf 129207314800843) (lf 112162400288820) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 122604942622732) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112710479093893) (lf 107212048072720) (lf 1098955282677858316) (lf 112710479093893)) (node (lf 1466419) (lf 1080976070419546128) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 918839889582620730) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 1004410480452206634) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175943) (lf 981891932828155950) (lf 6789203551122010554406) (lf 3691175943)) (node (lf 35737953542185) (lf 8855301932278463594524) (lf 35737953542185) (lf 35737953542185)) (node (lf 843877) (lf 1080983771027472474) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 1044957721713770556) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 107215269314624) (lf 8117459203021131530290) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 927847081589604392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582820) (lf 860268901815189512) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244349) (lf 122610311331932) (lf 3244349) (lf 3244349)))) (node (node (node (lf 22541129293831) (lf 3482023) (lf 8117477194329896861704) (lf 22541129293831)) (node (lf 57727112241161) (lf 819734300642836496) (lf 9003002010946742485066) (lf 57727112241161)) (node (lf 1695823) (lf 1080969471201902644) (lf 1695823) (lf 1695823)) (node (lf 138554908754148) (lf 882810540257738772) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706443) (lf 864780749122306076) (lf 6789203541226405904404) (lf 13892706443)) (node (lf 1089973376620322978) (lf 1080943082923016208) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961290) (lf 981886979791339578) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606975708) (lf 860288695843356722) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319061) (lf 119857706909748) (lf 7453331373773036159014) (lf 1319061)) (node (lf 103916399648939) (lf 927827293198991388) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925283) (lf 1080977167783477326) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 990899682979577924) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 13691543648) (lf 7453367412465659838520) (lf 221199)) (node (lf 1613893) (lf 981897974504865832) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 891787499385962504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 6936606350433440595976) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 6789149491433807593480) (lf 1335431)) (node (lf 2214830097) (lf 13087014996) (lf 1098979471933669432) (lf 2214830097)) (node (lf 1035941177349128326) (lf 1135039055815114792) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 666609717040283660) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3359103) (lf 666609717912698892) (lf 11476770955)) (node (lf 1400973) (lf 79170474770448) (lf 1400973) (lf 1400973)) (node (lf 184725470298128) (lf 119852807929908) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643749955258445950943288) (lf 801731999512805414) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 13086654504) (lf 8117414150532183326740) (lf 5570256915)) (node (lf 93091568025198314593337364) (lf 981870486713860124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605909) (lf 1135012667535818816) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 1099000916571226162) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1080963977066709046) (lf 7453313361573549899818) (lf 12550627475)) (node (lf 68723839311925) (lf 13690634280) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986815079) (lf 131949449314388) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 1044957722384859206) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3277149) (lf 8117369107938839773192) (lf 172037)) (node (lf 160532187643908) (lf 1135026965952036954) (lf 990895279363031100) (lf 160532187643908)) (node (lf 58829979607051) (lf 112161863761966) (lf 58829979607051) (lf 58829979607051)) (node (lf 7718199347) (lf 1004413776973873164) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 89619861667856) (lf 8560136003903971360780) (lf 86321394720907)) (node (lf 16040452263) (lf 7600923328666862616592) (lf 16040452263) (lf 16040452263)) (node (lf 133055068520594) (lf 864791190456238134) (lf 133055068520594) (lf 133055068520594)) (node (lf 16980599003) (lf 122606687453222) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801122309) (lf 10939727912) (lf 8560280123490093989908) (lf 46732801122309)) (node (lf 7010591510958326464662) (lf 85769960456220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 113263388852302) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969249) (lf 1098983324787834936) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 8117396152626348228658) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1080963973643681832) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 122605479125012) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 990907373118521426) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 8117414143935113560072) (lf 4765048839)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 9003056050843736145988) (lf 100617059360903)) (node (lf 8634058123378647646346) (lf 1135007169977434164) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867093) (lf 860278798225293332) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 89619862126608) (lf 6936723450620822208532) (lf 1171471)) (node (lf 63225878454323) (lf 927820693847523344) (lf 63225878454323) (lf 63225878454323)) (node (lf 12544308434414017740820) (lf 864793389479493690) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 114852675792889672658419772) (lf 945860936517435434) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237127) (lf 95668451344430) (lf 8117369124431514189862) (lf 1237127)) (node (lf 12953526455) (lf 112160655704092) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 138552156323936) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 1098983325056270396) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730837) (lf 107215269396544) (lf 8560280139982768406578) (lf 121508719730837)) (node (lf 12953526433) (lf 105559559241768) (lf 12953526433) (lf 12953526433)) (node (lf 7449960523) (lf 860280996443275272) (lf 7449960523) (lf 7449960523)) (node (lf 3440961) (lf 127556167499880) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740061023700435124228) (lf 3342709) (lf 9002956938666584981512) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 927820693310341136) (lf 1044950569519480914) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 13690896436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16913440996) (lf 1004413777510744084) (lf 16913440996) (lf 16913440996))) (node (node (lf 7600842263877932630150) (lf 927831143905607708) (lf 7453286327881157722132) (lf 7600842263877932630150)) (node (lf 3825639475) (lf 8855419019271705673744) (lf 3825639475) (lf 3825639475)) (node (lf 121510733439179) (lf 927853686309896256) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204125884) (lf 882810542271004722) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12416458889) (lf 131952334995508) (lf 9002857875967457067046) (lf 12416458889)) (node (lf 138001260109995) (lf 1080949679992766492) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 9298140911126400680014) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 1044942872669577284) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 131955087138928) (lf 882806689282687032) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1135020364117164072) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868452) (lf 1004413776705437704) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162443) (lf 9002641686692668473352) (lf 3162443) (lf 3162443)))))))
set_option maxRecDepth 524288 in
private def p38120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21440df87898fce1e229f3c22927cd50260ca86b9094e13eaa03c231030d501636083868c1f1844307857ca8070f240b0833ea803065c01653ff8446149c9fec5470e76155434e93fb9096221e4448886a7ef151c11185270aa906e69fb93fb036e06e47f853fba02606cc7fd53f98b62175a9fbd0091fee06d482f53f5a286496c266927ca7e71c4438c86f6a7e30f9c020814527320ffa25fc651097d4fbe3a286f8a31343ac8c484cd23094fb674c8fcf099a3e3a9f5d1252476133491444bf826612fa9f4c5271ab94f9e2a387430aaa4d1c1ea53e58322129c27c53e387e617b42be53e1854a0adc13382650ada006c14d52f1809a4bc21c4c3c707114f7e0ff8209030d1ebe3ec87ae8813118c20453dd840e08540c353db845608240f353d9825213029ebc06504d54f562a784baa7a716e42da872ca7a308ac0c353cf87ea04a425f53cd8d820e22674cd0716d20e4c674533b8e8a4cea9e5c74707c54f261fa84bea78f168402d85cf01024f164328767908a1d9a9e1c161068949269248479249d4f0611a85b104cd4efe07082b4a77b08b41d8853727710e2e1e3838aa7770f1c360838aa773066c0f453b78e62198437053b5a75a4eca926c5dd0bc6493230cc61d0c3215f21fdc3e707f54ece048828ca76316141ff53af8bba02449c3828d275b4b543b553ab8e661b82963c3eb0bc64b1c9d353a9807a10029d3c099051910062c58400a74b162c2ee83e7012200f414687a708011fc642287f0a747046c01f831d099e4bb49d0d2e902894e7e422877ea73b18c4317872ca7371bd433c53998fe61e063ec8780a72f4e5c26a84c920fd4e5e83d84cf21094e562b6856f0d994ace2dd92b2a72704f40df53918e8e1bea9c7c60507860384159538d8e6e0f4a37fc0db019e031437f806900594e2e1f3858b07f94e262c4803526154e1e048931ca70b162436b85fca70716342ee8091261e0a2c9c0d2d50f254dfe1f88551083d4df604c828a8f77223c3dd537b84624de60798114a6ef09e41389168a6eb16442c69260898704cc261432f87820cba9b9c03707fa01f49b8c7630fd54d0e1de9342a6df00dc1fe536d87e201ac07e841e84d308d403882bf04d14dae19992b2a6d300b40b182f106854d9e050845aa6cb06740cc845aa6c712642498acea6c31f6c3d8c8a10f614d7e102821702291e1644b8784a6831a249a046bb8d7a1aec2be535d8bca18829adc23504d14d66050845ca56708d495953578bd2117422c80250d8615f29aac5950bad4d4e35f85350df54d460c884fca69f181412582b4891b154407e848ca69b028422f534b8a6a4d261dc86fca68f1f8c426c84f10994d161e08351268708a41eb53418782092c30282b503f20cc299fc6b9032a0dca99ec3c70d924cee307872ca673194409982f883db190433d41eb83d607fc0f653138ac24c4c2fe53378b0e091299ac2712667090c998c07f265f1e543b1c8910ec54cb6093932b8096076c0a7532980b60202993c7930fd2217c12283ff0cce173a992c7450ded4c8e9808796a64309f412147578f2e1d5c3b7931ca63f1b542fe531d80624c6e08480b6a6331fb4436c62d0eae21b42fc53178e9e1fa298ac561262721a44478852a6231b5426a8672a61f00ec123530d8bb617e2985c319048d4c262ee85f8a60f1b5c2fd530587fa17f4981c7ed2603220443652ff86324bf636b8672a5f7168497cc62d0b991e9e97c87a68fff1ffc97cc88f0fd14bde0b9816704354bd62c7804109ae1002979c5790ace4bc62348408a5df193c36582faa5db164418e8246a5d7088c0fe85550f1622844234147828e4ba63cc877d90ea1df2973c7ff111e1daa972c1b501794b8e35f8510a5bb0fcc96e45ff8b620ce4036826a8bf717fc2ac85faa5c305d40b4821aa5bf176c2fe52dd8bda02ac22e52d78ab61732091c1250246086a3cfd2d70f3d123630f848ca52b154430f84908dff071c0e880c50436048c94a46fd8dfa1c3c37f5295846a037401681c703a24a52957c239255d4b2e003800325954b6e2a8848c8f471e8c3fdc8450ff54b0696087a6a5b3223c3ff47f587de10223a7c74f0fe94b5e447885ea57f0fbc95f52d5911e1e9a969c023029d4b463fb8800a593177496452cf800620762ee828a8eb31d6440e52cd800e0004430c5a108291d4e3a988608f7f1d643df47f78ea61fda965c5db08894b2643485fca58f1114962c75d0f594b0e3ff92c1911e21a23d0c8910f414afe2cc8408900f049c0a7475d8eba201a3d4c7a111221ea295ec7390d414aee447879e8f7b1ef43d5c8810f554ae6094814e8eef21dc3bb416382ca058c01652b782be057401652b58d7e067428852b380e209aa958c54f089612321eac3bd07a9330605182b9053519fe09382f88cf319fc2b38678978333041ac834b06ae2f02660d2b119820d345f152b1869e0d6c5d952af824e191c17c52ad840208240f452ab8332067422f52a98e2e1c540e581d504354a9e101820b03d14a9618c9218a54713442629212a54308d42b782ef04d94a5e94c9297062a0bfc8e7529f8e2e1c3c14a838aa5330c3c94c529d894e27c294dc7170e1e066c1c45297a52e4a6618c830523894a5e8de830b23e54a56036821aa51f013494752938096053a948c035007e00ec7f8528f88ca1022946c22907a5) (ReplayFast.packedGroup 6 0x21243e6878510f60dd41b981bf03821b8c37093570122177431c81190bf221a496a87bb10a60a2c174868d0c162162a47c1610685523602580dca9171b140cf82f3071952264188782a763118423747898f12227264dd3b107722cfc6578c9b29114ec665b8caf27625226657838f290f4f0c9f38c78a90b052c01654838b625206032935aa8ff1854319547d8b624d6aa3dc73707a951e60ce8512a8ef082c08a54758322148ca39c6af09f951c62258512a8df02349bd546d8b1a50cca35d3230bf951a6225848ca8cf069c3658512a8c732cc6429463195e51962498c930462034c0469378a8c72aa4a30c499195d517e110945d8e820f52a2dc1ed0e5951663a183d4a8af0704a2ac785109250daa29c2a308e9326e2938c9aa8a3034c23a544f8d7e144aa26c2d31551512e0c886af2893129c27d544785a632caa22c60d05691d663ac87eea8871abc27d544190f62122a1fc0d103c950f61fe94238fe21e3aa0fc47508de112c29e540f90b2211aa06c19d1951018e0308063043550263ad878ea78732bc16793c2a7cb04dc0c353c3a7862aa29f0c1fd10b94f0e168849919654efe309848ea763149464d538d8c2618ca440c6af11014df639a8529286d4dce099865105f54dbe0089369803a053a9abc6e10b121b8a37fc04b0dfd4c9e2c79326858b0f2c1625351846a4f829a2c3c926d14bae2a392eaa60b0f9c98253418d0e503299dc3c927854cd61f39372a63f0d549a05311806a4cd2985c235283d4bfe2a493e48aab1cec2aa52e580724b92976c58926214b1e2c892fea51b162498f48ab878e508a454c54f281d229e2a49408914b00dc9d848a18d7a4cea44bc099258d10261f98408912b0f0c9df4891877a4e32200c3e70801223e1f3936e9113178c9be48818a924d42430c3e910c121de01f92ec909f164498548458e864d1241cc3f326ad0f5e1de83d685670f0c159444987d61122208c3e90821105e1f4841686630f0419842b587860ad2157c3c3055d11161f58444865b0f04196432b87820caa158c3c305611f9e1de928c87a70ef41e943d1877a0f421e7c3bd079d0ff61f383fc87f30f9c1fc44b387da12ca209c3e9082510561f4841489630fb425844b787da12da27cc54909f113f62a484fc89ef152427b47e58fce1f923eac7e70fa91f2e3f387ca8f731f9c3dc41fd909e07f2412c84f10491e1e42787869017213c40547d9909e20e23bcc84f0ef1003e3ec800e8f3b1f643ce47738fb21dca3b4c7d90ed11d6e422875a908321144204815908a20523b8c8450ee11ed643b87b49047222441147c191121f02416c889105921ee44b88949067225c4194821912e20823e7c8970f9d216645088588ebf22843af4831914220c2414c8a110511f3645087cc8f8722843e1487590ea21ea41fc875107d20f6440883c9023220440848039102200a3ebc8810fad1dbe440876e901f22444074853911e214a3a6c88f0e99206644788188e1b229c38648a391561c3244fc8a30e192176454870c90b722943864859913e1c322b0c8590ac1215e42b856090ab21542b0485390a615823c8c85d0ac11e3e42d856083fb1e440fe478d8f1e07f23c5c78d03f91d7e3c581fc801f1d7c007475b8eb6003a3aac755001d1d463a8800e8e9b1d34007543b8b124c2aa1cc04f0fe90dce1df837286eb0efc1ba44fb8a9213ea273c54b09cd13ae2a584ea89d3152c27444ed8a9613b223fc54d08fd110e1f58442888f0fac223444187d6110225ac3ed096950de2a38554a83308a4a0c5405878e5012971c54f25c54f2e1e293caa7af08d49eb52f187de4bc29f1c23727c54f361e393cca77b03449de53d987ea4f629b5c5bb26d550d63a19342a74f178c9d3536587e64d929b3c3f326cd130e32884c2a69b0fcc9a652f587ce4bd2a19c58d261d4bbe11c92eea67f0efc99f535987e64d62979c04d25e54ad629a92b4858f0f2c16344918aa21242947c3f3251d14362a7850c88c30fcc230445b87e6116a22cc3f308b119fe11c867e8917154424544898aa21222247c551091d0d061e48340868b0f241a2434787920d1a25dc3f509750e361e3838c870f0f1c1c34385878e0e12135c23504d5099e11a826684db08d41364cc1846e330217ac23905e90be611c82f8897b0fd425e4265846a099219fc3c9067d0d0e1e4834285fb08e417e42f784720bda17dc23905f50a6e11b829a883f0fc420f445d87e6117222fc3f308bd13061fa84c087c70f141f152b18c264ac228ac54f0a2914462a785108a1f153c28745138a9e144a955c3f3255550761f8941ca7ab0fd49ea533984724ce22ffc2350bfd50c602792bea85f165433b42698b7609a2a16c1c9043550ae08d93f0a85316542eb94278ade19daa12c7c9105f213c41747c591121f12a11c28f070950860cd81e2a31319c443ec3ff0fe221f2872c11927e11dfe8729188829321143bf8148a83f01a407c935a858b1cb4162821aa83b01c42dd841e81f303e407a802c87ff0f9c1ff541b8ae200849ad54198a8e1d0c2aa529f83464a7a8c0c393282d12fe1fa84bea1cb506487284d72301506626784cb21c1505e29393e6a82b063c0df5413899e4942a08c4d7099e494aa07c1a501da086aa06c73b0a96502425388311066228444b8847105615540f884eaa8171cec29393f70446)) (q (ReplayFast.packedGroup 6 0x558c6115567a65e090aab2c54d01d607f2ab1c3c907961fd40088264aac30f241e585bb00e209b2aafc3c907964f02aaec58d048e4c8c96f555b80360372aacc3ff2a4e1fcaaabc7930f361e5c96c87712602111405b84970bf155562c9955380865546123954f8f361fc41fe554d8b2e50e2aa5c5a10821552627f934caa8f042403f55458132178c223554381264c72aa0c62d0bf154fe2cc92f0aa7b191433a553b807e0512a9cc3c7079254de099865105f954d602687f4aa674c042fb55319d6602daa97c4ff0a8154b632382f698db0e4c6365529a98202eaa12c09101754ba6367867c9d830d9475ec5dd27653ace3b787969d4f07749494ea3a84a0cc2598cb3316620e545a04e9d836a2ce274dc5a100b6105a72fc03f1c470514974824498470f1c1e48c231d3a0bdc99c929b0c8e3acc72f93a31d81317e1ae808698af0f241e2836098470f241e2952907923a8c1e58c23078e314ca968c571d4e0a8c14e8e231d7a3a6c01d9433050e0a143cd87970ee24c041e383c50bfa02ec36781ab0775315e1e483c518aa0f1c629871f0e2e0e3c1ca839318be2cbc37d853718ad54b62c68ebcaa5705143be8799048d549e3ce8246a9af0404a6b4ea3aa4e0f241e2808706c23a8c1a983551739549ea938e9d07920f14a94c2ff06c23a8aa93c3c707920bdc94d86471cbe0c74760552587920f2ca91c06504c954861cf8890aa3f0efc3588858a787080c10593c2aa3b010ca8dc3f92a33526c12154bb8c9e52eaa8bc68905b20d3c1965515814a026c2375513806a09e42c883152a230204a87d32f0489543602c803701024dc41fd550b834e1b2c2884cb78e6a32daa84c0ed01de00b2a83c18f0d620dcaa82c3af2775540e349834686631a3c0ad8330aa0314a40e054ff8f8a1f42a7ec7cf113d53ee2948c0aa9f3148c2908d9ca8af088c0c8851d28ad53de34386a0825b04c4096821aa9eb0f1c0cd821aa9bb03ec30994dca9e7066c1c54d859ade12545784b09892a344a572cae51b6e2c2424a8d8495cb2b9424c84971b012b96582849315c953c630f80fd091d32be0ad8caea9df4a6c94b54eda6c20acaa64c3b1299151661149458a99f533c56c54eb83364f32a67cd5d09323582a42c6470cf55196112938f0e821ec43ed83d6a8c706442909392a8c3066ca67545b82b61a3c0fe87c9065d513602c825ca88f1f4c0df52ef85f64bbc3288510a8831c649778342a81b036c1d693b8a8030cfc34882faa787036c0f152b185b24cfa94dc12705e932dea1b94410dc132ce1fa83f30a1d32be347832e990b112c6424ca98cd604f48a14c9b85f60d0a649c1a104353216387871318f3144c635c20b25b52eb63c481c08fa71e1c3e94b3f832213ea554c20b0a2526163a98854930702dc06bc7730fe5031e3a987ea810f518ca268b3f175a32dc1158b3f1966321464d8c6b28c6021c1ca82d118f1021e0638b3f045a32cc64d89851306321406881eb254e07a40438114818f32cca318caf19362aa40638cb70e8a516c38f86fa818f2aa459f80c7040608bc6548c78818f2cfc6598caf155212546498c85193626144c1929b01ae031c9e18c79280232a6a318caf044e51643f1884d092a324c64292b11952146ca0c53c3967e32cca318caf1552321494d80c701ae12546498613193626144c183c5256e4f0ca00c20b01f652140f353c38aa2123c10d841b28014a6ea318b3f196632bc24a8c930c26326c4c2898303d64a9c0f4940d217a123c0cb81990212106c016804720bd31ae63580db2771021e0238087299932ce6428caf19665194a234cb3a7862cfc29b8cb7195e326c4c289831552126424a8cb319261544309946118f20e54635819b253618cc2e985d5290e15f4a74c6c9297b0a5c1c55487878e52f294dccaf0a6e32dc63c839518d6036c24a8c9319364a6c94f822b18f20e54635819b078e154464d89851306078c093814d256e00b407d821aa8e3011c031802ca78732bc28b948698bb417c1389178967f31746428b3f195e124c64980d328de2cfa62eccb305a62cfa617c6bf28e12cfe59f8aa9175b4f0c63c8caf093212546598c930e8a184ca2d863307960f242e98c2f18ba0d841338bad06a2092c7514b3f996e32bc59f93c318f20884a3d87e3109a14a4a0c54e78836122aa72c27122f95186a308aa8a8b7326c4c28983092a324c2a886130c66174c2ea86bb28b61be2a30d46105a232caa71c1f5038153862b285750cf5534614a94d0a9bf20b442554dd8836123aa6dc5950cf553661ea81c10f0e1f8aa6bc62305a95356a4d83fea9a7097ca68c2ed0059533e14793baa953063ca5454cd832e066401654a9873652a2a65c645279d53260cd93baa98f166433d54c58e221c6437d54c38bfa53063b988728d7b036c9dc81e90df6066435e94bf85360a92a5ec6c5071252ee325872ca973183415954b7845e4ee2a5ac7530f2952ce3ae878ea96317ac14d54af8d920e2aa06cc9b0a2e146ca0681e8a95b063c1c981c0a8f70e84a3d535787364d5aa55c71b071552a635883748dc70f5437194a790f61f72a52c14d2909528e3b98790a9430674a38549f8ea621aaa4ec24529371e743f954998422061aa4bc163068952563658514a9270334060802ca9231a3c0ad84eca6af1ac40c783bf0a521cd41118547108e) (q (ReplayFast.packedGroup 6 0x3b6e7798edf1dc63b6c3228f7d264f159433d53118bfa1b3c14f86791de53e0e2c980431cc6027c74785d90aca15d4123879726024e142fe92e91d29314e18282db078e0f241e58c24911b1f944464c2586ca30947c18c529f9b0f2c6128f8384962e6a7bec4672a913dde39e86a11e7f22343f283d69d031cf41eb4b2f878e0f241e28c5318aa0e4c5974e4182523a9a6f7d2bb04b5375e6eb85930b1a3e0a6ebd3272b3237bc6eb8e812b3e37bcacc93271bae3a0470e8043063a54e4acd8e409d033a04a9c8f3f099a135c7bb8fcc9e7f010c62b8f7d2b3a3df40218f3f2b213e2e00a802301b93cfe1e383c906260bdc3238f3e9efb010c16d83cb078a09bc16a8f39053e188c76585dd1d130ffc98185f89d033a047444f6b80b209c4a884e819d02315c7354e81aa723a0402182db04de0a8c738830f048a1e6443a8f6b1d2a132c31b92c71d1d3dae16d826f1ce20c3c3238043048a3a3c14f8e630bba16543cb93011c034ba42fe4dd7ab32380470e810105b604446eb8e1780b24c42700c2db1c2e09bc0808def008654e418982450f364e7c3b38f8b1ed64e847be84cd022238027becf7d05b6010c13783131c453df608b8f7ca74354e426b811129ae38027b5c2db008609bc18982450f364e7ca9c8e41023613340a24e179bde010cacc95391ed6385c7208e1d2742567e7bb8e589c2f010cacf808d1c2e567626b831d2b21385e7bb81012a720b6c7e68e17099a56729d0c31d27420912acfd5391d023ddc74a84cb02020b6c0888dd72b3b01647884f6b85b609c47b58e1d0222375a7b5c0432a723dac7208f771cb20c74acdd3a110ed3dde1e383c92a593dae16d827102220f241e283611bcd37beacc953905ae0b6c71a8f711cee00fc7bb8f6b2b364e8412282711bdd4e86267811b2741566e16b8ee69bdf04446f74f8b80b201ea7bbc31d1dcd3dae7c18f6b05463d0a7b5c03f2a723dc41e383c9048e1e4c3cd87990f2e4b549cf887526024bf47c5864705fa0054011959b035606dc06e8f7708ce3dacace829f1da556762ee85fd07364e9aacdc11b02814bf6267863725f956661e383c92535027e1e383cb013d4c9e1e383c925365664acd83c707924c9ca968e94a64f54e4740804307ce0b6c2d18273078e0f241e5863705ea0bdc01185750536398c99388530bba3a3aacdd5992b36010c16d82732a9f553c99b559bab32010c16d85a304e60f1c1e483cb063a0bd417b80230c6a15d4323829b1de6090c1f3879310a617747f5559985ae0f1c1e4959925363b9c18e8e76ab3354e47b883ed05b6168c13983c707920f2c17a929b05ee008c73b86350aea00fc14d93371da61e4c42985dd1f05565e1e583c505a955d62ee928ca64713c42234de3a64617e2611c05b1bc50b6e16d8c230e521c5caba863307960f14ab155958176148c96f559380fe4f142e6558788f21112ab1c0d305a91d5e0488756a5a31dc498e52cd88f24b2c96892ccaac316842e6549f8b02168431685cd293e17e2a92d2d10889308e61195752a4a1ca438b83cb078a4d7c31982d4aabb19149e454d782360512a4dc6d526093f7e36d955c85b7308caaf82da9efb046c1e383c92a720bf43238fcc9ecb4dc41ff4f11806e0ffc9b8807e9e0b1fec3c74e0b84fe00dc7054e4d806e0ff4705c7f30ed202026fac7a707f90b6eab182db0b0e164c7be42dbaac60b6c6114de388f21052667c351199d377e27f84ba85cb016c13e951085c7016ca8842db85b60b8cac482e51bbe0c2c7884ddfab1255841e483cb0616378a172c30b1dfd0b8eab083cb078a0b8c7b28f7d0b4254946f7805b04fa00d4122879b0f2a1d9c3a9807f29ae1732171c2db1e0a0b8c1728df5008609f4ac383fc85cb0b8c31c83c707920f2cac7827d04ca099ca9282e5003615b42ee829b1bbd0b8e7ef95251c160b8c72694332936223a782cf052b123c42782d5891e095646a6a8244ab1f010c65cd54f04890b6e1e383c907960b6c65c8f052b1e007417e856f04cd563e1e483cb04c93c16ab083c907963bfc6f1cf0504ca010c0328de304fa5636ac08242ab130f1c1e483cb1fcb0bdc17a856f1f5f00741364ee7878e0f247c5952d1dfd32e61e383c91fca54b478842db878e0f241e58cb91efa3f7c1f395251c160b8c726888f0fd21fcc3ce943305b60994133801b0ada167414d88530bba3b9a7cdc14f077219f2171d5611f36016c02183c9079656247d78267078e0f2c2b6859d05c63b9c04fc09f05355626ab08729042e0f241e582670ada123c9ac5553812202da65cd589197254946f74cb9997237d6a928e10997332e40218df50e9e37ee3f483fc85cb32e41f382e510aa1fdc6fad56107920f2c13282672a4a014c00d856d1bea37ec22e847710c132e602183e705ca176caa982db28790b96ab083c9079616742d0826d00ca37d216dc3c707920b7c16d8cb885c717741f383c7079202641fe87e910a61d3417282e319715466a8c83fcab171e6c3f8938aab1301d4ab08434ab0300dcac05587806a5462ac2c79d0485560e01a82432b03016c3cd8767010155fe1e383cb2afb17b4055829aaac7308c1e483cb2ac6158c133557b806a0c2c99b5579a96a1732abbc5dd10a555d6aaf8c22aae7178c2225571a79255be00a87f4aadb1d34ab5c793048955a62b6845caac7) (ReplayFast.packedGroup 6 0x3b6c7d9871d0e2a154472c8e5125e23f4c37b84d50daa35c2082c54f097a00749ea856f26fe3e7c2b380150fea025c7f495a51d1a0fbc2618f15061a046431c8fe30b123b6c7d985db07d62bdc402875d100621d43c792ed081e3f4c2348e51012600e43aa4097ab6a195476d8fb307d62bdc6e787270e2a15142a8842f1c1e0b8c74693dd023600cc1a484210c663e7c27284e300b65754404876900fa0404085810515ca003c3518097110e1e2aaeacedb1f6610847cf84791fc6176c2208e5909e23944a9f8fd285c716642178e0f1fc605f479b8421290a3e7c78a827905c51d963b087650e9e4c0420a85570bf90b8e2c6803505fe0b8a974c4931b253d5e084847915c13bae2ba84c09db7153c76d8fc50aa23bac230802309793bae76d8fc50aea4f5276dd5d31dd6153c2a88f571ca24d9c0508fe308ce119423085dd1fa63e042b285750b16131476d8e8d023601041ff87f30fda1e049808145063a17f49748fe89db715442a78f571ca24d9c23280a108c2119c7e98f81098a3f8c2c585750aca574c77585dd02f6383c01b938b0fda4c0476d8fe301b6573c36a867d1fd1573e2a78b831b2e14746ce55cd86be0f8a7abd5d3015e0a9401d8f571d1a3f8c2c695d31dd602442ee95cd0356077c05d8fd30ee621cc2fe928d0d9e19e47f455cd9eae3a347f1858d2ba63bac2ee95cf0ed61dcc3b892d510e61e6c75e85fd28660d8cae655d38a9e1544ae8c0ab0bda1182ae7c03b1eae3a34aa9817b0212383aae6c6cf07760f6479b831505fe3fa478a95cb824e4bd632382fa9eaf3f8c7ab92f52b963e02ae1c4632b85572e09b80af0432081c107842f2b86383c2318fd303ca045426495c98212299297ac03902360fb4266939927513d5e2a781ab036a06cc7e98f5725ea3fa4ae3c6f50a794bd60da8fd30356133cae381b51fa606ac2a7853b036a3f4c2318f81063a4bd2ae3c54f2b8b1b3c29e55c38a9e154422d8459002615943fa52f58a9e01042c792f50fe61fbc3c08875028a19cc08b811b0c6a13047e255c18a9e566aadfc6470cf956f607594b8ab771c7438a81df28621be2adcc17d2b6e3a329ccd39902852bde57b94ed8e4e1c5431953438e864d0c075860d29d92bde57b8d5115ee354c2a884931a6d56de26b84cd1fd256d6ad08fc4ab6301f405a95af8ede1d9257bd5af0aa235dc6d495b1092a2bdaad8c0d30432081c6d355af8aa256bc249849915be034cad855b387721beaad7c5511aea125c57a80d32b5d56c610c82070aa2124c24c8da715bd56be10c82070aa235d46d4849715ea369e04681149ae7153c2a88da51b4e124c6b955ad8e820f42ad5c2290e861abc28d839f2a42529ea5386e0ab53559c04255a78fe61da499455a58a9e5672ad1c4d7099a397472295a18c8a4f52acfc1e30a75567609484bcab370fd4261556d863a0912aabce3d283a3892aa4cb8316f7146c5bd55398d96069c1c546e38e6e1abc3714e898b163a22a88c391061a4cfaa6cc5470a4a197c2aa93fb0d4151de06385cca89b04b49e453a183fe51da950c33325420be2993c5b11c614c8e04993228f9f227c3e78372a6230c2c18e90049fd7024c2ed95569f9b1c843194fc78966002c20b4fb9a62a55027afc4a50a2e3d7a7c1c6bf0a193d7e28684f11a89051e18b81b3028e091a7acc5ed08bd3d0e2c092fb296a090a78bc2b726b53c2e08480bc9df7024c05b4ef3830605c410d4eed8a7206742a14ee38a72150c769c19d0a293b3e004931c9d8f002c0404e718bb65502733c37705f5396604985db0889391e2d0805b0829308e2d08c229c630ccc1354e2d8d821be2714c5a32899389e19982f88faf006c22e43a5848e0e943eb87969c3b00ec01a8ff898b30a540d18384985338a4aaa82ff1851314e2c9804304851e863d08794985305f47164c2789fe4f623c8c5930086091a129c73d07a62234350409f813e094c3c84c258b2218e412282e90f761e4a3c8c2a31c69094e04f82a31c3a30946eb8e2904a6389c08c83090b26010c1f382db078e0f241e58c5918ca30a4170824b048a1e4c3ce879084a704641848c2505b60f1c1e483cb18b231941298c28984b134c26b8e4727363962597c22129b1094e142859300860f9c12582532ad90526090863f0969027e6eb809f1df63d0c7388e310086164c18482470f361fc47ac840102920a7c76741499ce23d6402185931df60c241238797260217742fe86cf09ae19e47af409f9bae0814106809f1c6a38a470e81e30086164c18282470f261e6c3ce939f02911e4616d83c707961e420a4c11907ce2cbc0a48c2706ca30947134c2785b60f1c7e64c2585b60f1c1e583c505c20e4c613879184aa094c3c8874d0bb2023c14d41498232050204fcdd7013e375c77f830505b60f1c1e483cb053e3094769409f878e027c0a48e67060a31941b28f828293164c02183c7078a0c5c6328c730726091c0a4879a813f0f241e28c53013e0d8477b409f9cce135c78e84cd062e164c02182db04de09143cb9301013e19e43678f171c0317742fe409f9e3a3c2c3228ec7013e3c5c2ec85651c013b6e36785fc98a70c146298f83099a135c2698eda9dbf1e6c9cf81409db7164c0218edb1dc6091c3cb93011dbd3b8e7f58fc71dda1914993809e9dbf176c9884edb9db655fc04f94e11f71)))) (q (q (ReplayFast.packedGroup 6 0x13c417144f38bb63a4a171c0af0432081c2a78551084210bc73e8ddb022a3d5a081c09307d6153c9ea84bd0ade045c00e842f26fe376c73e803108f2016c3a887f71c8d039e20680af0432081c2a785511012039cad28103084210bc08a82e31f2a381423c810915ba2b8c28c8ae085c7103440480e7020613cc26380af0432081c210842f1f4e045470d847902120b8a279c40d1012040c2788edb1012103407381032b4a02bc04b8219040e153c2a8817d02f6108408a84f31f9e386c7d384f11ead13ce2a785510d363ccc79584c709e206c623c8d688207025c7de8103035b1a6c0be8f2e82073ef4ad28fa9098e02bc10c82070aa2366c0bd81151b09039e404840d012e569479b83e70b0a00f407381031f523ef4262863707fe1fa442981498aa2168c2d08eb1283a3e4a081c03d012e16141f395a50aa2024c0a48fcf0206134445287f30ed209f49948f95283a543475a4149807a131499187ff07fd040e04b85852b4a3f3c70284d108520ffc7ca87e925b2561a073c809081a3cdc04b95a50ab6039c7d48fcf0126177c2f08103023f05ec7024103ab4a04242688103007a16141ff87f30ee606c43f587531b96151405a81ad04fa3f8c78886970d32015c9f04103807a16141ff87f30ee6040a073c55f0ab620242068f37007a025c2c280af0a8a154426283ff0fd220647e28dc91f7a05ec6ff80e7029212c425a800d0016047c27985531d62181ea0e84348207040c05b41b1807a06c408380b48aa71fa495d803d04ee38a412d8e0f1c1603aca2d44f38a9e154469c40e7807a161426283ff0fd21d3c2a880e71c8e3e4ca0e8eb104ee5432073cdc9098a151407380af08da351a073c60709e61adc01e8585098a0ffc3f788750fe61dcc3f488190e9e157c28d866d0d2e1a6442e880b01ce11fc2a984e51f8d039e0738fd28aa7154c0fe4fc78abe156c7e34fd3807a14747e94d3988da34e2976c1ab1fa7125405a4fc59012103479b803d012e161426283ff0fd220642af84f1096a002c7e98fc502f6386a7e2c7f30ed200f47e24fd38abe10344048f37098a00f404b858507fe1fa440c84f1096a002c2ed87eb0ea6156c0bd8fd31c2a3f8e2c2827d0b9d3f4e2c283ff0fe61da434d817d1bd23f1613e80809e6f025c7b78f8f1e6e1a6c0be8f269f6715442d185a11ebf3ab4a0e8f689c1f06c40838e0f01693cde7c795a51eea131c2788edb8a9e36526abc5511d8a50747d34809901256947e080970e4e1c542a78fd70c6618b46ab8d53094e3522404d5a51f823eb40578219040e154476d8f7b085e108408a88089db702bc1fb846c8f5f15442d185a1095f3adca0e8f98881b02bc04b87af1f663f1476d8f7b08da00f404b85852b423f0404983eb0a9e15447af8d431a8a34d41ff84ad095e10e43f4874d10a6014c2068f369ebf00f404b95a11f82024c39387151fae3d7c253862d0c66354a7afc5db0b0a111c6fdd2d91bf53b6e7e280930e3a3f4c7f18585007a3d7c76d83fd0fe61dcc05d8fe98a9e14842938d549db7568476d8fca9ebf13147af4fe3ab4202bc38e8207041e153c7ba84f11ebe355429285271ab22d8c1dc81e89fa702bc2364fc5ab423ea47d68f6f098a02bc38e87150a9e11cc6a28d470a3614746a695b316bd3ecea1880af08e120267048da71f311ebead080af040e083c7438e7f03ca3a0c74985810bb64c8c40492d90f5e1e7443492df0d9e1b6c73a829d1cca3af401d824306c609ec7c083ba9f3f161c9874f8187b239ba76dc03d07fe1fa43f987ed25b21dcc9808eda9e6f16749bf8f989e2b049c17d4edb8126176c22380932b293a367a583051d623cbc7848333255d035ea1280d70801394634e888710b5383ead7807e9b9f54fc103820f0a9e50c4acf4da7821211e41718adc95ef119c9b34adf80be16a420a478b8a9e154423c84f116e110ee2a784bd27aa00742b7937e85c7153c2a88adf094e2b82085c82d0f150416033937e812f3f8c04b8f810b161c9c38a854f0c660414171810b08763f141fa84c32b42569425e8f151fd23a3408b8805861a4fc221dcfe3012e3e042c58af7095e12b421d8e0f100a1fa41fc48059fc6025c7c0858b1db63ecc2ed83eb25b2111423c8f9f00ce4dfc2ce885288773f8c04b8f810b163b6c7d985db07d6154401b888f0fd24b6422284791f3e507475d80590e99042e0828fe3012e3e042c58edb1f661544004843b1ad635b424c8add266a023470741059fc6025c7c0858b1db63ecc2ed8af72b7256dc79b8e8d2b4a3f14253817b1c1e00dc44782790fd21fcc96c8769088e00240404097812e042c082840f8e3a1c542a784690a7214ec0f086f8820b1c9c38a8633020a3f1457b840f094e3b6c7d98219040e15444028d6b1b3211e424b8f9f1b4e2bb2402c7270e2a18cc0828fc515ee103c2538edb1f660864103880508f2124c24a8f9f15de369e2128114900b086410385511ada12646d38adc881f042c0828fc5012e3fa476d8fb30e4e086438a82070a9e154417184cf1d1a05ec2108f9f0c6611e469c8d7b1afa11a424c811515c10b8e2a8854f1ad2364439387150c664ba2085c1051f8a025c7f48fe31db63ecc38e87150a9e3f4c37b84c709e21b546cb4105ab4a3a3476d8fb30a9e12f49ea801d0ade159c9bf8f9f020a11e404b8fe91fc6) (q (ReplayFast.packedGroup 6 0x3a6470783eb10ae4c0442a87530c5a172c2fa8e8d0daa39ec2078e869b9339946e44edb8a9e154405084609ccb176c2ee8e7f2ba639926e4cdc901ce388404b87270e2a153c2a88ec91cf654fc7438ed11cfe13c4319862d1afa11e42108e7c9da3153c2a8846526cd3b262c380430cd93a3642b878f26021fc42fa865f07f1383e2a786370c723a0cacd8e68818f09fc44780c725f1373e2c095769b973edc2788fca9b9356847414dbf8a4636be2948d9089e70f9c268957526064ea20d6c6671b41039e04b81ad01ce3a4c2ef84f32b4a3f2a2efc5510b4616842ef44f3807613cc70a865904fa19c4436c79b0ece551a279c54f0aa2161c436874f007613cc121879b0f2a1dc43f887532aa60ff42e68f87084a3e8c24b8499082235ec2538d6a89e709ec279486d8076161c3c982430ce209ec70a84f382f23cf2073c4f3035a177404880e72ba600ec04b8587015e1c9c38a95410c6621a4438887325aa1dc43ce82a50516554c12182a7020209ec7c082d489e706b407384f310d92dbe3f987732aa521b62a7855108b215b422d801b012e17742c38b6f10da1e5a5b7c5dd0076161c121867104f609ccaa0809110d24b5414582a726b637740bc8ea489e706b42ee803b012e161c27994250ee621ccaa044f381ce06b4ae98097015e0a9427985dd012200ec04b85870e4e1c542a786330c5a5504434887110e64b543b8879d0516554c12182a7020209ec16a83b507b23cd45b78db50a3a36e2404c3d905a913ce2ee803b0b0e569427a846309e619b698c83fc89e73dd47c78fb307da18dc7dc41ad81ce574c0578e65054a574c01d8ef1012e19b44048ee509e6161c39387150c6618b45b785fb10e61e74121867104f606b25b7c54f0a4614a46d74809812e161cae995a509ea3b8477a880908c63b5c265951d04f609f40d6c1ad1d9920262a7853a89e700ec2c395d30a9e15445b7803b0b0e090c13d84f31d9919b601d85872ba6153c2a881ab101219b4766827b04862dbe3cd87970ee24c0405d808f08c21764aa04809835600ec2c395d3015e1c74103820f03d20e2c76888090f3650cca1d83051dea572c7644809aba61dc43f8880908c60ff476b48098a9e154422d808f017519b60d5803b0b0e574c2a7855103be3b94279879b0f2e1dc498080bb011e11842ec85650aea17f494686cf0cfa3bd2279c03b0ce206b60bc8de0829355e4121410388f22b7a073c1ad01ce040c33681490bb6024c1f5803b012e1604ad28439048609ec13984f316de36a440481791e6536a62c08d571aef39c469cc47910d24b6472c48098c6e20225b7c5db0b0216842e185f910e21fc41fe8fb3084a05e479548098b023ee2279c6710b0256942a785511c0a386c6ee8637287650746f68df903be168429e86cf262506b607381030cda05242ed80930076025c2c081ad0873153c3cd87970ee220220d6c0970cda05242ed8439015e06b4237443989ea16042a7853b0a7206ac36784f310e617f20d6c66d012e160401d824304e609ec33884f50292176c04983eb2b4a02bc3938715009e373c2cc86330d2e06b40d58537017613cc33e876b10e618d42fc85c310a506b638e8215041e1c8c0a78179024e3a941c4834326a1052601d80970cda16040d684f50292090c21c94328293025c3cd87f1029237fc5b7842f1edd2dbe2c083fc82931e543a9814915c3160413e92f8835b025c0a485811f7a06b47a58ae11bfe09f43388ae38f2a1d4c97c41adab4a3ea431b85810dae50ec18c879910ea06b43374ae1ab4a3ea47de863707da025c0a4858102f23cbc13d829d04863b74abb879290134c0405d85fd035657123a8c5a300b209dc12d4699a9824c7234bc5811bfe381404985db0c5a39c4434887125b21dc472c84471df612546cc84a71b5119b601d866c8ce3161c990466d82f6385404b827d0b0e090c3cd8767010219662a8805b00b2177e7d1941d1d7d13d60ef854f2b8d13ce01d85870ee61e7405d82431f3e024c21cc27b04e63a32206c2290e860f5c171d3472831040e04b8e7f02060b8c73d8585007a0ff43f492d908f2396474942e387d6025c2a987270e2a153c2a8847905c63a4c31985810bb618b472c8d7d1aee200496c875d08061d4c434878f1ada172c2fa8635095a196436793d50cea44f2171c2e3085e376a171c0af0432081c2a880750212045456741039cfa040c2108e7a820739fc08183eb012e154c2c2803d07fa1fc474985db081a1e3c367863527aa3a0c25582e2881b1fb498085850bb618b42fa42e381ce39fc04b803d0b0a0ffc3f492d9012611143f9877307ee02bc39387150a9e18cc237862d0a7e4bb46ad41039cfa040c73d84251bb602bc04b872704321c54103854f022a3a4c31981090c5a2bfa081c0970126161401e83fd0fd24b64279844681cf025c2a8840d01ce3a1c73f8e990b06040c73d803d09a20ffc3f9876905c639f4a0e84291cc2376c02c827701010b8e74c8e871cf613442c1803d07fe1fa496c8093015e081c10781e505c611e422142e38aa613442c1803d07fe1fbc43a87e90e9e0fac6df85450a9e13c427a8e8307ea130c734863905c61a5c34c88530bbe10e442e882f0cda139c275805d082919b62a88d750a3a2dba2a9c5510b461684730941d1cf90b8e31c830b0ce1040e04b81031d06) (ReplayFast.packedGroup 6 0x4f54011857508c21fec26a8e1b1e3e3ef42c3827d006a0c2423c85df04891fee7ee8e091f5a3c3c13e84792af6177e723859f8ff61e6a259ce0900664ca2082c02308c1031e2df85df10ae031cad2928c818f16fc2ef80e71eae04146fc80350b0e050c1f680c71aae18dc4c2859f10a61e4c8728f8106323f14259459f8bb23b6c2cf8f92930b1544a0e80c71aae18dc1f685bf0bbe039c7ab858702863afc21c885310be2b8a21cc5d90bb63b6c75840c787da177c06385bf01ce3d5c61289851da253b421081051bf200d413e85870a9e3e8c21c8f9309e218b46c94c258bbe031c0828df904fa161c0a18551114a1fac3a98ae3283a4be47d14ae3820a37e413e858702864be475f49858aa23d7a3d7c1db100d031e2df88570b0e04146fc81430aa21ebca0e89851ed2031c7d149858b7e039c7ab88572b4a4a342a885870f5e507457183ed020a37e401a827d02860fdc76884391f463e4ca7684f10bb635cc97c84a913092b8e6ab84c709963e642078f688f5f16fc42b81051bf2050c3d78ead1d7e031e0be80c71f711ebe2108eae8bbf04146fc803504fa161c2a887af0bbe4a3426784cd0992355c21c941d08423ab221ccf691f3254fcae18f571f263e8c12180930bb610e22efc5df0a9e0fd426195a1097a4f542598d57003a15bc18584d5184a135c9bf8f9906423da475792f304da3d5c15382b71f464e0c76c47af8bbe04146fc803504fa161c3d78e2289d33a8c27445df823604642ef928d0ca212ca3d7c1051bf20c5c18983091f7212cc3d783d91b823afc57181051bf219c601a867095c709f42c3814315c5370619983608f5f15447544145aaf20912082c1451eae10a408282a31e9105162148eaf020a3d242c380650b7e039c7d1829d1db202442ee954110d221cc96a879d05163e7c15383090626099425983331f7104160a28f57020a15bc2df85870f5d05166e08429020a15b40a18edb1f26161c7d18e7110e621ac3ce87530b9a051401f8317048d3706214862d1f451ebe07385df062e00fc0d9877d9dbe091a2efc54f022e046c260928c8b3f176c7d141458b7e215c13d8dc0820b0514259877d1f72041475785bf0b3e177c18780e710ae3d249968f568b3f04142cf842f1ed1167e0a284b30efa3ee413d85870086553a0a2c1051d5e019410a872305ae06141a1826a828716fc2ce85a30b42050c6fc8105028a215c3d784b30b3e37060bc8fb88f5f16742d185a1028637e408281450efa3f8c7dc477d820a4d420a2c5a30b42050c6fc81450b3a3abc2efc309062612cc9918fb88b3f0bfc0a2455386660be400e8e30828716fc6e3945b0b42168c0a1877d1aad12ce2a892ec828716842d18dc702fa154c3d78fb3006e37042cf85570aba156c2a295a10cf24a3436784cd02360ffc3f487f30fda20643c08769260212cc25a8143032246242e185f70bbd46260428081043e015c02a810b09d9371e2d085a3028a085439185510b7e3ee46e38d572312215c17f8fe3283a0d1498cd2af1d41462603a93188f5f05142d085a308421ebc7dc83131fc705142d085a30b7e039c42b8f5705fe0c3c783932d1e91371e18a81448f5f16fca2d8421028a16842d1877d1aae166433d864706123c1a3bec31d028b16842d185bf1fc606146fc945b0b42168c3be8d570b3a371c7d984211d5e3f8c2ab855d0a9e00cc87287930f361eec9cf9189028a4a34a4e84bc828b046c26781448efb371c7d985a10b46155cad0842f251a37e408d80330f5e05143be879921cb09f412247af8b42371c7d985a3085e37e4ad0928d04fa1eba6e3c5a10b46526c6e384d7099a4c846ab4dc7a93616842d185570aa2371ca0e90e51d425704a15928c9b8f526c02085571fc616842d18dc71aae0ffc3f487bb0aba1674757918921ca3c1c32382f9293b0074135518986420ccc783811905d1371ea4d8041231137062a88dc7283a37028c4c5570aba4622a4dcfe30b7e516e0be8856a31346241ff85c529394d46757932380ca38c2990d5a125193aa67a4941d1d514c760ee853aa5db3c1ca0e8ea09fc74bb498c8fe28f5f10842d185a11bf200cc2ab84c90f5e54fc1228e3d0f3604243b38084a51b154475a941d1f293f8e7f185a30b424a3438e87150b7e039c42b8f57024e012c0a781db03ba1bec33c4fe38b4616847dc92ed1bf209fc6ab869b006a3f8c2ef5319826e4f72976d28d2b8216842148f9502f6154c976803f0236155c0a2877d0fde10bc1ff8fb2a5db13342178fb2a51b4a3410a8723068616842d1859d27ba10a49eb8eaea51b085439183430b4616847dc85570b3a09ec0bd8df9006a09143cd8767251a3abc040805304d54a369bf8053010137e62a88df9283a37727f1c557048a1e543a9862d0ba13f1642b812701ce3d5c18a8fb91f8a3abc7a48fd386663f1e1ec83609f8b1544a0e932b1d513ee62a88f2b283a3a927c0c27d2af53d5e2a895569e6f00d402c8f11aace0202778d2bb0ec13b86139827d1bb93b7602195909d2756940be8f3305fe0c3c786932d1e9d3a3674682ff061e3bf2746cf23060a3be273fc7690ff939966b485251afd383e0bd843490af215c7494dc986660bda42bc0970b0e039c710854f0aa239946e48e9910ae39fc9b38ed108ce39ec74380432935215e6e480970b0e039c7108e650aa6))) (q (ReplayFast.packedGroup 6 0x3c13d81af0272047c0a382e5085e04dc103820f04fa37546f483d91b824e6c6f281e51c120c2474e42e584f60b920a3c05d04f6051c172c27d0ac237ca0a3c27b035e047cad0800f1da254fc21781471fa6031c2a7855104fa12ac7048dff1bca13c423c8309191906be2df80e710ae05f4717814789523cf208fc05d04f604e408f813700ba56840638207041e09f425585611be637b4768953f1bfe38240f381b70f15047e2c3827d007e568408f842f1eea3d1c71c811b028d047e702811b035d017602e811f0b7e0b94312840f0c560b9402e8585027201041ff87f30f3a1efa315c17b10ad18960638585006e5632207c5850b7e375407380390f7e04e4a6a42e584f601761728585001e16fc207805d02fa215c09c811b0c4a3f4c0c293f104fa0c246f246258b7e01740be88570082161409c82e50236103c08f827d030a06be6f681471ba901762df811f1c5e039c01c80c70b0a04e41ff87ed26021fcc3b987e925aa0b9408d8dc307d2050c2a281471e463cf414e8ecd1b9e177404893a52aa6509431d863d0bf20a2c3a6818f035e18ac31280e100ba4f82207c11f0b0a16fc02186971c5e103c0734697808616142df817d10ae103e09c951a85cb047c2c295a1001e16fc72280e7007204e41ff87f30f3a0b94799840f0b7e039c01c86970489103ead0827d081d0b962df80e70072161409c83ff0fe61e7413d80390f7d047e063858505ca047c09c804107fe1fcc3ce87af04f61efe18982448f5f031c172811f0082161409c83ff0fe61e7400795a11e6612ac8728697861210f478644ab9e66103e0c28e04823f16142df88572b4a05f479980431d2609ec1229581023d0b9606385bf081e0b9442b817d1e7a09ec34b82ff061e3c6c9968f5c85cb103c2c2800f0b7e04e402083ff0fe61e04172827d04f612ac79e42e5818e1614020813907fe1fcc3ce800f048a0c4c18495a71e7a3c6c1728e148d2f16142df8857008609143cd876702f64ca470a44ad8e76515a207c5bf081e05f442b80410b0a04e41ff87f30f02003c25684aa89870c2418b8efc895b031c020858502720ffc3f9876904fa4ca221ec71d041e191c1998dc105f20bdc1ec801d087912ae0c2817d10ae046ca9d8317061237b47e98de4881f103c13d84a98e4e1c542a885bf04fa37a4088817b0c66215c3168139087335b46cc849515dd103e063840f008616141ff87eb0ea64bea207c0c70b7e04e426288570096010c20784391e6a0bfc1878f0f0f5e3d4a21cc04b09ea07744038e8c881f16141f48143081e55ac429854f095212ac64f440f8b0a17642ed8edb048a56040bd8dfe801f031c1f48143042a1c8c2df800f01ce215c71295a50b0e3ad425684c3081e05f4752834504f64abc750863f0d2e3ab402182451d7e1e4c21c88528d2f16fc007885701ce3894ad28eb50986103c0be8ea504f61c9c38a854f1da254fc75886331d6e3afc278862d1825103e76284cb098e3ab42078eb6898716fc007885702fa3a9413d87270e2a18cc75f862d180d12b62568ec5062a05f475244ad842a1c8c0be8ea5068a0bfc98c400f818e04e434b800f1d5a161402183ff0fe61da49f883131d4a06146ee8ee12651003e2618eb50d2e04e4063842f1bba00cc2568eb1001e160475f44ad9bba04dc10c8207041e570c7688eb703ca389408a843f836a5722007c05b07d2050c2a7855108f2359c6b48e47095a1ff43fb800f087e2152261c139026e031c10a87230a9e15441fa84a509860d1c3df8ead085e4f5425e93dd0aea008c1a484611d6211e46b38cc50d1e056c75184ea8f7f153c1fa84c31d421a5c09c85852b42201476246978a9e046c08c8eb52b363a822efd53f081d0b9638e820f00ca0ccc718836104ca15bc17b83d905c9158621781851e4d12ce1479504887b0994172c2b7071504e609c843d05ca0c5c25995a109a613347e0939b1e9d12cead08f751e8e13249cd8f7a85cb10f401f85870272031c259856105ca37ca2b0d5a1007e161c26682e51c0912ce21e95a1007e161c25984cd030a3ccc13d8cb8896700fc2c38139030a3c9c13d82450f2a1d4c0a185cd0c5a3e1a21ec03f0b0e04e406383e90286153c2a884b31d5a3e3c18e84cf1eea0fd426184bd27aa3c0c08b8023003a15bc31a857508c23dbc21e8df327ae0c849ad82e90f7e158415b85e31dad12ce2c38139026e031c1f481430a9e154426b93ed1d8a0fd426184bd27aa3c7c08b8023003a15bc31a8575061211847de84b305d20c84135443d8b0e0fa402d90e50f261d3c3a68853087a391a259c7bf0ac2176c7f74139818e04e42b393d50b321fec20795c30bbe133c2594139885e04e22efc5871c8a3ea46bb8fca89673ef472e8da91fdd04e61fb8137018e12cc97895c32522177cad08139026e4a446ea8dff1c3638542c38feb10ed177e09b92912b861c9c38a85bf0bbe375431986971c29177e09b92912b860fdc09cc05b0a2e0fa40a1858704fa4ca49e387610ed21d8c3a788670f2a391c20b85cd21ca1a1c39c831d062e0c4c09c86a10e9a222c41284d90952214c21e8fbd27363d2a259c5df09661324702858704fa00d402d80810ed2219c97d8fca896738242c3827d09661da443392fb1fad1fee3fd8fdd099e3f023fdc4d509923f3a2efc3ef0a9e154426195a1097a) (q (ReplayFast.packedGroup 6 0x44aad55e38e6234b2af0c2ed0775577e89f830923bd577605395c6abb72d5466f839b1a5957662d9841eabaf191c17c4ce181e6122a5a4cb4918ee33841cb8b56abab1cec39e8d28a20b0c2c88253218e7a4c82ae4c0ef00e54cce01a9332ab8f179c14d55b98ac656e25a6c391073a0e7c5a655bb9a0a340c2498cfeab73159431055b78e6e36eaadac5231aa94bb62c592eca3130e7c8c455b39a3234b463a8ca916a92d265a48b3d072631a25a4c39d07222d22ac6c7290e361c9c389958cab5f0e341dd45e58bca1172ad4c09d0136086a6e1cdc314f9569e008801301fd567e008814eab2b0b646575591883e10d2ac6d3d304d9561e29392f8ab03056c97540b98a8e02e434b4cf78d5e33da975c51d03224baaabdc3f52a1628faa2ac52928aa3b7aabbc5bf0d4955d611c8346aadf0e74a31556baa7214eaa3bc35928ed559e2b785750c415596a42834282cb0d0c1a0816526b51e262958788aab3063c1cb9392aaaf08d411c8340aa9f4fec3515447aa3e1ac41cd88930dc13aa62a58ea90d5e227e419889ea6633a741cd818f288d1c0e01a93310ce1158630d85608d4f1cc432f86a08d471a9c38186a2aa930e5435895478cbe1b82aa0c0ff043554ee1118a5eaa6714c4289551b8cce1984605550f8e0e4edaa86c4a50a2935966b28667190d1e263708789037d541e3358086aa03198432f8ba28dbf221c43d86610dbd51e629a9478987730fc24a8c3aa9f3008c00e80fea9db056c27554d98e76307273fc05b1d3639fc03f46df8dbe1c1c35054d587560beaa69c7350a4a50daa56c52907424be2a50c209068d5276289850d03424f2203dd50f00f502f602d80bd2ac1526e01a95a8a8f71b6c36b9218a8ef0e7497c5461834e067c2605457806a19c402d9330a89b010c122544b910e1a726f7cdef0f2550ae2ee92cf0bf9503e0219518a7e354cc3cb52cf90d221cc96a879d259e090a9ebd0db061643aa97fc12f25fd4f5611083a111214c4641987dc83df00ecaa98eb30485071698890190612410a0e1c1c303de07129e3c13d28154f1618e84d7095132466488aa727531254656537f8a2e11d29a8ca8914fe4d3e2498a86a68f01b413553458a621bda99bc1a7071901c6038935aa65b4dc404252fb80da4bea991c05925d91e7e3cf85cc9a23344424a8d28a6430f4c98cc88d0d4906b633081aca60b1a2478d52ff86f20bea97ed12b107a451a3d4c7310cc21a8212dc7a904b54bee19c826aa5f350649a387e6817b4f1403f40b98d72503a001c0bd000602e2976c03700fe4dc444752b588ce4d628c4c66106b247ca87ec12b05f14396a3b83fc801b003405d4fe391061a827e5c5670ac60ccc718801d05f93f160cb81348dff08d437f4fb7ab4251327d9c23929a53e062bc93449baf162c9824985844a26123fdcdd70ff53d7e01d8f4289d3056c2744f5d8b024be27a5c03d07f93d2618d92fc9e371cc4a6c4f0b80623c2a78bc5812a813b7e1119500995314ac654469784461a5a254c5930951103e28e840e9db3161c8724ebf8076090a3dfc03f0f7d3aee29b95ba9d6b160497d4eb18b164b7a738c5811ce13abe1e195649d5b1474a7c4ea98a42512a751c52125fd15562a385549d430f0c9a74ddd8b263772714c2771c5138760218e1c9d3b0e6ca834e93875e518271fc22128f530be2988c2e9c6b14cca504e2587ce4ea2452c3e711491f9e3a187e69c47153c95a400f801e3aea6eec04307f9372e6e58ddd138a0e4c48b4ddd872a0e844794dcb934a279c1cd88f69b8f16144474dc397ce12545f6481d812220726d4c58f07fd35f627f845e9aef048c0a74d738b5616b43964cc58b623c5a65cc689065d327e1479538992706742884c29841208040f24c258bca1182571c06b043511fe075860d08fd26161e793611129215611680ef043520f626884d7227d206e40d830b061244ca40dd0fd063a4762402c80523c20c74881480586160c248a347fb985238d23d7d4bb05f51e2e2a880f304351a5e28e94368c7b20f440d463b8a8e152c6d5462b87220e4c59d46258bda02ac29b853508bd158630b857c895702a4282845e8953010caac443f8e261c6c37b443d8a9e324a207c191035d06c611181be835f088c0e04139844252b208fc73b29ed031e25e85672add017602e81391f0e017409c811f018e16fc0d780e71c723d0c9668f6f1db61764a4f41af80ba04e42c380c7023e4bec433879d001e00fc3df93371e4e0c2421e8f028273047c06387270e2a15442df840f00b612a409c8033035e160431992fb0c5a21946b68d990ece125403f41af8952103c2cc842f023e568409c8137018e0864103820f036204542558479035e570c0f28e57087e3f5a0d7c1af1c7d12ae0a185511c8e35ac56e874f0932217c2c385cc8363153c2a892f11da23f5c7db8dcb036112a6063840f00b6166408f95a10a9e15442df80e729da12a472b803525e23b447eb8fb71b9611e47238d7b1afa1ff424c876900fd12a6207811f0b02031c97d88670f3a00d4121440f8b3210bcad080c70a9e15442df8e05081e039c6ea92f11da253b470a8e091bfe18b423c84f11af9103e21780c7027216fc70a94ed0c5a086410385511ada366423c84951bfe2bbc768811485cb2fd46028493180d06be0848a80828f55245be411f80ba) (ReplayFast.packedGroup 6 0x4fe42118ec31f4a09c49945695ad2638647b08f8d0a9a152cb4a56939ec23e34b499697101a1d3c7b08f8d2a9610947d2554b8a9a152caa556979ec23e34b53969388623f9a7b0cddd0a9a152c2a387e90fe61fac3a7879d101e12747b08fe7084e10ccb4b4f618a9a152c7b08e1908525a8a7b0c7f71d2e3b6408483171cb60a8c7b047bf84f61efa74dc09308851fde7f696931f1a5a847f38e9b1f7615342a4854b0bb6110440087f72d315a562119694ad433a6c7dd96a1101a5a9e2a685471fda5a96316849aad47552c7d256a18a9a152496c84410bb63fb2b4fd2d910d239c274dd6931f1a013c2a685471fda5a743fa85971fce18b424d880d0e9e152c21784211c323a6c7d2569d8a9a152c2a3969b089635d2b4dc5490a96151c6d256998862108cb4bce192d2b3e9402d8412ad2715342a5859302f63864b498fa500b6104c3a787e9111d3cde2a685471e6d5a4e0bd8e191bba1fcc3ce84270ce23f9a79bcddd2d0612720c9c2711e6d025696a8095051a064c3a656918c7e0ba29a4c5372691111e2ed8446801b00340a0407f806201fa705c0591c155a3e36b85890bed323e24c8497191d5a36abe92da9eb302ac7ac568b863a0c2c87d4a55a9760bda512ca25145229543338988944b541c512866112e5541e32f9506ad131934324872cad0f353463f86611a955a162d8826a8fa70b643e9568390221fb2320c6430c821cb2af9c2250e7a57cc1eb56818d5e147c36e5617871204d436586c5097551160759444991b0e84b0b4c8b8a9e15446458c8d094e3222b3fc7850fba0f3a973cefb25ce396279fc73b06b23cfc08f567d8b1a530ab3dc02508bd12e61d08b2e810b12e428a4083810a000404145b78b6e1cb2b3cd51b010e30243358c20ac0b08d41634cdb87320e7c66d5517844a0f5257fc161030d2ade112888c956349642649252952b191425d48dba502497a42dd31907ad0cbe3ef87db0f8a1f34b02832e83f71afc0fd8b008f8f1c6c387863283f707ec35f88db05a22b120fdc6bf11b62b1457f87390d7e2a5430286c1156e0efc3548aa32cee0d7c5428ab104961a24a8b87c70f8a1ed442d81fb1d4159de11983b52795236e46d83cd05a9236e35f88db11ba1c6c38786332ceb59d42e986baaceb1c6c38785d50c6509460b0834680bb017404b423f824218fc1f6876b0ee21eec3a6879b05d2094411f4cd996a233641cd8d14ac1f2c545f2839b1789576eb0795daace7304460d8523164159462939650ace3162c7a54f498b123d229a0c5192681578e39d95e2abab1ce4aea4ed9806a3b62b37c58d1d7d51e635f947880e316ec03854eb876253aa35ec5370d7959b698183f896df2dbc1fe566b84e645cab34d16d04e64852b33c23705492f1e5e38b1699cf3414673839316cd2f1e5e3839317a959965188a3b094e28822d5c5ab0c41598e0329640ab1f164cac750c3899e430a940d281099a451ab30d24504e645fab2dd65b17dd5966293852118212ede1a98bb6979706440c78bca99ab59641a8835d19a9597e1c98ce4a04b409413e8271231559762da8266ac6758cc5f0519f8bb617748cf407b8b0e016c03d5029acba09e41379028acbb414c1389170acb72fb42498be6a75b4e1c9d6881ca10f596c8c78271210d596e13e8273205159666958355197d595e5ef8bbd06a63062b2ac22904462c52ab9c0992ae5409681282732101594e13890a6aca3146458f564f84f209c48b94ff39fe609cc7fe564d9a92351c2498d34ac9709c43bf5407a56e501a888d10b2232132c88856498e361c4c37c5647806a01f49978246ac531be4a9f86faac4f58a4b1385912c8b161c945563dac8658f413d826f204d58f6b1e9050ac8709e413e827122dd49762c3858d0b264972b20c5b526b558fe2da82bf26b558f6139901ea42758f426b84cd242558f690084cf23f158ee29881a8a0d741ac805901109964062835d06b09ae133483f506ba0e6133c835562984e258a281ad03504e6406ab1cc6370ce558deb1b906104e64082b1bc27104fa45eab1ac7ff0889589e1389626ac672f3c1c98b22ac63161c70b561b8726586ab17cbdf16420e4c5e6562d8c2e4d34670562b84fa09c48a8562980b201eab13c0590b1a01ee01a807aac4b12049ae532d911e00dc996518780b601648c35623807e402ab10c58d0489530e2ee8091298602dab0fc3931379587628e8d44ac37063c597488d8e7a22341eb5619825a12f289cd139099644a2b0bc1910a3a06c23a0c74107ad58562c9940eac2708041088114ac231a1c273560fac1e0e541d08b46ac1f33ec1c98b8eac1b034c2374cfd851e066c1d6838a969733f41ca83a1169533f65c8839319f91f4e1cb933f0fa6518aa86c1892a19582eafa8accac13082410880ad256d581e39487270bce0a6caee80a3043532e665c960583ea0dcab01c65f0a4a32dab00c39919ad223644686a2abff22343d455fd80be0972afdc3b90e361c4c29b86faa9471a0c34294a2abeb57d452f839b15692d6e1cb839916b5578e39e95e2abf31ed43e355f7808a0372afac39507422972adcd5672b7219eaaf9c88d29ed543ea8787a899bb1abc66e51bda2120c248de55f183360eb41c455ef89323412af6c6610cce2bcaaf5c3b5272157a6110839d2641579e00b802501b9579620d8072aab7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4caa584a10ba21734080855b0bee10847c845f78aca15fc0508f7d01ba07842fb968f0cbe12c47a648138c5a18f413e86710f2e1e5498087530b9a156c151968f1ea120062a685472d2a126c3fec80f100118f6316854d0a8e1b5424d880f10d617ea2aec62d0a9a151c23484650936203440b8813102a4b643ce883f10ca5a547d5827d1db237f47364407811e019c05a862d0a9a151c203852faa961fe4408849a880f10bc2108df6816b15fc21784211c263e8401a827d2a9656143fe40838a9610bc2108e131f4200d413e8e7e80ff101c3168e550a9a151c03f8fa12a961fe4408849d021210bc709407f880e18b472a803b010606ac2128e1304fa04242a68547093a205c3b4877300fe002405a4407810615fc2a68547093620343a7954b080e104e2108fa0880f15342a3849b102620fc0d584070822157418c831d1c66077c70f44078a92151c2088e490daa14ba041c083080e3954209855d885e374c01a827d2c421e4c3a7954b084238ea209c31d1c3e0c2c0a781271c55020e2bf8411080e020c987831d06163a444038f18810715fc20887930e9e552c7d08083084a09f470940838f261d3caa58fa10f361d9c2128e130212020a208c54d0a8e18b424d8817101e20543ce886b10ca50cc2fc85fb0ab619842e5408f80ce165c3fb808f1c9e100c2cb84111fa2210c7f084070c7a3f0c2a6854708261e6c40a849d021210bc706441390ee4ae474544118b2e210c7f08411286621dc1858e8b1e26013c40344118b2e00ec7f0857f0a9a151c3c9879b0f2e3fac3a78819102a4c047d8849d021238342cb8fe10afe15342a4854b084a3e7420884130ab6157400585fd096e1b3ca978fc2908700ec7f0854d0a9606ac4218fd110de1e4c3cd874f0ee202ec78580091c1a104c2128f9c90df00ec43b943b1d16077c7aa4843835600ec2a485470daa14bc42187730f3a5094a1d8ee9053a3d52047c0670b2e3f842bf87f7011e11a42328fd11f621b54b4a92d90ef721a496f408f80ce165c7f0857f0fee023c0d5886f0ef63f42437c54703c237647aa86d71abd1dee2a485470daa14bc41f886f053e17f42ee8ee8811f019c02685971fc2158c3fb854d0a921dec04780a11f62176c22492d910d24e141518f548ef73f842a6854b01ba0a8c08082cb02223d5470683192712589c3c98eb90e9e4d6c03880531fb5019e72d80670fee15342a38f851cce37144068869093a1dec2338e9a8ef7371443c88690ef639cc74dcf6d0bb60a8c9c28f449ce704042b280a11efa3dcc7a48f6101b937162b292d910325a547b680a11efa4ad4233845f1ee614146e24e6780ce38dc0338f850fee159c2a685471ce6127440b87730f3a00eca1988772aa650ec1858e791daa3d1478081271ccd39ce0338e9b0b35396e03387f70a9a151c7bc8e5b1efe39cc71b8f3110e221cc40a879d093a21dc0848e7902f637c2798cf850daa15fc2a6854b0a8e17f42ad8e9b093a20343a78411084e3d9a74dc109086637c2739c0670fee3de47c286d50afe39cc6f8829f1daa17742fe88730f3a21dc0bd8e789ce7019c3fb8f850afe00d47398f790daa514c14f8f451daa50ec742c5dd28d539ce3fb80671ef23e1436a854705461bf46af4e5b80ce1fdc7bc85671cb63e122cfc59f2a95396e2a685470c5a18f424d8f73102620fc73684d5279e39e2721c54d0a8e5a92703c31d1db1380e2a58d429bfb199c2e84dd98a92151c29a8d54888715342a48e9a80cf1fdc2b380671d0a1fa43f98e0725b21e742218e132d2a010c72d8dfd1c0613fc9ec88771bb1110e28b87eb101e1fa496c857f0a9a151c01b875908861274084857f1c8601dca074e43806e1fcc3ce9513287615fc3ac85671ce63cc49e78e429e63012c0ee817d25723cc2221c5650a9a152479b81091caa3e9422180991ddf0a7c7774e858afe223c70980432715381e3f7883f1d0a384c70384d11cd93a162b3857f006e1d647ad84d109ae3efc9e78e849eb700dc3f7883f0fe61e742bf8f5b1cda3e34084943b1c920a8c7a84f5b8a92151c7ea8f370a5a042436c8e5505463d6a74bc4ff1f62223c3f492d92d2a3f82033c7f702f6019a736c5490a8e3a5a033c067008637743f9879d287639b4739cddd0fe61e7443b8e1f054639ca736d43310ee0c540c28e6c80cf15fc02187591bba1fa43f992d90f3a1d3c7e480671f7621dc7484fbb9ba215ac2b4854d0a9215140238129005a023c2218fbb1f69019e2a6854b00a6019c2098fa09fb7104c7ce4fbb8152029497b475989960ffc3ac84b09f4b3f5472a8fb51efa3f22258c5490a9618dc2584f8d8a9a151c24e968307f13d260ee81e11cf23d247a24f61805e012c73c84cf063a535a6e2c6371b8a15ac2b485490a9612dc08b811b1cf2012c0ee802d01ba057c0bb878a8c7b15242a58637098e3d8431e84b09ec315242a386d5098e14b2761c0a10059396e2a4854b099618dc72d84009d2f1b542964e5b8eb212c270cc09b01424b6a3fbcf611f1a1fdc74b854d0a925a4c70c8ec31fce3e94406881725b21dcc7f68e5b02125a5c7ed8e9b1f753f6e23192e51fb53fb67f696951f761194b4bc27d0a962faab4ac54d0a92176c2204fa59d865a9c7f34ec39ec23e342cb87f71d2e5a4c70c80330a9a151cb4a87fd0ff21da4408849b0c46) (ReplayFast.packedGroup 6 0x6442918b2e9aeb1cecac04d658d824e4265cc605049632e41584d4f87321ea265cd5f9065932de1ae943498d71c6c39387131ae64d525fcc4fb09f21adc22245018a0212ea297c58d0a5d2eb69099110967f15b42ba82fb02c92aa6a808bae90df5a1ca838d6490db272c4e4802c90c30484b48485f8e42598c1a2483fad164754184912c9057164c2c391fc9027162c2c2858f251514be01d852e901f15b42b285d68ae315c42b485d68f9f15cc2b585d68f8708dcb02431f86b20e7c330831e8eaf53340f146d38da61d5c17f8c571e491d5e36982db0792315c792826f06462e62369c3c707923bfc773953725363dc49d18e768da300e40d980ba8b9f16346f1966e8b9b168c2e642e996be35342948d4684bb168c19182750b9e217c95d87bb04ba002c17444afa982509204ac0910e99000604a80970b0e204c000862d1fad0256257842d1ef5000604a84af1ef63b447d681430b9a217c433874f0f3a090c33880011c1210947cc847910c112be04a8593095e38243688623111e1fb49808fd726120a7c77246d1895e38242c98095111e503c3f9881304e21e7475b87910b624d547ee831905463d4a257c593008612bc4099518895f164c0218095095e3eb4ae98edb1dca15b42b28fd707fa1fb498093090c46175a257c42b107e3e6204ac0951c1212bc2198812895f02547048e4b095e3dec2128f991fae59bc3ca875308623ad404b45a589322fe2257c0951c12392c01d859304861e6c3f884af0b4a3f74ad08fc1099a10cc07345a589ae132c4158e86895f38947eb40959c961f0c7ee859110da3eb404a803b04861e6c3b895d3270e3b9204ad5d31dca02444078591095e00ec6e685450aa209c475b941d1f320fa4084886f016e3f5c3b585dd29861d5c9d793ad012a214c36b86d30da250cc16e860b0b4a1f3a44ec2a7275921de4c1888e90db1f0c7ee85911c9600ec049886d102610b44218f7a90db12bc432c03b10da090a3e1c7c3095f154402c805b095d1f0e725871d041e21947d695d31dca02444278f7b0b3256847e083ed10de045c3e1812110ee3a1a432ce4b07d6024c4278f7b10de1f0c43248779e1e013cae58647029e0e2c1d8867c90df00ec3aa876f2635219621b8e8708e250c2427c03b0b26210e44787f30ee64c6a41fc4791bba1fa43a792d915be3adc2d8806526b655cc15b8ee4906758d46ee482bab4a3f023e1c11b02321f0a409c09704f609f479a81851c11203e31c86370f873c3cae08fc08dbf1cdc1ac88910fbe1b7c3ee45598ab2441c26591008ab3135c26691dc8aaf119402680dc84b702443e185590aae096c14547c384861f0c3c9855b25aa0a2a3e1cdef04851ea61a782d90d121ac43e188830f511f0e3e187cd197120062948223196d1fde28f88a68fd7148459f47598a42518ca4488a68d8f20cc415461d87961874396406780ce023a208c047029d06960d284108c7b0114761454d833a08ac0f24407975a1b82033d69b0a9a019c2038c850c771bbc33c45d18c861914649459f834e12dc25f859e8a9b019c33c85490a8e152c6d2854d0ba215242a3854b1b4a1afc37d454d8a92151c2a58da50d7e019c37a854d089635422a6d49d0c8a15322fbc1a70b3f1b2c1c44413913a1f941ea4411834200b203fd67b0af9019e2a4854b0a8e369420880670fee023c209807f0912122c38d820b0a29104e208808f082617dc2cf44138826019c3fb8427084210a47bf8e0d0b1e134474b8fd08bef152c2a3855d0ba314c46a8459f88261fdc2a585471b5a197c31d455d8912122c38d8aa88a9b1434287871b18d514be7f59432896f069ca4a44b18d861b1c2be449d8c264b6a221c591098e1b6418c963888235a74203c54b0a8e3542047c54b0a9a151c6ba408381e6123a03fc4210852109c7068f7f1f8600dc2c7875880cf104420387f70106110c2a4854b00ce38dc03f8f6d1c86203440c808f1ee618dc25884b7099e045c7538e7880cf104403387f70106110c31685830a9a151c24d8817101e20543b9886b10ca10a46f893871daa12747ae82771d56128615b807088231084033440780ce108404184431ef21fdc31e808280cf020c31680670fee15342a3849b101a203c3a7886b2a9611247cb40678fee020c221862d0b06019c40084a11ece3e442318411080d1286041862d0a9a151c2974407a87210bc9788406893b156c2fc44498daa17ea221ce43101e1fac6ee408f8a92152c23384a081071fdc041808f1f0a104c26884d709963f547488fc90252152c2a384bd0a6236b432f8daa8827152c2a38d8a811f020c2098e5508ca3ed42108fa12a961fe4401808e882710bc709854d0a8e042424e880d0e9e552c209408f811e3bba203ce1f1ba638ec2cf8e068107101c03387f701063f5470184d50fea013c7484083880e019c978842f010639540848e12880f1fdc2c185490a963e14224803d080e1d647da8fc908863f54250c4ff1a9d11267c287f71caa37442c1854508863f5470184d71d22012c0ee817d02f605dc0b58f3b1c2656a413f80dd02024cb2221c4d11c05101e01e8dfb088502d601d884e811f15342a480990bc6112203fd69f2d29019e03387f7011e101c2bf807f016a204c2ae827d0ce202d4316880100fe01342bf854d0a8e1e4c3cd87970f2a1d3c40c88152602)) (q (ReplayFast.packedGroup 6 0x32cc2998a0488e711cc50247a98f5202e44738a4b04461cec514891f286e21243c295591311247e2938a4a8f5306ac798839b11ce1cc435880b906c615e4015891f1402289417d89730dc21ea444c8997110e1a841ac8f5b01a1247e2bc8569017219d435888e70e620e6c32f86e111261f3474e8899110e06ac1b183ef07ea25149f583bb079a3c6449a83ef07ea2eb416b941b28061dfc48f832306b6248a49ac3cd1e320fbc1fa8349030a53dc835941b2c9624d24a2c1ab13a502e605c83f51c463c4c47e80b91e263cdc28b88e7147627ec39d822327ee21243c2955912dd247e4a289650496247a51dc0b91e2627ba44fc687113e229a500ca4f11cd02e650080b905a628e446e8f53092a282a05cca3b01723d12498ccb712613d1647389ef268227c2523c51913dd28ee4fd80b99402239c05c819506c60fbc1f9846b08de145c7b68537015e276c39e8f71165d02e647383ef07e602e451889050d2e1474424878508de02bc09c89da94630fbc1f98a3081730fbc1f980b9146314dc23540b991ce4d0448380b923023c6205cc5190446239c34b88490f0a55649a08f53128a239c39d83bf141218347c880b89403239c5188a01147628e42498a0b13c2126446e4a3b9e8a0efc47385490d7228ec7bf8a1f0c0621743ec8a469f5b129ca764a4787de0fcc2358a2f0a2e229a51dc4991476124c5234a4f8d0e285a523c9e111ce281c9a08a089477239c46b934111b1280650089fb13fe12644694a319442290c51d9341146128064f089eb13f6124c4ff48e791ce2802509c5812625239e5238fad149e1264473849313c2284a7d6cf531426291c1f783f3092a11bc06988e69f5702bc2374fa587e20fcc1fa913508f244ba7d0c3ef07e65832774c3970a3a3ba234bc73b0d2d3e76876830b21e93e661d489e49f2f0f648924f918d0e25d27c6c3d92c6d3e161ae94ac9eff1a1c5174a2b8a961524515449181c603842484f7d873650527bdc2cf01a13de625b89c69ee70e846d24f71ac3e243a3dec63f0f79256e1de83c31e32256a77fc0df1dfd180e30186050923283c248895a9edb243c29b89fa9ecf0d7c33f4f619442126446b4f5b86be0f3478c941b28053d564da84b714553c9635787370dc137d610f933098db083c3964b4d8b2651324f4cf1912a51ef6090836505d61ef49d347ff88f23d2c3ff8e5893cb066c1c249df861e1e424edc2d101a1275e6368b4c88db034c23649d3805600640a749cf89e211cc4fa49cb806a16346f18242934f1cd4a2a494d9bea207247cc58b0bf24c0c44748cf8b5257f2436c7190df103464ef88cf139627a40158021004e006443680d111f2088c4a689d681a30fbc29b80d108e925364a68847139627a401080190056009c4368f1313b6277c4e989e50a3215524a6c8311052272c4f48021003200ac01388cf13c221b478989db1e3225344e780eb13be0f0c4e989e50e76129c9a085192c22269c9de88f925d607d423c84f89e2714c479b49e187e20fcc67048cf919e277c24c849513c23d4c4e749cb93963c944f089df1e2623e41f783f31ea6273c24a88cf1e7703442374f2593be3c941f883f309263cea792c499119d3c4e4ef8f5513ca1cc47928f19129a0f0c1f983f50a8e088c2949437108e213442e951f1e253d5678c894d07e20fcc300860d0912273a7a9c3f107e63c2a79dcce1139d3c661658f189e6b3cd479d89189ea337f46fd4f4d867609aa7a4c27d2ca53d167a28a470e7e293a7a2c7390e76290a1dbc22f076e4f2a78cc2c91e313cee525851d147d3cde1f983f51f053cd679a85230a5228e279ac90f0a36242a798cf310a5614a450f4f31920a14944874f258d0e275a78cc2cd1e311e2609e866b0f113c6624889cf13c2125c467457187de0fc42b884348923187c2484f13934e1abc25b89da89230fc41f980fd09213c3e93d84cd227d11ce06d8472996706746594f0b8c26122277fc3f107e603840718efe9e0303f494a4eff940e4a544a94eefa5ea4dcc09792e29dd3063c111873b0d2e212c4238849110e1f343c2933f037e0c0418694f69dcf193425d4e979d2e2fb2772c22b29e931b61d08b30969b2cc45a68c6c9dbb14ac5b24ed5872a580a768d201062644b2761c0150026073c0d44ec1a2460c749234eb9863237ea75bd6512ce53aaeb41849e9d370eb4a104e97962e52b45f94e9186be500a745c0a908c13a1e2928bf29cff56a4aa04e798b265472329c70f0ca539de27f853c9ce72fec24a8c169cdb14c49714ce38746338a716c7471c59260e712803d1305399e20f856d08c121f643e86729cb703cc076845c9cab00f4727c5850b464392725ca7b06a629da724c5931db9390e30995d89c7716c41814e378a6e11d262ac35518a90c0e0b0934684bb18e4181825c9c6713fcacd4e2b84662bfa364c6c9071932be1cc82d9256253fc6574e1f8bd2140c22f4e13aafa0a741c44e0dad121302704c505039614ea703c5990cf9380e27f84c09bfb0c2c18c831d21f137ee6fd8309062e473a6fdd125060a441a6fbc39328bd37c62fe92c1274d37be0c7839b03812d0e13e945696632cc45a68b5b1685376606d81e89ba73b0418292d50f2650ca6e8d4bb05f9373615e935a9b8b048c0a7816b285924b64e7892d06ba284a410d43709c220844244da58e6e) (q (ReplayFast.packedGroup 6 0x221c1f783f10ab61a942df8e0f08f9156e473869b07ea156c219817b2275156e1a4802b0032053c1f883f307ea3e948088187266a080c084848b037a240227dc8e70e7620b434384eb02a2139c443882307de0fc41f983f509b604dc23c847d0d4a494c1a48433030e080c119848b125911f632a83ef07e20fd42df869b086a06145d6446d91ae126424a8a211ea6281a188c8471062212c41688e70d0e13ac0fa84fb0d6613e42f0873b09ce221c1f2869d0b420c44236858528460fe2236c00b0d9e0f941f783f514264952188c8e70d0e212c443873b105a139c34e85a1108e20c427581f509f61acc27c85e110460f9426e84d902ab01042c2943c804f002c05c88e7004e0f941f7801907e60fd44d589ef13f611b425b8a4713e2156c343847d11a6089c2aa884b105a208c18884eb11fa14ec06e81f502aa056492890cb007a02c43aa874d12261dbc3f4923707fa1b442c784dc88fb156c4f889fb08da291c4f089eb0ae20c444259419092611f2188c0b91356002c1d888e70d0e27ec2368a470e7627bc2bc856907ea208c443867b12de199c91d86a1062213722b8c08d0202239c4f886870ab627ec2368a470e760fd41f980b9135612dc1f783f111fa14ec34b926524a241ec425805b266a221c2c785850d39156e4f7929d08d911ce1f983f51ea911b605c83f307ea26ac25b89f48283129c27581f5288500861de83c313d1002e05c83ef07e60fd400589ef136212dc50f8603140e125401088d70a7a11b2010c3f307de125479d88d68017246423984cd0282008400589570af215a433a80b911ce0fbc1f883f307ea14f425b88f5137a26244d78479226605ec21a89b50b7e1a1c9ff44738282008400589570af215a433a80b907e20fcc1fa926908f214f425b89bd135e3d4c67089728283002c473865f07ea0fcc05c89c7096e14f4010c8e707de0fcc010865f08d62812010c00b0af215a433a814107ea008493e414181720fcc1fa8f351e623de2010c91912ae15e42b48675004211e405c83f307ea13140a089af096e11ca0a0c3ef07ea4fd40bd8f530ae100861f883f500421344265926480430fc41fa9269098a49b2005c00b07de0fcc010846b13f500860058141004232cc4ab85790ad219d405c83f107e60fd4292926d24fa11e42398f5319c2122cb3282030932234ca0688ca88e728242538a0a82830fbc1f984728043248c005ca2512ca14e448c89570af215a433a88dd12d2010409b83f107ea49a40d583ef004241fc0c28bad01b64334049804108f2377441983130fd21fcc2ad874f0f021054005814080430fc41fa926908f200841f7928327161fa43a792d91c8e2b7cab992810efe33148da496992320fc42bc85690cea0fd446e92690356255c89e81dd219a024c01e817b20fe042402d95b091bb259429c891912ae15e42b48675099a23741f783f107e611e489981dd08dd259605c83f307ea259248cc0b907e60fd448c896912ca28942bc85690cea0fbc1fa925707e60fc492488dd91ba129c4c88f531411264650489e111b2264451748dd941627847a98a3911ba264624c966492d324644ab85790ad219d41f783f307ea32cc491925b139e495a491c8e707de0fcc32f84729233255c2bc85690cea239c1f783f512d226444e089d30cbe2464abd8521124649424e9c3ef07ea496c92b84f1121614acabd49c18af215a433a80b911ce0fbc4e389b90cbe147c92d49918af215a433a80b911ce0fbc1f883f307ea12dc2ae89c7135e197c92449698af215a433a80b907de0fc41f983f512d2492429e84b7135e26f44c4c9e11ea625ce4658499138125a605c88e707e60fd432f89c7096e14f24abc5790ad219d41f783f312ae289492749658a6612dc4d549578af215a433a83f3144a25941fa9273098a255c266913703ba43241f8926302f641e4084805b0b264cd24b2c5790ad219d44b2897309a225a24b9c9650af215a433a83f307ea49cc26289698a7a255a4b2c5790ad219d405c88e707de0fc41f983f5096e271c47a865f0a5649cc26689bd226e088c0bd8435136a16fc34393fc92af0fbc1f983f5249649c4265927692a71b041d793ee928b1a241a986a0926b0a7ca794923894e28d248fc2a30df9244e05c88e7071e4f1c1d789688f530d74206447d93b627fa05cc0b90f52239c48f890f120a1fdc06882d1059e244c24c88bc8173247c05c8cb31246287c51c851f08f9248e05c8cb3123e248c50d851b08f9248e659891f0a4a11f205cc3f307ea02e449185391da6239c48f89ef13f61fdc068802b126a05841af9440926b248c473891f1322353c4b749238a2e14cc23e485d81b611ba3fbc6b104523b52276cfad0d8e1fda23ec8e7123e1cc435883bf145611f45008a1f1436285c0ca8603140e13b442e860d12a63c641ca93e689db213441787d9286e51cc0f8847909d9180e4f08f531ec111f61f883f51456239c48f87310d6215e42b480b90cea0efc1f9865f124628bc7bf8a390fee129c3ec927324d2217423e8603141e3d4c52149239246247c35888e7126a580c11382291ef6236249ac39912e9248e515891f11ce4d04491839912f1248e9a086870cbe1cc435896030dc2089c114889311ba3c64a8f89e112ae1834505491f8172292c05c88e71452247c51f93411469247e05c87a91232) (ReplayFast.packedGroup 6 0xcfc388820107c5214648282d110a223a424c8a5090a3248c42882d1120e15ac2b985d7047208dc476897f07320e8c4df8f991221241e4918851120a1264496890711d924b616887ce92470b44482891b917e126449e4919815e0a92428c2d1120a15ec11c856b0f9e19dc48c8941127e2474330929702f2214248cc56b0af619dc48c89139226230a48cc239046a4a5c0bc8eb91bfa5982489c49912fd243e11c82351d21242e11a823704e2453a483c239046e230c1cc83a311923e6445d4905949224144bd8239046e0e641d189bb1f322432482c939046a0b445208901148a1f3c2e4917a920324e40d88239046a092c748899a91fb0d44a01899a91eb500c49048ed846a3e34b1e46e5847208d4a01432793a2149429389e7077223da192c36f064a0c9c9f041b183620b3437248e78e8a18ca471c90d072626ea46ac8cd11920e4c45d46e591ce06c437288e311aa283424b88de91ab126424988d491c706c437288e31422125452048e7859606c2470d17104e6486a46cc8e1146e236448648e191c2242428c890291c314742938a1891b3148450e48d7885a11ba460c2350f873d247f94781846a42941388ff48e030e54a8b46e581fa187c3e146c78d8e229a276c68f09d91b4618481ba8363256437286d111da06c43c0894b046e1d0c3808961061a1d144a482a5015e586c28b851d0df61afc4aa47018f02252c3a186e50da223b41d085290e0225240fa89551b4a02bcb3347018dca1e044a586d111da599c057961a8dcb1e044a586d111da08841c786e512c20c344a4894311ea0f3c3f1878711ae2562372c6d10d9e2584476878112860eec47e81f512a91b464ac86d10dca0ee447389608dcb22f44a481b10da20e3c1dc896112861b9416988c08dcb1ac43c0894b0e6e089446c87dd10f61c0437046d1acce036c4a741b18dca06c2186c239046e0ebca0241b18da21e044a5896111c223b4110894311b21f8c3ed87870f9a23f44aa81f512920eec74e830d03622562186c137061a214247ec7811296088446c87dd10f60e8429186af276e257a470c8e1128623d63c0894b06b2257a470c8e10fba21ec4ae8961117a25244a189590e021ac43c0894b072a4eac473c52512a123864b08781129622f44a483952b5a2572368c6e50da123762918f2491b31e044a5839f047208d444883490696500c4a348bd847208dc1d689e48dcb1e044a5895d117a23b411086e5075e25244a189591bee1f8c3c388d780322542465c57b0ad619ea372c23711961b9415248bd917a232a469c0db2ccd232e3c082d4917b0ee411b8833819e0a923c0c239046a1e0474889468f03250c3c082d112b91e063c0894912be353c4b082d9123620cc11c86230b921f3c1da91ca906720cc3c089490af608e42b588bd12860b444ae891b06be257c3e789470b920b6433d91e0917b250c3c08949072e0e6447683b712c120ce4a189510cce257a3c0c239046e3e642bd856b12860e9ca028385070e25840ff870f07c61e04419867d10a308e46fd483392c21e044768943074615ec2b5823502f219dc48d87eba2fe09c4832478192861c06330895e83eb069c0fa41b1874214a41118f7d191a06c44a48955031207d2373c44b18f11b9606982cb129d1b462b5857b0cf91a5e0058231029a5294a8480bf0229180e37387010dc91786176838c8af3357469f84931ac115c6151946e8ad30774050948c8ab7134c266921089f7185442f447d808211f227ccc9709322a7a273c2030416102494781e48923010408d847da7320ffa239c737294e0f42236c2a303cd0fd61cf8b6a87e70a741c643f18a4214ac2938db287df0e6c63d43e58446088410f8ac683eb08e411b86cb07190566110821f1199055628a850f0d7e150a08fc11f073e0e745c1411f993a0e8459c410b980a2c6c5ec94ad181503469d081e28173592c835402b8d1e3eb2013d4b30881006629395588017009c7d0800b004e28c400c40218cce0d64af940198016009c78980190042286c482851d143d008601085190a4e242a010c90f0a4228e200cc00b004e3c4c4738021023e05544ad8f7f11c2243c51c8491145e064410f8549003226747d6815b0215006647080b9137a002c473831101a200641a4897d0cce57ca00cc00b017226f418880d111ce15e4015856907de00641fa867b029e25f41ac8bac82ab1cec2aa93f7044e22f208fc8e71436241434b8a1e8043002c0138f1311ce21443f2815503ea056408f80211436235c4828a1f1dfe35d44cb831112620342188c23306be0f9208fc15902aa07d400580271e26239c253890b0622239c00580271e2628e44258887023e0d244bc947701a208cc1f2c74707560f8a0acc0b908e6285c46c890703220564517822710921e1401383ef07e63eac0de41f58016009c78980b9136226e425389b482ab239c0aa884b142e241c0fa866712e907d650b882309ba056609e897482ab211c418884b110e208c416800b004e3c4c47383e50d0e139c0ac8a1f121e28e475187eb0bc21c0435981f50d3a137426c85a102a907d650f88e70cce25f20acc8e70016009c78981591436242c0fa83118cce25e20fac00b004e3c4c50d884b1046137409e897882b30c44236884b105a239c34384eb03ea211c41884f909f6135c331873b02b207c40a888490f0a)))) (q (q (ReplayFast.packedGroup 6 0x1f741a39459298a275429889e313b24d044e84775a7ce23da0d7c7830fb606bc3ba477b8272145c37d86bf11b11dde169856b046a15cc11b82a50222175cb1b4775a8b223da356c9270e8659544758547027206c41e18239046a08dca2c87e3054a07f405781512c3615061a3851729890abe15782d1055e150449c893d059e126445f4541855e08e411b8139280a15044dd890d0d5a1d6e1cb897a8d5b08d411b8901229d15061578239046e04e4a0282cf0a8218264df8499119115060d88239046a08dc48787cf1226150412582d92295150611b89a10972267c2e491ae897323c41cb8962855f12e435689dd055e0d9e49689c8855f278c1698237027206c446680e10c46151c45b89270d9e0f0c11c82350e7615044c6824b0d12453c8a59153055e0d9c17085fb0b1a1ed438688690c12182c42945418e7604e416988cd092a273430987450c6616fc47b8223047208d44ea868728060d24352896b11160e5c3c385408d5b12e43568391072623ba368c92d11f51ab625c8235046e453c356890d1272088413783cf0fc61e1c2a0892d13ed1ab611b8235229e15ac2b9822928b21f8c3c38541125a24a413985d7235d150611b8239232e04e43678623054a46c4057858d0bf621c443987f10f3a15044758241031e1b422a0c237046a453c4858273205e46bc2188ddd235112e611c8237027250144dd8239046e04e4a0284b9134a08e411b8139280a24940d888c901c223cc11182a5015e15043f18779021a242c32ec39d12cd150665b89c2897308e411b8139280a0b4c49689a8831b06c4125892683175164a8b88de82b3200cab94139831a04e442882d3125904e60c684b910a2234c6e5813911ee245c45d8737044a0f543f1884d122a24344818554827312e40d882a710a20b540c688d30d5a08dc15280af1b96188c0c581590a8223a407081390cba043448589432a8a4b0c2fd465d90a2279c3bb87e1079e0d5c4c341398362150447480e10972271442889e702b208dc15280af0cba04343ba87850ef604e232ec4b90a8206c4153885105aa063446986ad1b96188c0c5890b128617ec43492d914922414ab9454190a2056425c81b1054e0b540c688d30d5a08dc15280af1b96062c2a089a50d62063c3ad865d13c612b44ee475b8362233407089a502b208dc15280af021a1dd43c289231bdd1976311890b1286551496c89e310d2277439893090a521974203454190a2056425c81b1031a234c3568237054a02bc6e5818b1c7e36943f187790a822324070810d1216178c04c9545258a0a322a0ce3f0fb61f343f187790f0e3694428815907d606c42a0818f1d3a52a429481bb0132551446f811910060384086807900ee1d52356c8511b96249c4a0892511d615042948938831b063442889c8831b12e40c6885103620a9c16a8237054a033c4288dcb140626a44fb88fb0a5215020c6ca0309720b4c11b8737054a579c0d586ad072a23f43ee887b13ee1ac41ca8737128e1d6c370418b8972062c45a88511b9608dc46982a514060e540c648b590a225246e5418b8316214445a88f710a2252611b82a501b6272245ac18b116a245cb3380db140522d60c5873711fa1f7443d88b52cce240c06d89f7128f14944f64943846a5392481c90d0a4a240a498c99b0a36266248cc8d3125123f611c823507a251641a488fd127122d639b84b927ce26ec522954914391d6e11b82a501b625b433589ec8d5b063447944fd91e60a940c6c0db1351062e25c8851036206ac6e584fd123207dc0c7818d0316269449288b5137638fc29487e30fb61f743c387b110f624c438486ad056a0acc126828d0f5a1d6c11d896692631cdc11c82370dc20a9405781c3026e250a48cc851097206ac6e584fd12321f8c44d8e3f134a277435887350a521b844b5866113c524663c38851097206ac6e584fd046e24c448c89dc92631e1c11b89311376246648c8ede928737f44b349318a8214a42958a1c925b06c415382372ac60a92491c52b13a1150639b818f046e150227ec851097206ac6e589c509fa063c42889e7046e29243a1854192322cba27ec94109fa292428e8a3d1406150450a8905892a124c47482d314a11506225827104e6416c219923489fb08d442889e722ee29240d8851d28b228f43ed8a030f62112ca228a14897321440d88239046e07d41c38385120a1aa40c4819b0972279c4a089a3147a245c1a8824b0a82248c3bd84fc924720d43e28331146515060d884b9128224144d1824b10a2279c11c8237070a066c48b83630a820e744c3477b8a3a29222a0c235046e453c8be93a70b1a4b543bd44b98972150411c8237070a066c42888f7073e23ba440c03d2849150625c83a1074621444b544b990a206c42a084b9049622022a0c239046e0e140cd890503ea26344cc854111e112e611a890510a2220425c834d06c2459a440c239046e0e140cd81f5124e24dc47585419232369225cc239046e0e140cd88ef03ea12e42958523143112e642881f5047208dc1c282a5015e06242a089d90e6e12e22a0c23522f221440fa8239046e0e140cd82a5110202bc0c481c102b2034c2a04881815e369411b8239070a082c1c3871b03621e0c3d88831288a22044e6843725b521461678850920f0b648ac4905847208d411b8387070a1c64a5048ed8682) (q (ReplayFast.packedGroup 6 0x1fc0c58139004a1d14003935305a60b4411b82a5015e27cc35c81950a8e188c36781b1078623444e488b91252038411394590fc61f6c3bc81fd0f9a043499f837500f201dc4a1811d050a1ab42fd402581d20094487818b131e00940c581190272001c1db896d069203ac03f81b1047208d416c92b122b21f4412587c52b2a24ca08cc007027200943a3935301d601fc0d88239046a24dc125890712ed01fe03f80e9846e20cc003407f800e246408c80e901d604e403f8745000e06340dd898d26a627642a4819513aa06c412581af01c20f0c0ad83310f9207f411389dc837701fc09c857b047215ac11a8161068e1c6433d93ee835f08e411a8349280626341a6896a831b03ac1c8896d0317234c003411981d203ac4668391118503ae00381ab047208dc09c940509f903a6168807f804a01fc0d88239046e04e4a028007045e1d1c15386bd135101fe09c8007004a0edc074807f127a03ac487899e81d706c411c82350ae60b641258319062e459486d935522c209f40bc901c80ff009407481b1047208d42b9807f117e243c46382d904960c648b2935501d6458203fc1b1000e0a9c09c8025045e1d1c9a980e90d7a01fc487898e80ff002c0d880e10af615cc2b5857700fe04e400383b706920b6408c818b127e0b640d883c3047208d411b824b1d423a7c8a5915d0f661edc143828506d208f411d83eb0f8a07f4196815702a61a343459408831706c40708139000e0edc1a481f1127e092c75095f906550466344818b00ce04620c5c1b10d720dac65c893682331a2439c81b10c0a0f0c45187cb0f724c7c49440e9836204e40038025045e1d1c15386bd12d900960d882a705a9001e11c823702725014003818d01d20b3c0038239046e04e4a0280250932232445d8397118500960128007047208dc09c9405137e062c48840eb8b922392074c02506ce08dc1528239046e04e4a02800711c600940748393137e03ac24c88d481d708e411b8139280a034c4d440e9847208dc09c9405000e238c01280eb122100960748007055e08e411b8139280a06c416882d311aa0094471811911e623ac1b2824b06a221143ef87db0f8a1ec4196870b112904660d88393124a092c1a888450fbe1f1419889b2804b0b4c11b8139054a579c168862301d2001c1578239280a1b3c0d88025046a277447b89a5124e0d941cb824b22c617ec434887325b21e743c8915b0aae11a48ae915f0a3a5512074c007047208dc09c940501d2046416888f7134a0e5c4b5418d93761d6c486418b872e25fa08cc0e906ce001c11c82370272501448784b9131503ae24c88fb01a62352074c2370272001c11c940501d223cc1c888ee81d308dc09c8007047250141c9865c800f08e411b8139280a06bc0dd8007131623c4074898d0e8603ac3a282a5015e586c28b851d0df61afc4cc40eb925a263a074c2cf05a2231c072c499133d001e0dd81f3055e08e411b8139280a001c47980eb01ca269416782d10c11039611c8237027250140d880e504962492072c239046e04e4a0281b128b209543f189a903ee038407480e50f0e0462075c239046e04e4a0288f303760abc0d882350e0a181430682ab137e26b416882d3134a0a940c580af2bce1f8c3c38897081e45dc22589b6800f0abc09c86cf036208e411a8287031a456417082d901d6182c8be858d0bfa4c4c43980072a4d03ae11c8235031a456416c82af06de0db40d88287037607cc2a383c3055203ac15a82ad03820b444b542ad8f6e1ed40fe83290e1903ae11a81b1055e03ac09c86cf004a08dc152917d0b1a17f4434887325b21e74ab98791048e45dc8ba80350aae044481042a9847208d40c6915905c20abc1b7836d03620a1414381bb0a8e0f0c3a1945904aa1f8c3ed80e101d21e1c42c868d22fa16340dd81f3055e04e43679313115e046445c4255a8b24d8415a418d855e06c414381bb03e6151c09c86cf078608e4155825505520ab40c6874328b21f6c192818f06e222bc42c91cd0d1616349894325a8b21f6c3e681b104aa092c1b986b5047204e436791cd0b1a22c498942ad8362092c16782d112350aa60d8824b05520aac2a383c306da0c943a181c105a2249a0f9c229044e088c47b82cf1175070639d873f149906ee0d7899b036208e411b8139280a26ec11a89390496456416c897a835f243c0d789dd121a27dc11c8a2d0a96088411b8139280a26ec0c781b1054a02bc06988df01c206ec3f195170e7a29120ddc13903620f0c11c82350f0e07f40e081510a8106be11c8237027250140d7818903760a9406981f311e622ec0ca8495121230bc47f41f3831208e411b8139280a063c0c888c9136e125461789ac837708e411b8139280a26a40c788fa835f243c0d881af01c206ec46682d306cd06ee0d881af01c2243c0dd88bb05a61b420ddc1b1055e06bca2c87e30f0e1f6c3a182a901ca03a407081f30a8e046411a82af03620aa411c9159055a08dc09c9405078626a41b788590d02094208cc2350472456409c86cf046e0a948be80af01a617742c681bb115a17f408c803f0d5b4c043aa41af921e08e411b8139280a06bc47989a50e8626a415280af125a2cbc3a2877a835f151c4878239046a04e40d883c3054e08dc356877705aa1d1415280af2bce1dec0d78775044607043af878502a2) (ReplayFast.packedGroup 6 0xd1c9f98517272624ba1b9c22506e51de618e90f686e7063c003838f05b24ac41b986a90dee145c9c989ed0a6228623bbc6bf268919963328017127d199600b866506920d3c3bac239046a23d2332c1b1054e001c40487770cca19844658775002e001c11c82a30616470c8558e852cdd1dde46581b1054e08e48e282d5002e001c11c823528060e9c49082d912491dd611c82370edb465418591a68d1b148c34647558eaa289c3308a228eab19ac3338a528e1708e489b830923b51c0e3858755092a1c0a3adc01712511d5eaa292d925911d5600b89388e17005c45f4705802e249a381c01712551b86299819d0dc101be0378ae28e03069c365950b097e0e2237fc3eb03c91b962be81e48dc308b4a1f46d1833a1b1e11581e68d7b08ac9ef81e28d774f9c5ed46b584924f4c2d8805c8d5b03ec01640cb844e580a05fc0bf01960cb234bc6f50c8a51849e6468d8322510c98893d48d17125c9a7465d859a55f231ecf050829186635f86f884830c3c120460f82961a5a061c0c30229182e1dc81ea806700cc04045b78b6616da304c6c7005517f61ac95ff2a41002e005863c8963002c25841a5801606922f0c00b0ead15f600594cc8af7002ca4b4577801659d22b0c00b280d155e00596088a8f002ca68454180161582280c00b2a1113f600594a48973002c30c440f80163eca1f5c00b28e10dd6005949286e3002c985436f8016183a1b6c00b0dfd0cc600586ba82c7002c0b1432d80164ada016c00b00590ca6005857c805300fca95401780520c840038fc7002d0c9e11c8235063a0c248b240e5847208d49eb402986520c9c01480e5046a08e400382a3214615ec2b58087061619ec85443278652039411a82390af615ac8b18087061619ec8c9402986522684072832702020b4c04687cf00520cb2193c32711c90ca6003801707b20d841948330869b4e1ca6085f88663001c00b83d903620a9c16a8235047205841a387110e4218cc11a8239002e001c1ec8161068e1a041a4838f0b7e0c9c46688df04524c82193c017000e0f640d882a705aa08d411c8161068e0d241b687210e221a0419389dc865308d400382a301ca040416987cf011a0cb446090870053163401d85dd0af608e42b582352986554c36787730ee219dc439879b1e2e50cc8b0830b2321005e00380e50af608e4014856b046a005c1948371069a455c198800701ca08d41948371069a45c42c682a3214a50cc3cb9301010e0dbc3e7916f0b9225fa1b7c235046e45343119308869b0d341aa80868653001c15180e5047208d411b810105a61f3c194827b214e45848a8918f00760bfc2c682471d66554a194c101046a42948b8836f06510dc637280e5000e15ec11c856b046a26841b882d1076a267c3e789630cee17248b0830b06b648721b8c1b1118e268400380e5071e0a9c2bd82390ad608d44c682d506ba08941e7873d22ae26143ef89630e161804443830b22e61a7c33b85bf11cd0dbe11a823922ae001c2bd80290ad6005c3b8879b28660cc6184830b21ba3e6c8b94329846a00ec11b9553229908feac5879081cb039419482d306d61f3c11f4329800e03941ec833113ba08d411c8329069206c415382d5119a05841a386810e221c84193c9e30e76089c00386330b7e1a94445884d064e1552198c329000e03941ec8349071e06c4153833105aa0db446f94590e861f7c4438235047205841a388e50d021c4439095770c650db600383d903620a9c16a823504720d241c78225079e1f7c3f18887109a0db40b083470d021c4438c87210c6616fc3a1857b0d4a506428b94db0dee288c2928a5286db0d2411282350472001c1c78161068e291434087110e4218cc2df932086cf4b8c1dd433185a61f3c072836b047f04040d8824d0af608e40148235011a0cb44609087012217740be88cb25224f24aa9876d0ee61d8c439807d1e2e071483e823f20810ca60038fc701c9047633585250dc103960d8824b000e0e3c37289630652231c0728357131a0ecc16883a7076a23c44cf898b1346087c399818f0d621e244ca40e58dca06c4125832912c6039408e81b1049623c44b18029002e053c4ca813d04e6445208ec1b1118e001c1c782a7117a0ecc1dc898b131a0b544d18225079e1f7443d8367271a263c3878e3513422654498811c81cb06c412588c713360cc44c682d101c90cc60d8824b054e0f3416a89a11336001c1c794590fbe221c31187430b7e231c459836b08661e041b6810906610db61b581b1049e08e411a90290f0217740849039047a0c2c2fc869f10d21a0c42943298362092c372836b05a651bc194436b8546001a1b4c58b26690d9e4cd88c7092a264a198c235046e40b4137901a865b08d411b832bac5640d2194c99b1326124c4cf4025804a11ba192c20d18d90b8611189a6855f08941eb42ad8e6e1c02155c3a111b9006611180188553162c3ff4287879a275a142c38f1d7109563948c6a81d715ec07541f7833e17820f9c64d0a0107c635f953283830d7c71541bb8b0e1efa0d7c0a10aad02160d0808481f3002c15381b101f106561dc86bc831b58b4041418b86b257a209cc27d0e05047639b954882331634967410d8c8a3eda075c6911f0101ee13e807a81d30e445ad407f81f6579203cc2212add009623a853308c1001e0c589f701d6))) (q (ReplayFast.packedGroup 6 0x3c8a1e9c20f09863d0418e8e6f0e4611ec77c82150e3a0d1494d836307a51c76107829d1d9a07d400084c31e820c7473781df08f63be409385910e3a153cacd8f330b621cac15382a31c5e3cf401d881d0f5a1fc42168f2709960ffa1e9c20f053a3b3423d8ef909863d0418e8e6f024e1c742a7959b1e6607d4000842d1d4e3c9c79e83d31c5d1caeacf935a8e3b083c2618f4108f63be40fa8001063a39bc07381271d4e38ba261c20f08f63be40fa8001042a1c8c261809700ba09241a292af0fa21bd413995bf0b32585479344c38b2a083c23d94851df111ee18282d708f6130c23d813705ae07d4395800088f70b5c0fa80010e3a11ec395d39b0ef511ee18581f5000213d4107847a8e3b083c79186b582fa39d21e9c4cb27490dde0fa8001273619ec3238efc841f0ddc3b0820f012e09d402e420f86920f4c3b08595069207d4000872b0e3a085438a820f0e461ffc27a955706860d1432395cb0d6a52f419447618ec205ec1bb831504f2386a1bbc3770ec220240938315061e3d8c0fa800103be053c02796151f1d202617f83151e3d0dde1bb8349042a1c8c02e859507a655943ff437786ee0d243e881f500024e6c3b0c313062a3a621bbc3490e46085412483450ffe0bfc0bd83490e460854124834503ea000418a830f1e3e386c7b181272536016401a8ea706c60ddc0408fef1cba3bd43b092d51d791ffe1a481f500024abc27a8e8c8fcf042471747d18fa239bc1878e748fa30c4c18b8f2287e70fcc1dd47c99dd611823c0c54f0ef6566c3c08e828e073dbcae98ed68bfb29c4534851b14d5151616a829d058d0cbe1ae8cce83eb07d42a2832f0a2e1c7438a94530df50d2e1868d6a85b3092477041f583ea1c0c16c854f085e10b402e8249069605f4b1e8b1b180a1474601434b8a8a145c38e87150df61c0c217842d0b3252143818207042a061c02e82490e460d1c7e341f5869610b4381834b03ea132416c85fd10ae013c0a7802300ba092439182150b3252141a3854f0aa210bc0be84212c7a19ec2ba84610f921f441918f2f08f23caa3e8cf0908f23c1a3e4c54f1772129c5dd434b83ea13142648703042a1c8c73d817d1e4e05ec6f9834b012e017413b8249068a4abc781832305fe2e621a5c703065e145c2ca867b0aea11d476d846a83eb1c0cad081f51eea134c741817d1e6605ec702834b0f83025c02e8e0b1b8d07d638195a10a8a0b642fe87c11d06013c0a781271e1a3a0c393842f085a05f42108e05012e239c7998f9505fe07d403d47c18e060b642fe95a1065e10bc70287c11c8a11947d4847908423e523e0c219040e153c05781b502120454535851914d11c0e38a871d0a2e1bdc2a2c2d90e061514ae747038a9e0fc438185190a3e2e3a381c54f07e22e242928b868bfb17f4290854f0aa22dc42938d7a8bfb153c2a88b730a322dc22a2c2d90a9e15145bd8b7c8a8b153c6df44e3892a342a1e9c215040e10cc0c342d985b20cbc28b8207041e036c0f242d98ffe0ee4ad287ff05b2138c28f83d30f9232c41d9854502fa3cca2a2cd2d06ae306a271c3d305b21ffc1978517040e083c2a780db07660ee40f28ca51a4a138c1ab8c1089c7153c6528db30cd619e423dc17d1e810f4e3ff83b905b2146438182d307a50b663ff854f05b236446c483b30772325468b8d971b2a0c7e11486870bf90b663ff838f065e145c103820f063e11ec27180db281a0ecc0f28cf5193a347c16c835718150b6668f8d8f193a1d0c35c822905b2334410a87230fce1f6c3e6933f05ae05f41a144e387721ffa23dc3b91b390c7e3ff838f065e145c103820f0aa2146c3578d6b1b16036ca0683b303ca33c464b8d19026e569439b8809195e332c18f824902fa0efc10a85450e463ccc1a18fb905ae11ec27194fd267d0c7e10a8723068e0b5c99f87d10f820c7c6cd480986ae30123ffc32f0a2e081c1078dd88f93153c6d68db3094e3672381c5510e06146428d8d71092a2bca381c54f0aa21a3c24a8e648d1f2bac2928b0287a7153c2a883d30a4a36d42498d7e87a7153c2a892e91ad10d2ead28f750b26010c1fe817d084e10cc3f98f331f2a38143b4805b04f20202197c71d065e1c5428b86fb0f910cbe38183b90f910b66347834b05b20cbc1e947e19a76125c6ad47cb826e039a3e4c54f0f8b1ee46aa8d5f0a3e351a3dcc7b90a4a14646ac47bf8f122dac28d8b628f73353428d8d448f1314742948d588f030c747e7477b8ef63a641858e688ef70c741848f1e8e07153c38187758eea149cb0e477596c614645af47058c6e18e47ba95c11e051c0e5b28fe91a8d038e07194b88dc7036c0f5414191361f6444c882d028119a634794ec8ccb0e5497c454b863a44121b9c31d213d0c3624a84971b310aae2c98043099621f20fed339096d07d624b93a882a3005c48e866502a20d2400b82d10e0a0d2c3ba4151802e1994003838f02a20b4438283b9075a22fc4a08925044a22443ee887b0d621cdc003838f1272047449741b1a1720c2c8554151802e199431188cb0e0611dc003838f05a21c1445f88eb044a0f3c3f187db0fba1f643e6887b02a224940fa830d126e25047b982ab28ea148c37186691cb24b0c98641518f0e08940d880e1002e23ac003838f078608e411a8363031e0eec3a28373124224cc2a581fd02a2) (q (ReplayFast.packedGroup 6 0x4779463f8002374230ec0010c39177e00096188aa300043d7454f800256a227ac0012d1111ee0008640888b00046bb443b80024bda203c00110a90fae0008d7286db00049ce42d9800252ea162c00129e904b6000812c855700041f542758002521a031c00100c5091600082c484830004450421b80024f4a10ac00106d9083e000933c840f000497041238002048a0fac0010e59050e000821a82371cc4aa340e7831e1ac4203407984420e74b3f80788003214400040978c5a4c22006cd3f15b212546ae4001801a0002007c40d17ad00060078f8f0e0a0004214820f1ed2039c7b78f870b12176c23c80010866025c0a1878f0c7a1d74004844481cf0004214820f001e3e3c38295d31dae3e1c2ee8433012e050c6e788691e2d0176a19803b2a61003e000800f2b4200347ba80e71c72215c7b7805d08563da423c8c8a80bb0034000811b1e4e025c02e827508523da40738e391f0e215c7b787270e2a154431984790c5a2fea08dc1850001039e006820703ea039c01c811a840f024c0488702823756840068f75023600042148f6903ea017402f81851e4e025c1f6874d0f2606ea0fac433000100362178001842a00046f98241040e386c2c888a280030854006834903ea00042ef8dd5085a1f2c9ee4241842a07d40008043007637cc2ef8dd4840f085400681f50002081c09b84f51bda38542c682450c7e039c1208dd50f36177c3f88ddd1be5091610a81f50002081c27a8ded1c2a00342168df30086562c4ef4215801a0d240fa80010a9e0b6429c853b042a3aec9ee4215842a003413c8035001e09145a6879b0ece0aac99487808557003c00682791c92153c16c81f5000214e436782ab09ae003c5a6879b0ece164c01a87d126524a34ad2843b1cf909162a782d903ea000429c86cf042a003413c8035001e3e3c3828591048a1e6c3cc876710ea19bc34d847a85b3003413c800f2b1e0b6401a82151f1e1644122879b0ece21f423dc097084e4ca47b442d9842a003c0fa80010bbe118c21087e7001a09e401a800f0b2209143cd87672a261f4499486591eae14bc7c942ab8c6e0aaa10ac00d040e085409b847b114a0b642a781f5000211ec29c86cf001a09e410a855129b615d422c872288f7003413c8207042a07d4000854f08f6215c0ee853d0d9e1c8c04b87c110f91c8e01a800f084e563c7c38f6f1ed2176c23c805b0eca4ca223dc00d04f2081c10a81f5000213d409b800f05b21654a42846f2ba6563c76b8f471f0e38e46e98f0285b31f040738e38842b10b423d4207840e08540068349030d0036391800f108a003416c8761012e09f4ac7476182fa164c213876100b61dee08493348ec31d8473e84d7099a3e9cad08f9485b30b64391800d02fa3884ad18760801b1c8c006945b085a05f473d400d85b22114007800d1c72395c2168421012e38f413e8ed9296a3ad2006c00f001a3e1c2168421012e1dec7d1400d806a003ca19879b273e1dc445681ab001922b600794330f2a1d4c456842d012e050c57048ad83ea00042a795c5001e50cc3cb93010b1a3804a368ed70bb6574c7b7484585b2003c0fa80011baa21146f995c31bfe14bc70a484591620b646ea800f115a211445748b18e4605f46ed48af9c4a3852456c4d7099a386cad08e04914b07d4000854f26390b6616c88571bfe07d400085df10ae3dbc2c980371147003caa8485783ea00042a7855115ed0b660fa80010bbe215c04b800f0b0e21f402183fd2b1e1fa413e82d925b237e423c9573053e378243ec143001e37cc13e8ed90f2a1d4c7ae8f8690af07d400085df001e109c4288df31ed200d423c8f870b1a091c3c992d92ae60a7c76b4851801e5552422c7f30f3a1e42419c7950ea6558231fc09705b20172175c63f05d5202615b82a48fff159c2eb47e79f7a39742978fee8f03003c6ab8f8f0b261f42391c215040e4f94391477b821201ea391cde9001e08543918e6f0f023c9c2c9877b1e8211ec2ca948506861f4475293f9059a4f023e8c0351ed511ee007809700ba11ec76c478183ea000421685df01ce38ba3bdc1f5000256947998637006a003c2a784cb1b520aac1fd87f30d9e3ee43b4853d00b607743f3807c8ec3003c254472b892a2f5a38ec35d16950ffe31b8dce87a751f416693f886ef15bc33d420f87ce0fa47b4400f841e05f4007421986423f1a007c71d0f02003c107831d10ae10b439584cb030a1d843bd837707f63f4c730400f8e3a07d400083d32b863ef42ef8e5d001e1e0410c82070aa210bc3b081151b4d0f4e38e8e99007e003c3bd83d3041e1cac9f68593030a1d841ff87f30ed24ca438e8377041e09c47e98ec4801f0f4c38e85510fa250742138429001e215c3b0831d08421cac9f683fa8fa31c7473e831d1f4d1d8638e8e1b063a376a395c71d1f1e0c7473d46b584e2090a1fdc0350d6a0fea38ec37703ea4e6c00046b5a6e2130a23dd32f09850dde10781850d6a11ec0fa800106ee37b46f283170c8e376c0938ea71baa536c07343778e3a1ad402e8097041e516c35a83d308f60c5c7a783770b32130c7a38769099a1fcc452471d8d6a1654107847b06ee521418b817d1cd11ad635a8f63062e3a640be820e8d6b083c18c831d0d69130e01a805904e202021e9c4a52b4256943c0420f841e130c7a083d30632) (ReplayFast.packedGroup 6 0x26fe6818b6519ca26fc6ae4a3f8e7634ca2bdd5570af528f614a838c947730245db8bd885e7001c179838a947304bc0a14a379df653049864a35800e1402519cbe317662f145f28d4f17390d4e5e28bb106a62f42315ca330c5631d41cb8cde8c5718ac1ce8c6694672d543158b4694632ef460d8ba91832353c5e64a2f9752306c1d18b2085e70a5c179838887df0fbc63040e981d2338a4bbc36f12ed28b6053829a94571a1c3524a2986fa0a6a49bd3f5126e504c3b24a27850e583a512c2e90a4a149c5b546df873e1b7a511c30304621f04400935a94431d1437d4a1f8c8a04d250ec6152cb9286e054845a94331f049ad4a178baa0ca250ac73b0cce553c9fb4a1388f6536a508c0710869283e1ab8c5e941b1b049f74a0b8d7e07d2504c7451409281e38d86fa940b1f1c37d4a038d0e1cf498c83d09403555482b49ff84f209bc81049fb93f609ec13c906093f747bc13e904493af275c13d826f22f527de26b84cf244127d6804827121bd27ce39e83d093e3210c97f940293d30b6c13789e893df09bc81149ed8b1659b42fc49eb90e21fc46ee49e985b609c46f349e7a6ee411a4f2d3f1048d278ea8584bf12d52786124826704370b6c10d49dd8c664e3461249dba44a415c13b917493b34d6c00d88be93af459c13991ee93ab069428749d3a0be09f491e49d1a9f62c6a056c209015a058a17ec381025e0bf23fdc7fb013d273e1e48163005a050c097834690ab069442a46cd8a061b324e6d04f139309f490a44e9849613a24e3d3a112b927162938525164d270eb2a8bb317ca4c145f147758eea35546a3852116c927065ef8c19179a2c844dfc73d2c3526f621a85b72b2119d623d8674937745a413991fc937309bc8c849b78c2a598a4dacbb506a62f5a4d9ce9717a926c66a6810b1a022d7c6a58f851a8d26be1e3814280df2f0403749ad8e8a18cc38d96289357012c22249a9964a2c441a98b14934f1c5c3948632934b43cc8dd84d5236d268e28c8b888f3f09dc2d1879f1c5123562c388d493431c447e6499f88ca4d624cec0430b4609cc46f40bd8b0e00d405e48d584ee23524cdc563284d02f613e80bc933311842828474932f3aac9c549958b2609c4991499384522232081d171240e483404cc5e3013211e4a9281029323016413892ec931f0f24194890905b205924c6cc81081a31ba3fecbd517da2f9c9a18b92893f11e472c87fd093d262e29d86190a8501be037808706ba31524c4cbc317ca0d4c61045ad8b5a1a524c3c909068525fe484948e92fb10cc42249798cf21bc449949778bde0ca24bac2050426061a0fbd47d005a256c0fb49738e761cc46dc493388f619ea107c3c703ea083c499496f8d8a0e324b6c7190bde24224b5c6cb266d25a6237847508a214f24b3c4f5279125960c1817d03c9113e22792da92c7008c07f496188f619ec2b1869492bf1f04132495d845a07924adc71906f60d1a4accfaf05f12456376891492af527425d4955921207d24a8c06904d5253e0af807292971cac53d4949843609aa4a3c223043e2a1a4a1c33b03e925062698764926f1d9426b93f492671b14194493194ca2b0457694ad15e524be24a8cfe8e0f089c06587071e3524b628f8d2492533bc404049278a321494693468f8d1e146428d8af2924b522c1c686cb0975248e1e585b726d9248656e849315d9247626684d72199246e27a8919825a4f2248bd0952142132c84c49158de607d2489c91309a613549004913a3f6135c90c491189a2444a487cd9b1b4614a45c0490d972214945c6490ba2264864267921092131a4c3488328920f0cb40a14905834a144a481d5ed153d240611581e2806700cc8f8458382d605dc0a1425d8d36160c12e48ff800e1d1447ec5770df123ee2dc8f4c91a3234485f40338066490a47bc1550a7523d6135857d02c6050a479c20b11e3080c0f348ef83ae07340a144f989f23262475cad915a2197c56d48e98b2a191c9f148e5a3e60c7488448e3824e22ca179c2f30651237e2c290e491bb05fc0b6854e91b305fc0b6814291ab01642d1959291a705bc0c0814291a31a6c86048cd8afa050a465c12700592326089810f0285231e2aa94df2c21230e2c3858d21a523069da95528def0cc437b48bf896222c245ec1b70db62d0245dc591007e55b245cc58d0b22452245bc03b1df510ee05480a5087522d6aa980950ed50de61bc837d05490dce1b990d691670b6417c48b18bd21182457c6db0bf522b62ee8df0914b12c4289438387060a6a451c6bf03512286049805c90fb068c42bc19f00591f2e025816702e6153c3e580dd038e018a42ac0a908bd21462808114908b080ca4c4843879205840a14801846203c40a147e7a7c611ba3e5c1510a9e012c27e80dc8c07197c295860287f3164c1fc47c180da01a40a147af84164d949558617091d1d8e09986511c4d09fe01b88428067448c831922f00661d8c3ca81ba8067016c13f80328f1f12fca014781888a071c0a147658eca1e0489e84d1224d1e0626284c722591d9689c91428ec31efc206475d81fa4efa3a6c0a702851cb6358839b10011c9e22e845b0bd21442391cbf70a362ffa037cbc11732021c1a98b9c8003000403745b7800216da37fc0010dfd1c560008a548e0b000473f470380023832337c0011dc919660008dc48c83)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc45ea8a0317d538ae9e48bac9c4f0c1477b46d9a8f6487c36c92169c4317746ea4665950e29ec546866514f1386e18c92009c2b0774a4649119226442c48891189c1f00f47444e0d8bba3a22705c0a508bd381698183fc9bfb4dfc6fe4dff85a6188c46fc8df14f937f6169862311be29ec2068a86815b08440564cd9892a336246fcdfd1bfe237a701c5a3203d37fe08490471caa407a46fcff5216200dc46f90a49bfb414408490b691bf168c85b88df216137de8fd9215209e37dc8b647a78f4e3d2a6fdd3bb2a72286a6fcd1ef208a47948b38df7806e393a53ac087173a29d4af98ba49be747bc8f2899d22cd37c631984350002390a5eccbd9081a30126a6c2d3042e27a49df8dc291f3487c8d3920111f2415247ec2d10c6218bc16981510c4602bc151829f013e284c47e85431a9a244c43791189b9727a46c886cf1b9537be1698151041e1c64a794d4d936640a46a685dd1b1137b6105827493df40a46eb937713dd2dde537849516ed2e865d08ba9092a29d26f4cd4d1b22541c6834de5a37a3c8438a4de3859a01c26f0c54f01b9376e166935a9bb3466c8f491670132479a6eac58d1bc6091a6e9d055063a401a6e8c4f50975372e23d942e9b8f1c74b054dc5862a0bfc8214dbf852e0ca2391cd730e4612543474db998322f7c1ac8ba89b6f01bc0a78161003a049ca3e833e9b6b4f8c32e8f592afe0b64659434d8bba0d326d4c58d2611369e24a8c969b4b4fc41214da381b20a7c064846712da15ea6cad61523c9364681489e713d617ea6c4d14d04e240b26c3c6d31d963ce447c8de69a6b007469a4d83843628626bfc04f088935f65de8c19069e2ea26bdc96103e935de119874907c502fe0ed8007017d1d665d48c0d180a2c845e68c11128e1d626bace4b151535ce9f3894a8e0712c43814d699fea09f485b4d59a6ae2c426abc48f01f651f26a6d02913da279a6a2c59727f134fe4848344858f187c07e82c69a7b52bc19448b1814222c22dbc1f50b6e1a5269ac01b03521f021a0c909068134ce0b293c09a4f00dc03e4d178b0a162c90d4d0984e2459a570cae12839341eb2790549a0b1f04a3e4cff8a462bf2678d04f0daa414a676ca3905f533ae2a0848899d3306424c8a8a8e831d041eb8ce7abaa36da4d1c3f10a4a268a671d6011a1133466338395196129061c8839f19d5047e08f8a4118e5333e18491c699973e74184831d233132f696e82a499730eec659853c8a0711d42378503116132ce4b5829d0bed32be66f83991a59228691a88a1217d32466818ce5072a357a61dc633271a17920a2c5a302892c2e61d8a9089c72b042718d1895cf2c2c5738b07092e360a573c49309322b9a647d0ad0616431a646d2610616474a645c1a51435320e2e48a0287eb0fd46378b350742321a1fac3f51a120e8c5a743f5873a0fd263ec9dd08dd31e620c844d06512cce1048b3281c72b5461f80e31a7507660ec81cf0285185e24580830c2e12aa636c26f2c2931ae0d2851498c312c42884c5f8e4225b262ac2fb2ace1542585cb0b1b7212546c34a39825628e24a0c6110b7924de90e830b23811d9649b876509aa2502605d115061247025f7c6eb0cf92f9e6be85751c052daeaeb8647135f04bc09589af05ed20f697e883d16d52f0e25f851097132e246ee4a0b8e8e282a5e0d56708f52ede53a8bab09322ea23f0cbb70fc12eee6028c0709322a025dccc97081a31ca25ec4ff09792ede9b18ad7092a34f25dacc7d1906124c6404a9d9922323c54e8493154918766448c9709263262122c61d25f609125d9cba11756124c5d44a9b99062a6c24c8c809727010c5c9483da5fa20f4269928692ab0f244aa4bb1834a14ea5cfc53503d51f9e2b685650aea1f9a349c69329012e4e01d803f21291f863f08ad49723066c5164b83970655f25c5cf590bee55f25c4d31715bd2e0e2fb95d08fff15bc3ff4b819a8e2b4424c8d4896eb2b042068aec840b08140f14a6d8932125c676468b96ea29b424a8b8a8b4b4d4473993510d1616925bdc541091d2dc65f78a7d09322fb25b7c03d16dd2dae92f84d524b12d8e5b38d051ab652b46b14b5b96ce17245b44b598926344a5a9d39504352d3667385c919d12d2e6748ce70b922f1a5a3cb47062e0c148814b47a3960c248904b4186325552599c20103c5025e2c080968283147c0a04491899a124208ec7350239178600385e0965f163470049458e7a2512061c0ed0185035e01e80d692e71ce44b94b1184464df2400c3cb100115a639d93f6864f119c2b440e5864e039217ec64f05f90216361808495ef0b4c0a844c189fe118c2b2845f0046159c260421b8492086a43bc03710ed23e62ee88f895e7067cb0b4aeb878235d23acc3970eb12b8e1148f3e8a8f08e42a34ae1891a01c256ecabd125e340a56ccd071a12197c6804a55862e0c6488c4a53aa2a03fa528c0ff02850bce0cf82f2948b351c69a849515a125de169815112ed0cbe1978cbd06aa34724ccc99908dd287e3238a1e9487290c522839f07422cea527c3432aae058a526c00709fa24024c3c987046a0cfa525ca4b149a0d645078bf0949b2f541ad8d0694972e7c5078c6e9493283c599835b16b12506264894124ad116622c845b0ada291e00d935a948b31d41d18b5494872e3c696839d1961290668f83a316a5) (ReplayFast.packedGroup 6 0x294271cc11f01d235343b243818416080c0f14335866a0cdc1c08325028538167028e389c7f0f141e380e89bff0e8c6ff4e3d98420e8c5924e398632389e84482712321381618c8b3184fa09cc81543efa02a0a1e139900081d30fbc598828701d1361e3f58d86957f124c24c8abe87df0a1c1f78b309bff0e645894dfd87462f926fccdc11ea137de24b8d0e8903120421a46ad81ee1ab266bcc6f169e0e5c66b4df3a80a54140cf95d69be34fe45084def826a2142531c49314c5094612883609bdb0f141648bc09bd3150c7768da29bcb024c13f4dcb810a0bd20eac1d50396050a6e3c317063244b26dbc77f11b658c48354db5a04609cc8374da382fa24026c8c40d2b75193e32794f28703050c1c08cec9027204c2c8858724bd361eb0a922896a72d4c9ad47bda0f640fc82f90330f7a41da6bbd1d1236649443de924a97e72c5c2958bf29a3f55549114cf5993a146c64a4cdb99b6347c1c88cf4995714642928caa99a33344657ccaf073e0e4467d49d193a2301261dc22b187535ce27c937b0c3933466688c749a9b54e4acd8387070a1934a304d3dabb658da496c92d1a592e1e5c7851f170d0bf6ac482fc993f12a492c4c7ba0e609c48c24c3b83d64ee478a42fd84ce257c17e821a97d7566c64f9372919f12ecab38dd08f471e8c4674bdd89322d925b9c68b14d6125c5b949af935e0be2588c67b290a1a441a34aa99a06597c5b24a538bd24d6251dc4fd27a128ce0eb81cd0e09262670285f89147099c10d86c1114525be2b1856d0ade3c544bf48a384920b6c133826512be086c00d801d114525b65cd8b0f07262e7246fc96d0d79236e46d94112276132c89542e1896214520d4c1a905a2252c0d4896f05c20b4c11586232c7a26243a282cd032a237a4c4c96f0cf238e40d4963d12de0b440d48dfc92df0b844b781a92c7a076c0ee8623141219e44c48a05acf22aa40434989a40248744ce917292df06a4b1e82e105a605444b686bd07720e3c4b7851704562bfc74d82d114664be4518491d97da3a1c5f44917922e247486190c6865f0cbc51d42e183520b444a5898905a20b840d48dfd1bfd26d62958b2093532f545f68bf3162e2fa41d09416931306a4b1e4619936a2ff21a9ca251dba357a170c1a9140a06a4b1e861905460d4c169829f026e0b440d480af13420b8499d8189131226a46ba821f147614ac0de878510922c44b2b461985460a7c0d482d10c32188c52995390c4637dc75b810a86a706a41a98a058e8a18641518a0494a758f45138df886a7294c0d4963d27be0b44057829f05460b860d487c713420e2c99d8a2706a626244d4818f05c2595a529c1a927be0b4414f82a32c7a188c3e3838b144e37ca4f7c5dd0bb646aa30cc9ef03521864169948d013602744d3858293df0b4c30c804b035205444d3829f05a20324151832d2c7a05dc4f7820b0f0127be0d4817713424cec3e3838b00de269c3118df9144e1d146f84619854618624c7c4571211186630c8d770352252e4d0933b00dd18660d4894b0c3202842a18745187518661698f8b27be150c29d87450c321afcaae8514929706a4b1e8d77108a4f7c28b82d30c46119c6fc87c7093a0a7c1c5962f081a252a4b7c22b27be25b40f24969aa0e31ea47ec73b0d3923e619886f88eb30cb4039472392124cea13ac517131906a616886310c5e174c2ea827503521c8c6da8a4b054a0e3c16886310c5e16fc3118d87142634f45f54723835209d421382d10c6218bc16986230912292c6a68dc3142636443678e38835309d421385d50ba60b3416886310c5e0b4c0a8847508de23f40bb8723054a077c9b781a900de36dc99d898f0d22004c22680ff13e106a623a82a52736077c1c7851708de0b4c0a886231b0e23e469e8bd903521134247844b0652082c16c896f17ba1d620d4d36f02ee0b4c5298ba10246160cb3c85050152254c0d44723859a0a749f1865d2afe37b439148fd84ea11bc23a8517084e17542e982cd05a218c431782d302a221144ba9291091e284c39182a5071e23f40378161131e4f442ec89690d9e27bc6b98db891fb25d423a851705a6188c47c8d3d17422f64b3c8bad0eee3742391c29d27c60b645c142758baa174c16682d10c6218bc14f82a30e4609d402588fd00de36dc1e494031bde052c2a848fd8e4609d40b58177053e109c318862f05a605443118d4d1426153c69e948d1b86537427e427585460a7c2ea85d305a218c431782d302a24f7c4ba827512da3e2c47e8551280601ba4b6c0d5018a0cb49e8472385460a7c16682d10c46036c06c87231b6e4a4c093896d1a7a4a5c5ce8ba9161e2e8c53ac527081925b616886310c5e0b4c31186551426372c53a8e271e411c8e06d82a3053e02bc21385d50ba60b3416886310c5e0b4c0a893df108a25d413a848f1426371c037933b131e368c4b6845127e61c8a6e3c6310c5e25d45098427108a123c16981510ba60a8c2ea829f27be09d406d80af05a2188c69e8ba11bca4cec3c78da30eca4fcc0854d3da05236242ee8de88e4734f45138723180a3adc4e04d3d93fe371caed871d8e3a33623a6c0a30e9909d613a8d3c97bb4f9c5edcbdd17c62f6c9a08bc49c7321bc85c921f240241548b98109132138be09385508faf15b43eb4ded9bda123a6f2c09f1bca284c38a828497d7)) (q (ReplayFast.packedGroup 6 0x234752814301de03b43c5880105a605f44f480d308de140c02883db137a1ffc40787cf07d6377c310885103ea04d419b85ac87b71bcc1ed49e98a2e023475282cf13d13a9615193a093d305c41a482310f160b4c6c889e8978f3a9477949e99a8e35746a88b651a063204343866704423dda1e3c6d305b60f1c1e2810126be0a8c4f485931c2e2f1c6f54f618a6251421c1d0d503de46ea192d51b0cbe2eba053c0a7064a17ac1c14f5f8eea40945e38f549e13024c2234c0398ba3c22600c05b2c8d152e2a591e3061245225e4c59326e92d7e5af8d471a9651dc680425da3da47248bc924104ba48f258dcba318022f246048c0516363ba46014f5bac6e2eca693cd2723d647cc26591e49e1348fc911905f0b164cb24b9cb97177a2f3460c8c1b182e2c84302868912e6197c7844ef3a4563bcc91e4f57973a4f9c5d44f55a23e48dc91184cd17b13d4e1728f4d0c12149c2498b189e9f09f480b4f4d982e2f84a0b8b2280f7420c935807b25093d2637e94052c753d1e22e81549a0f0d6c3338d069e8b4ec429d4f419a26124c6974609981a2c845de8c11179a148430449878462257c511856d130d3cfe8fd855b22253cf6054845c9def0d8cae549cd9dee27321bbc56306ed3cee35f949c9c9f198ca614943857e250a6d8c5990cf21bbc7274b5998ee4f9c656407980f24be45ac40799b622e3403c8d2a9e6f161c316908b230e4cca79acef125124a1c7af926c9e67191c09749f18de22f04a6349cfaaea273a325c35f28064cec388864b13e20f8a693d04523ca47cc2c78d269e630df47554f2f860a0c648214f2b82e22322693cd27006e3d92280c2392bc21402793cff51c2e4292791c26f230509de91e905f04ee45e2285c0e92c6d04c6098850a8f9308341058a392bad142e054850b0f91369e6d3966886d70dac1ba4367aa160d9a790d0252cb53c1e7838f2116864a1c18591de9e43475c185926c9df73bec9224f1fa1120c7480a4e7d8e3e1be26fbd26f24ce4e8c8984da784de462a6bccc1317562f84ad58c1e99c7084409a86ac94a315dc3e3416382a2058c5288346948329046714d11abc6216a55fcabf1a2212646fb4afb95f612546bc414590260512567d445112a2b3a459ce7d11653226393850e971f2a642068aa496f332246d38a9e967712545ff472b881a1caa538cb79171e12545384b37966e2cec24a8a5a9e37026c07f4f19a19e09f47fd414591b605143bf4f13802200745314f0d899247e2784c52b288d3c1e842830b207d2bb6a40896f2a4526d657689b5183533e6210848a99ef008c179829a94db29b467c46dd8e621b7262cc6b119ed1efe3c487bf16c9215e1c28c5910ad38fe1e48e3f00de3c82782c14b04293c0e6f481ea9dff320463f8525190d3bf6804827d22413bee89093a324713be68718271201d3bde13c827b210136564fd8d949dab0b3477a4eb99d720c3c76a4ef5886a01c40d44ec797362ebc1ca8b9c9d4b447c18491c899571d9c7634921a6de523cac6451f924232ac658851f1949386e1878e1a9c5b239478a92969bf753bc472400baab6002a3c4c7891d4933d696e8dfa924b12fc4924cd581f6539a161c069058530561d494b694170f145054b87875638b2465c239119527f60a882d313f924f60a882d3127907de0b181f691eb08d447a49618e22258231ec3e90c79276611a89d88f03012c3c049a399aa595a492c1311249051e0a389a3170d248667a8c968873305428e8c18869710e41a58920921f243c2b393ce9a7f239433f9296815b02b469f4b73a416480c8d0809922d9298e20d8e828d171a2c5b984990d16298c5b94ef380f6417a778d09b21a2133c865434b89320d2a776d63d0b493bae2be81e88c9f049c3274ee5a5464802327c67f0c9e0bd2770c0d900a13b7eaf78abc825f0be417b812f27753b7678a867f02c219ba76dc56f0d22059276cc0890bc1085612482db04293b5eb0a92009dab0c549204a55990e31bc1ca8c6291cb3adc52a88e49bff022c044802c94232844b1e4bd39bfe2f4c1cb8b269d9b0a3c78a4ec58952479275dc2272a753ae695291ec9d6f0c4c187831522493ace82a904709964132556c35d06aa2ab2755ca3905e93a96ada8d5e9577582cafa8abb072629c2750d05d021242ea74fd0bd0212417a74ed11f063a490274cd22b246646b404c91788c37106430d84889d2f53ccab54e919ea22a6a746cff1063a3ffa743c20b10aa122a722c48d00e23912742c54125b5390e5438a85268229e2487d59d033a390a161c2c304c91a3e347890e9c8f391c1b04e838d5a123a4adc95b071939fe88d831d245139f61e382f485c30694170444f805a1ab42274abf957e2b22005c1511f16002a1edc3db0e9539ee75b89d09bfb0e746fe4d359a6a4d6a73ac37f1c5d39ce839830b207907f60fe82f6957f2afc5634e6f80d603fa734c9e3077523c624787af11e11d663ac802c99df126424a8cee9ccb2cec52d849916792bb64e289d0921f243c5764afd984230642948b24921f2c1c28f8afc921b243c48685270a5636ea4b1d36f088a258c0a74e6183d24ee45164e5d8a8e0d8272cc0c501aa00b272bc3331fc9395613e96149c9f2f0433d4e4b86663d42724c3911625391e48482509c8b122c24480fb2c81390e9e7959d0ade2292528c7c10672) (q (ReplayFast.packedGroup 6 0x19fc99d86810b7e4e6c28b838f176659e476b8db92caa4f9c9fe8f4080f315c404680791d4a0a8c03dc42d001e023411882d3022a2114a1c8563144658f4b2d40798ae20b3c151800f011a08c416982cb1d4a045414e80ed01de211403c8a4b2cb628443ff880f084e34149e7845d06ce1dd45b940798a76150c37986ed137a1ffc40793cf1e8d003e167817d02e201e40468007021a08c403d80d3080a2144169842d26f60b2c9d0811501de0d840078a19066615b45798cc10549003e00781f7854a11c4ae887012af9003e003825506c20d2428b82a5001e58dc0fb8547169218ac249840d1c0a31c20fbc25115e61c4438c86f901d1003e1728bb31ea212fc2a381f72c6658bc249800e83ef3bec7a6862d1d81023e28b808f05ca07dc2988609081a2f6a03dc079000e0434210842d02e205f4046810106ea03343fa85650b322324105836100f6123c7438617031a10fc03f8701066603a47a88eff178d01ee06687f50b321084216808d02e205f416983611152001c16995c9176201ea1bac08d021a08c49bc93a1059601e4216817d05a60d841ba8a1906660ddc3ad4375800e0954b2d96371c0a2ed212ac5990cf652142ba8e4680f71bf4b2d902516960ba203cc10d084210b40b8817d011a08c41698101071e3a94400878b04aa0dd40698405059e0a749488079046a257c50c833310a20ddc09a892507761b3c20e807b0872021c30e84e90b92269428090d52cfa4a2a280c4d50cc644c4600901489d331dc6569417167910e6402827d038901ee16981011e0e3c6403d80871ae62d6431692871c9e46da20ec2d302022ecc402881b1686071213bc2d302023c1c5d9407986ea034c046817d053a0434167840504aa05c41188ea50f16050c4008421085a01e20fbc10b04ee27144b9407986920d8403c83bb0a02256a03cc38f05a6040436789f127e60d1c25f836700f20cac843858d03ed01e6169810105ca3d3403c8bb30706199c21c8b2487073cdc1c1858d251501e67a68bb31e6a199c03c4375859e1074086808d1d4a05c411881430f160954274842d05a60dd2274c0ed1cb61c9c2b285752ae11076046810d04aa05c41188ea50f162004210842d05a604044af8a190666158c2b783770fea00549e483670eea3c1c5da4375853a10741dd89e306e91076a2783758eea3c8212ac171046202340868ea5028603bc3c58801084210b44f4840508c60b3c12a895f2c7e0cec1998915197109de0858973081a270a12ac2cf273605c40be834906c2095413b8501197109de069808d25220a741678517071e04043678531075e09dc19587c32cfa421a13bc08d05a6040458d8f4d176601e43338f371bee49e48dd80992321095625f8cb9068e14c434884ba83ef4a44a6187c2821b0b3c086842705a6203c3ff81f70b5a13a4003817102fa0d24046823104ee396c08a934d0c8224640669359034a0b2c247807f04aa10fc9e08333083909de169810d0ffe07dc2d684e902e205f41a4808d046209dc464820b12320b2c1ba8df127820ccc2ca86fd083b1d947a882e917710dd6046829f04620b4c08687ff04162464066842703ee16b4274800702e205f408095c9034a0dd43ba8a39083a536c7a8441d980655546bb427785a6043440781f7000e05c40be808d046204540778051054a21446608e5d15e50436167808d086a07dc2d684e9000e05f41a4823105a609dc10593a10182033416580710c42043420e841b034a0dd42ef8775033e40945138f54883b1d2c0038c8b14a64d9c9ac85e5083a07d438085650aea1a5419b86751ea203a47ad410d8c42023413b82cb086a01c49d0829f019a030410581f70b5a13a4003817102fa0d2411886fd298a04344c9841b139e06946f98f5e93270b4c37e8655011a0b2c21a8071069233d4b2d96372b7615e45a68993155118860468277059610d403893a103ee16b4274800705a60d24080862113622d2c6019025144e596c0cf841b06e92d2e3ba8bf3144a1c0469e4621811a09dc165843500e24e8406680c1041607dc2d684e905a605c411886fd298a04347c18775204a596c20d89cf06c109de0b888c902e208c40a181f70b5a1e2c0468435000256442b68e5b0ade158caec880100e213a4169817d069218843a5867513662d8c4d889bd107a1d9477386cb16962d6c2e493e904ed1886003817102fa08c437e8f3b290a2a540288dee8b5b0b4c046823101a6030c9bd846f0a060b2c9d082cf0a2a1ffc40784611ec21d2c1f5935d03ea0a942d683371c251456046823101a6045407782cf26f6030c1698435137a399c7b0874a89d3145c0fb80070a760b3c27480af019a145428281a7034a335431048a986661d6e7a88bb48c430b4c1a48d91137d145679584e98a76150c35f8171046222a40fb82d3011a0b2c9d0811509d2203c72d8515097e4f34a5f44e9811a08c408a80ef26f24e84165853b0a861afc167851705a605c41a484352b22102c038856d1cb6145425284bf2a06596c6c88c3f198613a46a841f78c4251440b88231011a3a940a1810f0c4205c4118808d1d4a050c07780ed0f162004169817d059e0a743ad805118fe1ffc4078e5b29b60d241b081f707763cec3ba84bb131a1d945af4c7f8eb610d4ac8807106ee15b42b18e47097e0d9c3b2877516be31fa310c1710462) (ReplayFast.packedGroup 6 0x7549548e7c8ac30ee4b24851526920a941c086fd0c4a038c96d88e70aa7003c3f0451587724d2406780e3135a59249a5810f0aca4d343f08501884212220b4c14b1f89038e07180bf02d113a6478935889271c44436416982d20ee407180cf01b64d2c407934d2c92109c24487e082d3003c27483b90926165437e82a50aca038c0039597098607540b48291029a0cb20b4c4e90772124c2ca86fd01c6565c2b282a50986075416a8169076d130e15c84c289d30ee4274822b01163b62274c3b9092615945998381054a10b402889010336001c2be8a2d056e109c039449381c6003c249817d017e0ee41db82d5054a0ae4acb86fd02d60752261ccc1170e0b52249c3b916660e0421680e3000e175c9fc84330b5e0144039857d1201083624c8d46840b0834102410f81b603543fa40e3885a0ee4003857727de1754a7082d10e8a0ee400380e3021e25541b041639b8e39fa087c0e305a20b4c1dc87210e52185412696490c260d840b0822b021e073406a80c51466058c00e92f5087f0a7ca82410f845605841dc861501c60a94b03817d1d35038e16882d30772001c21f87292bf6185412686130c22145c24982a50506292c3fe800d15ba1cf43d48ad5021e038a249c2d303ae073406a80c5143206a40308906887f239c2ea88e70772174c3a2800711f2284caaf841d886606a2203c58d1b490ffe356858287b75094a608e00878f45fc1859158870759a413d8da6866b0cd44d743758ace158c2a9437387da0ffa1b5c16916650d9e0c89448867f53742df85d3084e10cc352875d06924d6c0d442e585ca1cfca6c42e5982e1ce460c428d8c8e0ca213bc5dd05190956aaa91fa849b1c4c50342379f2e4462118c9b513a108b632f954f29a507de0fa83370e2904d601a8f10822b14dc0f5410fa6c20aba030c06101fd04361058ce282030cec13340f38f8223ea078c5370df903be388865281db0c2c8ad40e588d21bf2069c5630ace2562068c22d01a103362d99624818734ecade8c3e811b3604ade8c50802f263c62f400f811a003c067935f001e033c00b800f011a584c9d08407001e02349d08231022a03b45269613100251f4a3781ab05a6040421687cf101e183c51d895d06920f6428b939b07722f249488025131a596c4378c7b07fa1fcc3b9800306e642a44c88ffe817f1ffca6d4017811a005a03cc1df146a075200bc00f046201e40a6814b002e02fc066401784624de44288017127a24e4249892a80f3030c1188079030d030e0be80c2819b1e049958a348187003c067800f069206ac11882d302024de408a96132742271c07680ef01e20e0428b83db27360e3c1ec83ad07720a7494880cd0842034c370840508c62d4c46780c318aa045c07290870f860cac2ee800301221dac3b992d510e60a2c78b8df707d222d402d824d204d03961698101176659e41c18d79182d034e118800f022a0e041ec8349046204540078381071e271c28b937905a6596cadd840d1aa235746418d5a819b08c408a80ef01da003c4e3937905a6040421a89bd283a07cc2818db72c99030e09a802d01862d644b8849312f5030e11b881b01ca1d5466580990e150306b0a8e72811f0cfc349948e80f7082caee968c80f305740af836b2c2500be003859b11f1003e046800f078a1c5c38f935f01a60a8c0178975078e50c437c8e3e805f315c007c08d0462003c03c800700f603040668561011e00bc03d80d3001e03340468079000e03042b09431085a0b3c07986fd018627344fd8775144a1c04aed40f380f6034c01780cd0fea15944cf800f011a01e400380c10ac2159c9e780af059e0b4c28b853b02aa069cb2d810f2b7501ee017842d001e01e4046823105a60b2c9bc81152c264e84422807b009e100c40389872c7a03cc6d881f681e74a5c5d9408f81e626aa017c00f005e03340468079000e0432017c02f001e01e4167808d04620b4c9bc8115274203bc422808f279e11d465e81550eea292c82790b523f6482c2c98de4805f003c03c8007005e0334046810d818204342b0410f937e1ea42bc410d8462043c22240c385a6596a017c00f011a04341189379022a03bc42280ed00f24e841658a111a0a0b4c04794db101e16fc9e780c3059e0404152846f17923d148148b831ec2201c33f802f26761a0412a89ff1492283c08f8a4305ca341c4b493fe84ab279c9c587f30ee63c9c05b80090ef6349c759811e821b01e4118808d26f204549d080ef001e211407682d3011e4f3c06182cb059e04344078d0529b60b4c7a28f61176659e46c38dfd1c7a2c9c8c48b14821b023c00384352b2250742b1856d06ee1c8c69f8bb2818714ec65e8154811f15bc3ff959080f3003c046823105a60e3c2b8807901a6030c16582cf022a584c14e8ea501de2114086842d0842101420188cb130e0cfcb1e92b9011e11c41b38461184a1b244bc8f5304ed023e0378cb9075e023a086c08d001e01e411880d3022a2114752829d059e0b2c061857105a60404a29846f0a064e6c28a8bc9101e34142308f6119720eec4038363005e04348148255141e0b941ad8c7118ee124c63a42e59e8234aa12ac9e71b120ff42ee87f311821da47fa84c32149043604680791d4a08c406982cb08de15c406185030a2a341400782d30ffe04544229453059e203c2308f611972)))) (q (q (ReplayFast.packedGroup 6 0x15cc4b7475d84f2272227bc6af0a3613da3adca4114a91d563d18ade8e4f0ca422889768e470f0439886890e191c7e003822b1dd51c2e02792b889933bc4385805d09924332385c4c709aa426235dc4c720210d4e35d8c0c83ab07545f28baf073a2c9a174c22b0dc90a1631689ca846f0d4c1744101833a112c45284190ab901761429019020244b411b805d228d0a168a48101225a162c21991470c5a010cb0a866d2aaa267413d85dd21d6446487a8065056e099414e8e4a80bb5854138827921d6017488c423782023954896410182020a142199019084644cc02d88b9026904061428433203208dc142843302010a16142842f20310a1614291488e070424a4d4285a28e0a14850863f84fa19c4144c7950ea61c8a142c2850e16451a142d147053e452487a85dd04fa272a11bc2792231040680c805d04e243aa02ec05d059a0a1202ed149046e01742d8826706660524190947d003a040411a843320323a54317863106da3d4401a858d048e1e4c3cd87bb0fe221849c5913d225a165c381405d88664064151829d214243d42c6875502124e1c0f7805d0ed50a1674a82bf056e43d414283630c7e05241b2912522920a9c219901905464eb48504285a2920a2411bc433203200d42d8826706660d249fc8597225a1c9c3f9879d0ce608dc1428790851310cc80c82a7056e43d42ee8755214200d445c828925aa1e4c12393f906ea1c7a3aac433275e406231fc333264e3f2c00e863f0c624fe202ed2d506c60244219901900621774138805d21d616c472b814900e216b416e913307d20252393c42d271644b2391c5870c5a4b5c2e7471f85463d4238ac58703251c2e31691488e030bfc0a441fda67207f425b8dca8ddb092416d955b00d201b447746e18416080c0f246d9a642021a352c2110686254234cc52919fd040e08191a48997132c772921889971a6490884cb23f51a6695184c723f11a4e0ee86fc8ceb19d41e5c3cb078a19ca33ac9a705b609240bd842d02fa06a2339c00f05a919be14f8c1505920a6a331c6d923e647b436a91f08ca717dc074853303d51896277959a8c4308ac0078151011602240b681d90dc911ce62c84728c2f14cc3f0460fa61a024ca9443858336193c1c2460984f626ea2d5c2bb0b55174682a830b2071163e2c78672866b001c51c82fb066a21f4a55433585b20cd22dec3052aa916ce2ee9315261116beabf8f2c877f4bd44724217877e085a2d6c00900a60a2c153935a8af31c64388821b020115de38883371165152639e835d10b510c61df8521042f1ae42a4889e841f335c1078b4507222cd2107c393073a318a0bfc00d15ba0d746e14149841e47840bf916504e6168c0a490430ce2478c3ca87531eb905268f18149041e478401d90af007e441c02191d5001e3c743e5846523b64b3421291d88293083c8f0817f22ca09cc2d185870292083c8f0862d23c5084e0848994841f083c2199042841f083c21691d4841f05fc8b2805904e2164c726417f842e05fc8f0820f059a478c10990430b1a223c6a291d4842f083c8f182132086085c85782a3239e00d415b91990bba163415387e90fe61fb496a879d26020a241238399165d084e10782b7233205fc8f091e30bba0a9c21891d500863774aaa8dd70fd24b541098289215e0e6415191ce8ae31e9c40e421782fe085c8f0417fa3c605fc821820f056e466415386710f264b5413e85870bba0a2c004813482ff478c10782c900ca0adc8cc82bd054e08d478e817f238a09ec2b88561215e0a8c8e7929710ae25b4062822b0afa241a2b8c045008e42bc8838313270505fe10782c90596019415b82bd054e08d478e817902da05fc0a19107007e46642ee85871e3a022c2be8561215e0a8c6f091cf10ae19b407480e523a9158640e92d510d2025a28ac58704fa20cc338420f80e2476410791e10986410c11a94810ac6548c2b6818512fd130e2c3849f84fa560a107c49f215e16c4133820f1a8a47541519555252e003c25c420fa906410c31786310c4608d42d8947d00a6127c85791e30b1a00d415182d1053e473c8cc85dd040a47542cb88f9026a09e48e28101041e043c074449fa906410c10bd1e30b1a127ca3e821700a6471413c8864893f478c15382b7275a466210bc00f23c61634261821707b20a7416a91990c461a649844217815e0a9403891d928fa0074008800f23c608d428a82d50c46085c5c18109093e476a28ac5b106be099a261d47d003a004403885b104ce08d4049809123b6466414e8b83042e12e61af82d4842f18bc7414213854e0adc40e9198840b162c4c440bb81221eac3b793011d7a02ec1cd8e0083ab07541d183a117390756587839f16290346388874904a10106020803d214101e60d482d4809301e40248599021d01260ea80790b320ee4003811503d60e0459987f5054a004c0248625042619bc1dc80d1040a07ac37782a5042e045407180070972239c3f044b98972571a10bc64708f653ac15d95c68427166496d848d0a82571c32394ea83ab01e42cc80e3077250c406d85372bf6531495381d529d611c4152957d056e108424785bd2ba217449f141d58c8e3b7203cc3b90dfa4d242b094390aca013c28a82a52c92038c47381d50422085c66094eb024e01e426141d587721bf42b081cb03aa084c2c141d58dfa) (q (ReplayFast.packedGroup 6 0x2162508c6f10dd607d2503c6e903e927de4658a4e93eb1f0413549f182c22332349c1db0d2527a690c830b237d19a690b862d24290f062e48a1482b7019c0ad83c11096211c416875f2a1a19a24f0c33313c1278e2ca847b06511ad601a86b49103572c323880711020ec433c49df862e3e7a005c111001527463588cdc939f0ecc16a49c9858a25d24d6c9ad0cf1031e06384ba938f1f1c992439599b631cc63283951939270e34389bf844a15220f1c29d053e2e440f149bda10a130c936477d807e1df24ddd063032645f2148c00f02a203e414889ba82cf003c0a8814d02ce23324ddc32d02851076213842d10661072369c9bd0da6312461e89bb001e50d43f1884d172a2a4c11289bd189a12546218613188a1a1c2aa85490a2e16fc31988e7190a313c28d8c46937726f436989bb189926f6625800f1526126462449bb86ba2e520d6cc99035a367a4daca6516da12545be49b19b0a366a4d6c0bf13571d143fd49a78b1a51ac12147798ef201744d2c30902911de618587788ce321a443992d50f3a20748d1867120591aee9cb805d0d76404a373c6130dcd18264dd86091e452196137827b231d027e04f88648f97027c3e548d9813e236219ac09f0669188604f862091bb027c46e443b813e10ea3a6c09f0e9907de04f81f6933f027c6bd499d813e3cc24c9c09f1afd264604f89aa9287027c4a1498f813e3aaa4c4c09f1bc1261e04f8d3492c7027c4b1497b813e3742477c09f11dd1eae04f87aa92f3027c6c145b7813e16da4b3c09f12cd25d604f8cec92e7027c51c41d9813e07624b8c09f178125be04f89bc922b027c48a4583813e160a469c09f11a5252604f894892bf027c4af47c1813e1f0247ac09f11e9000604f80008dff027c37f4705813e1c1232cc09f0cb1190604f86408bbf027c2ef4551813e15422a7c09f0a9d13d604f84f488f7027c23d443d813e10f2222c09f08890fae04f83ea86db027c1b642d9813e0b62096c09f02590aae04f82aa80c7027c0314241813e0902103c09f040d048e04f812283eb027c0fa4143813e050a053c33b056e029a4b4c2bf2cc5246e04f891a9233027c48c4961884211aa1f8c53d08ce31aa0a3c1471d5a0fc46d78d968fa3134c3e8495d85fe0c4c881467f862a01722f3c12f280912e600992d287ff027c0a5814d03960ffa0b4c12702d2179c007895d0cfe12e404f862f1cea0db24aec00f0c620f843ff8ecd05a9179e2f383e106c119fe04f828f057638ba2f3c67f0bce18bc3ff4221843e08844adc00f1579233604f822b11992566205961092a300541768a4e927b31e4742493984561782499c4d7202924b604f87110e321c841c58e2e874b0c5c01f83a492570c1498748819876201a419c61329e2355a33bc5d7223619dc21691208cef16fc33b8efd2246402401a85d722363d0c210911c8cef175c217911a8baf448c41991211256424c10987ed2602025c87887f30f3a18b42eb900911020194b0a94330bf609ec15b86cf22124d6ca9185630ade0ccc33b8f50925720cc89091230c5a162c6ee87ed26024c2414f90f08ae3162c2b84881a1be448c41987fd224120ce2eb843320111ff6316899c8baf175c03a8efd2c291fee04f8a128fa3134402e45d780ea175c4fa96148baf175cb0a82792211175e2d887d1006e448c2c5938b021255543f6909326020a7c87893090c464d542eb83751ea11f4621391230b16447402d93348e53165c3fa47178b2e514a059c0b301625022369c2d1186d19d601d858d07b516be00780dc8983187c16a43cba98e10d21e2c31d1065027e04f842d07890f262c687d0878b269c1e542db88c6130204fc00f013e1ca438b86332b2d084e2c28f4a813f19d43fd83c9078a0d8410986d30b26027c16d8deb1bce277c3cd87f11e961b4a16dc09f0cea1b4c16d82a5085631b479c85af05523ca2109c6d304260b6a04fc3cb0da6027c33a82db0ffa394c1098e112c2a09bc0bc8f388ffb0a7436982db07921ff42ee961504de3f1c76547fd8da6188c0218204813f19d436982db07920a7404f87fd1f8e003cacb8623125a2204731892b1d9524b636982db1d1e3ce4495c26f0626563a440c59305b6177498485cf1baa3a24438826f0ee239ac09e8880924f17741024675815e19d404f4925aabe3412483c48f0d1523ee2d88d3291f308d41b786151db62872478d0e1030a09c480548e396262c7c58e93411641233e356848a91933a2c23848c1ac92239a45dd22708d248fa45cccef14d922d65328a5d14d229bc535934114cd22ce4fb93ea9153197c55b489f821200c43b4877300fb3b3c03e436586ca22b2436c463171518f623c85db0c79219619c895e90c301c4a3e843490b7181415a4857a74a035c6fa955284ff02442c5827e90a321d496344c189821fd4009801517cd00160028246906700fc45d8e5f19561e6a2bbc00f0aed1f2e0eb89188f4f003c7c5814e8f470a8c4d647818e421e9a392c6750f01179eacc88e28b57179c2d543678a420d9a079c72501e5192e119864a803f007c3d145778cea1f2a0b4c7210aed05760ae8168900301a46e643ab875635923fec3f71725068e0d18a3c8f9307fc3e442298452003c75d47cf871e38e23a0d4350e811eae2cc89328f4f1c944b047a38022298a3c5c2d11bd91dee493892c8edf) (ReplayFast.packedGroup 6 0x15949a6857f0f7e091c3c987970e9e4c040ae8441066a19dc2679236888349d49358c2325090cd636b8c8682bb4a2493b8e71250d055637e87bf088104ce37e80af026623947a88155023e1efc74e4155853e0f7c1f0815505a60634b264155aab6037404d833482672ce464e8c951ee631cc16782d109f1033e05080cf0a7503ee83c847920e9033e05080490a7102860aa80cf0142055429a81e103ba4bc42b58563009a4afc28b842d08420a7ca9c815d01f604cc0af88012c6e58f41a484c082671f8424488cf0e363b4c0998e9089830b447858add081a32420afcdc31e162dc207dc04d0142057404d815503c20a7ca9c8535039a0774978856b0aca15fc2b192bf0a2e10b42108e1f08ba0b6c24280fb02be338a257cd630932357a0afc09b0422200451d834903ee0f844c68a392cf22fa402e813f148226ec9228f4324610576050815503c24bcc0eb829f2a7223bc4ba87cb25e215ac0ae815f1cb1055605092f10ad64bcc026800f2ab606bc7c581a527920552050c04d01421e9c05094390ad6159c06293cf033a324c644871b1e2613f2050c00f0546001c02680a1095e556c7c589d5120a19349e444af85461b42050c2a3084202840d787af11e6079c117928f0aca117427493bf0981110674e842b862e0c6402e428d807e0c5c7ef4289851259ba109c3150e0102566ba8aad012907be8f6905f2a2649020b3c37b0d9902f614982d4812b2a2c5658351156501f6237854880ef059c49c4065895e4c2201bc037221610b401b910b00ee166488a91170c5a0194848842f200e0a7c151803521de2394710407780ca424401b910b2a6a00dc885911500ca42442328469012901960329007006e10bc8854065a22e16340329115021200dc8858077053a43bc9c381ef0ee609c443990dd2612188c6a24077a22e01dc88780372216019488a8597021200c4057800722120a942f680bd0f361d9c3b8807c817b16340188625287624ac86e805d21ee16c41464077a22e019488a8109006200dc88592e708f2108c886406580ca0424018827d017a235488690dd00e2378c1658a8880cb18b488b4037a22e01dc31183f70c5a162c88a8065200e223c3f9879d006e555435a88e521ba16549fc406580ee18b488a86231bba55543f4874f00ca437410990ef053a2394215910d15be11dc2d589ac842737743f6930100ee18b488a862307ee178c59786cf28510196aaa83f700ca16c466290ef26aa178a03bc21321de01dc14f90908427010c493911680ef084c803807721de1096048884e80ef084c803810900ee44541fb89951bba00dc86e87f3221216c43b985bd168222dc87b805d11d2443a109c0770866445203bc3f704261fb49808441222e025c03b842521de442498385fb00ba1b3c15b899b29011106803827d0b0a0424996407784261fb49808076884b442c3fe90dc80ef025c03b42dd8de211ea04ad113222e443c23584710bb60254886842505ba401c01a827d134d0b7636d82a322110256316858108f202543fc8c23085e401a04ac5db1022200c980849b0882146c2fa4037a21600dc14e90ef0eae445a03bc29d21dd00de8858593006e0f9c151829d212243bc88b80912c2a4e2caaa88770fd201dc96a80951d7a045c1b182dd25ea43da3abc5e32aa918962c686b48bc701742c887790bc62eb448886251c66443a2f1c05d2216010c3bc82d711ca0fe43f987ed0ee64c0459786d510ae178a312c66b175a18943ab45e3854642420accc2308f205643fc42858bc609f4142487f82fa3d4243cc67f1ba50026084858d1d7e4ccc3cd800925a11cd63a18735147d206621681a8900f1ba437781f48a9320645b48b1716c21a1c1698a6110f22d3c5b28807092a2d74309840d044e15242df88e7144921e61688818900f201c40ccb67001e2f7453048079032201c5b4481985a22d3a403c35d162d1c965ce840d175113c669c8e70896b59ac90e43dd8e1e0f741c44443a862013c32388070a6e381a002c3190b2218dc22184f110f221fc40c879d000a12d20e8c1d10e4928e67029636946b051c8124a1185a60544227468d94de2c343468b00935700d4b11469981aa01422fec5fd0d322c0c28e8b068cff0c4c33f496da33e272a42fc9ab0cf11a5eacd86968a8b25b411c8b15072e2f1211cc39d1c91086e9818b2e8257003c32383af05f6007401183b525fe1bc4375812b04721902095c12b0c8e0ebc17d801d076a28e497f88d314661bc4375854504360cf49ad82bf1421151699d81a90e421512095ca330dea191c1d782fb146a04ac77793732b960ed403c8a3910be284419e8a4b12fa1dd479f838317b1217e1018aff0582217a51ec58311a6014251cc3af2a5928d651982a30dea11d2519c647298d288e54e8ae506b22afa17bc21b26b501e61dc8647290a01e417b82fb032e0074011801526e6388cae585950aca158c11589011086079c40085370dde1ba49a695cd0a6e08e4391857b0e4218cc21482d51e021f8211cc1f705820b5430980fe80f3066ca6494850b32158c32382391446049c51983b704563b740a680a306e20ae415580789467066ca64829f1b45288e0cd94c9053e24021b7c2d302a20dba391c00711bd019e03387229433019c7284a1380ce547a3c6c0670f191d7e033875e8e1b019c386485980ce))) (q (ReplayFast.packedGroup 6 0xbe41dc867903b6003c0a8890f279214242ba85670c92391c1a0836d035201bcb1e842100610be60e481df05320a4400781510a1e324c2f486c30e5a1f1a14cc1db03be0a6423a842d03be076c14c847105f2052c1dc867908ea074c0b5817d08420f54b1e806f00632814018921e85f307240ed814b0456003c0a8843b0dfd0a6605e814d02960a441dc81db001e077c11581ab02a20be414c86ad0cb10be631187290cf221bc5e487c523724344944870100c90a66007817b02fa58f46e14291801e0b5405e814b029a03e40e3c16b03a102f60ef814b029a08ac0078151017a0a441498209038e06742be82cd01121c8c74584710fc102f614e829f02fa08ac0ef8e61001e02f4956814d0e3e4a9c0448073084206a214ac2910e9a05844af41df83be072c0a58ea7029a08ac0078151054a0a4414a87c112be13f40b0874c852b05f40078151029605340e5822b03be3a9c15282f905320aac0e985751e2a0a4416a8517280606a440c80491c0e58f46fd829485f3052c75381df03960a940e98cc10b050a567638f5683a705f414a83ad033653a40a5814d0456003c0a881d305a20f8c388870f253e0f741c584fd055619bc3e083ff0af60be43ff8eec852b0eb40cd814b029a08ac07c8cfd1156210c36289ae83a70eb40a581d3070a0a920e9c00f05aa055433c819b029605341158151052a13f415580530f822064b1e8a05134215ec03781d320a90e161c2821509d10f56a00933a868b0f541a24081937a4a1a018d20920aa487485c805b006202043b488671d691f2e54f8af106b22b02274c14b280613a499d47238296053400781510d5a01fc4664245a08a47a48cd91ef02b2479a079c0f304890b3e2b382ce819f11a406745738c2628421d8c3b90e45027e104809e82ab0ec40aa42618ae609823dec04313551ebe01189508b47082c2d1401f803a007a32bc2d30cad1e9e007815081e303c47a4472795ee1c9a329c38f0ca50cfe216833e8f1f1c84490466d82f22bb2080c533020116162c2866c8e830f343a04245848a25e234dc86511c1023e0b0808e8b4707fc4ce41bb83761e3c03741bb9026236c3bf869b0b4606ec02e478d892a34da3b3c3eb0606135c3044757975a09ec46d44b5828e0e0a1f5c4b504f626e2181c03704f609bc873430180ba0524180877885ef0bdc89f912b098a44ea17bcab109a63c3a0ddc27b2af206ea167c5750c8e25fa0d8c21303610a5e60c83eb052e2bf46108b25059e0c0c5f142cf859e2a2c24c82d118390a5e14b82f718390a5e1f58b251812149c1688be3052e2fc21f5c7671842003c6748c1d17e20b445f18c090a4a0fac3ab47678ece0b3460e82cb19d11d9e007822b0f1a0b543a287668f1b1d1c3b3c19517e11d5e6048c190bdf14949f343eb852e30841cf8086852f30643ab838f0e8a0b4c545893f092a2ff45288613271a1bec9f783eb0a6e278c592844d072617bc14b8bd08eaf4f9c60c430387424f9a17bc499001e2a2a0aad4eb05a601e4506411185a610b421789a10f8e044430087130c22184c30a8dc3001a2c2cb1e824905ee28742f28011003a059495f87f50ace2b3c3d887db097e055446094d5071e05fc4f98adc82ab3b8c28687c51399044621686330e92239c210842f0c4627f408894dd277e03dc42284fd0a8608dc4e689a88223108421689a10c661d24473842f05a6370c006817f148a0554b1e82cd022250c41814111885a10bc088899b0607482490e84c320a90446217830326b6099c9e8801102ca150c11b92bf097e242a04dc1112bee026c04ec09d11a5175e189830f0bad0f56a0186911e2905761ea945d02b91cde1ea945d19cd1cc637586f11292250c17b42618ac615b413083408e5b174c50b471999c205444674701808600ec86246d18c8a255a1b7c5990c8e0dba2f2c6150c22184c52385e48d9b084c4f446b5a8fa590431946abaa2a02a40a14693a40611e490546578c2a184ca7c44138e6e104c792464f80e25974247464d85a20d82312c44d19d517d60c289d68bc719dc18991bc8b7b0dd49fc45ab8f1a1ed4159459584f20d244fd842d0b56280417f8595207516ae13c834913f610b48328315140106e60f581b90a9116562ca94848b2727fc68490448ad7296c5558a972a0e1cb2003c007278623322adc22907ca2d522a8c6792a0e0172274c7110e321c84a79855089831a0c35586570e6221647f144419e7e156c786437b8a22051a19ad555233a47fc9c190b083a704d42c8858d243d07460e882a50392074c0a1418d833e03a20afcc2927a1057639e87371b7905564758a450cbe350424a8d5e8267143464981ae8143013421792bf0141031e0fa837b0aa1028606780a1085a1084a9a85650ace4d3409980c703b60a7c0aa815d02fa4a5a0aec1db038e193c0be892d1e0a4cea0aac69303b60554169818d176905569ec8a9b0f8e3c2ca798f1502b9031e05080c7014254d42b2934d019e04cc15188f319f21bf49ed8567085a10840aa815f058a272414f8bb505a6057628f8bb502ba1ef20afc6fd02260a7c28f8bb516f21f1c35d94f302bb057c13c84c113a5055647993db11ca3d444e48113053e1f843e394f31b9228e40af413382aa0a8c0994155809a1e9a099c0cf0142031c02695350ace10b421081330d76055401a86fd2a6a) (q (ReplayFast.packedGroup 6 0x21a496c8447241e112c1868d6c84971b4c1568b7f19320e8c27e84ed003233346a7824b19e60e9c0d3895f22fd13f61718d93055a14f41568b7f1b42148c64c83a309da00646cf81ad0cf20d6c90c83d9248113b627682e31b4113b66cc8d1b1932367c18f8d8c85c70b8c10642ad9b32083427e802f1a3614246d0822b006213b406d85332842364c1568cf28a1313a410644fd89da0e3c28b83b327ce346a276c4ed005e346a276c20d09d236846cc822b09da364c156940d19e50ab628d800f15de14243f182ac89db00c406d854c88db1f8ca8b42e39b3213a45bf82e30a3a11b2171cd9909d22dfc2768d1b05c6367c2748b7f09da346c27e8d988a132134a0c44fd996e0062276cd9919321d1c1da8d9f09da1bec1d586bf19e6364c7748d8c89db003c57782c90da60384b3b835f199a367c6cc85311b262bac6c644e98a6e13a2236c46d1b2513a601884dd81b6182a236c20d001e11b4225834a88db14c47c186bf001e2bbc24a8d6d190a1b443bb443b80624f42212c2d528fa5904473441985aa0f641524411884a332a1ffc03112710f76018870a87ab21f41c543b794ae2a1c2948a8c875311ec33d439f8d9e15421c2c6271d510cfe2a28f5685df0ebc9e6420d841a340400782d1170108361778d47081a083428b82370f8a00c4115819d08da1532106cd4b001e2b4411282ef1d021f7c443873d041a35246a18a450d0e184c19f88e686e3003c52240778112022c03b434f857a210c4fa434184ca01a432743078f4e1cb2117cd5315a612646a841cb806210420cac4650911032e3a3822f032900666038c170396304c0078a89060e2f8400c8c1f0d5e0a5c065839f1755006614b80191646003c18382d51d262f3c6038c170396304c9a08c0e860f00640178b228397003c00c8b23033a072c0e8853316e1072e00c8b23006208ac0e58c1f071e0d041838be086830e3c60380191646305c0078a8907522f3c35880cb052d0c1e60380191646305c018822b039617bc60f41cb833a14d40e54019980e003c544821f052e0c1c5e78c170a4e1554424878500322eaa191c35904a50c1e14b8c071756199c09e8c0f001e2a2410f81ab182e0b94293855528ee03e44258be1069e208c5df84dd062212942538c13034e1b2c28884b70a86112c24a8bfa832b0b240ca42f99b360d7460242ef97d20d746a542d797ea0d746b742c580e220ca155c57505de0a6a05ec0bd0d450a6602c87a104ad0a5614a8185243d0a560bd867f08664a2c13d842f2b1e4982148c58d2c8909e631886f30e8e003c40482d484c309ec13c8ffc8053161c01441ef824e00c40a741e98c720c1c36b858e83bf24f45bd41db8ef20c5418041d3a71a03fa0e8c0310d8d072e1dc81e6839300c446f41c78842100c4a0832883370c2481d4199801e0544196808900c22332047c08f01b6340a047c1d110761f5463a81cb03920e3c018822b038e07942a6820b033606649ef8d2519be4cfc95882d7197e500c047826104be022c47a41c79a560744418889318ea07241c78517038e34b40e993b683a307240e883b91a5907460e881db0a66340a0edcd2b0392074428b8c751a320e3c69286af276e3484343814083a334643678031045607942a6819b1a4a1dec0e841cb9a3207241c78031045631d40e58d2d0cd6076c0f2854d033634943bd89d119be19e402e8d2b0236224c3e68309267d076e0e5867918ea34640e58d2d0cd600c402e81db1349074e35881d283b707241d683610666072c6958bdf0392145c68c8c751a5a19ac1c78cdf0d62046c44c88870692061459886a283a70eb466f41d199be229c69041cb8772072663a803103d6071c0188901033a07ac28b822b284232bc6928cdf006234b435c8d2b0cf24edc44987cd267e0b5c7a841c78a6e340a0a6c0a10869052e91291750e2a415a07cd4f7017b4fec2aa40a3801e2a6a03dc00f16e100be0518171030a0d7c11583b305a200c4007815100f602f407180490e8e0b2421a8699032a4acc3f0807f083215f4466802f03ce121c3c08a0680f70ecc1688a9b153a4f0c06d82c502860a94164807a817b028c33c800f045600c41d982d106be05c405e81851ea24ce407c820b27860e043f080a101fa257c05c8b8081f30b144c740bd976e2dc437193c30a6e19e4162898f1ea1028e01883b305a2003c0a883b711be0224045816f000e19e44728a9a8063028c00781510296053407c86ad00620b4406d87e08147003c0a8814b029a03e4356803107660b44953861703a603e401883b3054a33042ba8f150456003c0a8814b0416028c15594e105a2203c05e817d076e23b494b963d17322e9c5d78b9b174613b45d240f980620b242c1820903a2160c0ce81990396074c01880bd0c964a6c1d982d1145a52c440794e1272205f494b851f070628145cc921902920c8c8c640bd80620ecc0e9814b029a08ac78282a5059202f45c88295053502f62b6826706be2cfc38883e28063074c0a6822b001e05440ef80311e0a05f405e82b7053a55f416a866d1cc207a438f85650aea17ac0ce80531e2a19ec51092970a3e021c0f78ec719a227343d488d718dd02f6115814d0296074c018817d038e082c07c83710ede257a018c0bd052200c415280db0aee05f405081a88063052c14881c903a6077c14c92ef02f6) (ReplayFast.packedGroup 6 0x15fe14f91ae8803490c85f8401085e00248304401ac2a489210dc21b080115f644f90be88fb05f44fd43d582a2011414f83d486030c0423e82d100dd11f60458089060200c40d582d302a2058427d89f112fa10bc4d088e705a219e4a478a4b102612fca8a802d2786514c08b838f0a2e15f45028f571da2017405c847c8afb283c3ab8d1d06b631ca26ec53709b90c06180808905a60544045857d085e05bc21988d32a2a00b408b865711ce19e44098031006e06ac003877d006e076c25f80b908fa0c74768430180620b4c0a8811105a215fc044808b05d224e428b83b927362634106886f017212fc18043bf877e08622bfc04500620b4c0a880c5065a0b4404484331cb215f446687c713420a8c32b81f503a2145c31d88e5131915de6af8d41092a2b6a239cd15159a12546964355881a11ca13cc61904f20d541ae8cba8abf348456184951a1915663a287768aa304ac33c454d9bb200fc18b86230206467c6ea4535a87609cc3cc855f10a1141e1e185aa82bf00c40af44118062153219cd06b0212245a0acc15923590c266028bf5092a2a02148cb771719095e59d8c1a8433178c09fc30f062e00da083c0ab054903ee2c88290817b10ac29480b98cfe2eb41ec80b9017a03ec7e9877f004e19cc5e482a31726090c3c992bb054e061483580590432095a07dc559107d02f61858308817319fc5d682a3122e0a7405e81850efe41ac7e98411107d029e05380b8817b0d2401380bc8173061405c80bc814f060c3268339059a15e43b2810711b618c431785b1124a0db42ea82c510022764053850701f5041e0c280bd0b7e02e46f18434817b0b441a487650a2e1c9414b82d106c20c84333805d027a04fc184814906661dfc05e83170a5102f60c2906b06921d9428b82a31792245c1218e170f26041c95d8e29156e02f40478b1486130c2402e4529916619da07dc00f02a214a49fc80fb054a23bc00a853c8a530db42838a510a7214f4477846e81f724540ec853c804f03ec013852884e71b5c17a405fa5864b2a013cbc904e609c4124818511e202e48378c7b20e2109c26a906720da16a402f80270ffe12fc6ef903d0aa241a2013c27104e641bc21390670b520fa4838862f0c6213d425f84bb1bbe40f427790690c72176c23c80268a5303ec124853481f709cc13882490a5215dc3e88271049215fc0c280b90ffe03ea2bfc62f0c621f441388249030a02e427a80fb884e03ec26b9013201a2e2423c8ddf201d03ee83a90851712377c07d4529849214a22bbc1851266389a2a8c6390c7909be137902a8a6b1d9c21989e68a5300dc26b87672c9e10cc82a4395817e10d208fc38f072a508408f4523877603a433b451b8cce0832175c54305d5035e829904701ae3fd2288cf4f22890bae11b902482430484175450f8cf21bc43d5450988c6083227ec04f03dd031e3178631018d0f7e007841885570aac6df82fa85fb0ccc1ef83e105f913b606d80a0888f27cc3ef888712891106007948c87b7012c0f743c9a43a415428a920886a3051c68f426184c235a2089c11315390d0e10183e286770e8420943359fe2403c297901684f333241a88d12846b1f2c13c8234861b417c8bc83c9247d0be601f8e20821b04349df42f58b1a2792165c441006d02fe16580be85af003c57242cb8c5e217a13cc4e3092a0be211ac2d71a15035e06b902c831710b482340f1835238ec21d40dd9dee40e2041c29f2059005600a8083076a003c06e4083802a020c1da85970aca175407885b1046a0afc40082a306c2097c0be800f0fc210cc02892db10aa1902078c2bf002a020c1da83610676245438b8014810700541da85d50ce60a9c00a80f1053a0a8c19a82bf059616c440080150baa0ed407185bf010624543408427091e2b94483818b157d020e13c856701063c5471d80e327e60d0c9b79684810703c400a85970afe16c4367803701060bd4135830d17260a7415f844703b60cf448a831d243e42e48d39219036a0f6a223c083002a0a7418682a701e20cd62cb833485eb0054151808304be005413c801d05ea076c15380f10b2e0a7419a408381e217542b38015076a09e42cb80e300e251f49e0801d088e0beca4781db0e420b54041861c888f00749b78e2a861b0a8c00a40f1802a0ed42ea800f05aa03c4089c42729e103c600785d5144501b624c8bde802b0054078806c802b159c13c96490b62200437e80e31c5a044c17d801d002a51f466282cd05960a942338ae1091e2a72089c2790ace38b424988fb059a0b2ca4792b329e22a72078c18306ea17fc15b82a505960b342d888010dfa038c0788123002a3d442338e45153903c62a781430dfa03c470a8e9080db159c13c86fd0aca51f400d801d05360bec152806d124a03c400786ec80db124c2b3827928fa159400d829b054a5924036811301bb175416a406d8b62038c1648a0b28fa4f044c3801d00da0f7c64d4015802a008c00e947d198a0b2c06e82a484f3159c1d7830d0dfa09e414f800f075e1b0437e830d253e2e1c4a982d51d2e0ebc360838701b2103c2f3430d8d820ebc37c42e382ee048a156c7650419092e9b98250835b367c27682e31b4206b433c82c9055a2dfc64c83a309da08cc00c835b09fa13bc0078aef04960d7c8f9829d0546487c8d390b90b1a02442ee85f9041a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e563d38e82889f1e9c22742e18f4e0b82356c7a70d591e460078962812b003c04a47818f4e33aa006c00f00191dfe0078dc28efb003c55d44e3801e138a3bdc00f15cd1de60078bba8ee3003c54e4769801e2eda3a6c7a712a91a2e007868a8697003c1a5472d801e2dd2391c00f15b91c863d388be8e3f003c4a344f9801e13e238bc7a711491c2e3d3897e8e0b003c48146e58f4e1b92381c7a71211169600785a48e03003c4984327801e0c9a1f2c00f07c91bfe007870489631e9c25841a58f4e06920fdc00f03f5155e3d385568df7003cad346f3801e556a376c00f2bd915063d385408dab003c7c543318f4e0cc2196c7a7065903fe00780fe8da3003c46246cb801e2a7a363c00f152d1b160078aaa8d87003c54c46b9801e2a82337c00f154900b63d3802c8cbb003c5414659801e29ca328c00f14f9193e0078a768c97003c52b4649801e29ea31ec00f157118760078ab48c33003c53c43298f4e0ca230bc00f14b117fe0078a8e8bfb003c54845f9801e29fa2f7c00f160917ae0078af48bd3003c57c45e7801e2b022f1c00f15d1172e0078ac88b77003c56a45ad801e2a9a2d5c00f150d16a60078a8c8b3b003c52f4597801e29aa2cac00f15ad16460078ac68ac3003c565454d801e299a284c00f160d13ee0078acc89e3003c56d44ed801e2a8a250c00f150911260078b00880f003c56243b1aa72051a1acc19b04fa016a1abcbf716322ffc7b98bd6862b09f490e42fb8cc209ba17cc31d24010bd653a820c802b02fc00a426fac7a02fcb27826f20a90b4e8a09013227e18fc84d42c380861b54268821a83bb1944613419b83360b0c82b81dd208a02fc83293c502fa19da0eec19b03ba16541619057062a563a161c42d0337016c0cd82c3053e04847fb42c3a0c6415c02d87fd2042066c14f82c31fed066e02d902f0336415c02190630c5a249a0cdd063205e016c31685dd05a627ec0be819b05f219da169c05b293e108482c41e187ce508cb3841218076161c2df842f03c20a2431f862d13f658dc16990590b4213c482d82f50bba40bc15b957d06c6066c12387930f2e1e543dd93010ea617ec2e586cf02424194224865f0a12417a090c42f0b3228cca9e903b024241720cdc42f05f641940be8a33033619da17dc42f063a0c2c33b84fd20750bd631f82890b7e58dc16990590b420fa4316803b0b0e3c5c6ea886910d6214c3a986350b96196c1e5906485a701c425082a70ac240ba0f0c587085e418c13e870283bb02fc83241d7817e26820a8c2d302a229420e9d21f0616470a04ed36f0ede4d6a031c09d017e018a04ec063054623fa031c7a300c6074c3a2938d05a6239c1518ba1053e59240bd816f030a13ec799821880c7074c276806308ce239c151829f05a225a40bd816f0852061427d830300de1532031c1d30e8a4e34166806305a6556cafb8f1b0139074e3a2938d059a13b436789a10f8e10d477a925d05460a7c168824127de378c0be92b50afe25bc3238053003a0bec1b181d30c4658543de8135206241c4926840683a749743119087065658dc2ee88ad1df21ef417a41cd86ae0d6414b4079861226c427189bf16e9018e27681cd03ae1d1416980790602018c46e80e3059a074c46c40798e8a13b40e681dd03ae0b4c07182d1059a0ec40f086e900f225e42bfc9a104a1078627681e101c62302276c91f054613b22bec3af0d822882276c0bf141111f65d0830911c60a5c09e8bcb006e502c6be44478e7a111c4f987df110e53dc6698aaf092a331a23cc46b116211d220cc65f0d0e094a200d4e10cf24f3414d42f5862e0bd21bad0532aaa18b4297904720a2412c231954c86d3051c29e902485ab003ca6742c387ee02bc15284a108690ae609e820c835f0ae4147897480b706bc0bd805a835f016c0d7818523dd06be02d842f244a175caaa405ba4860da402d9637080210542c6805b2c6e418401a82430f264b641618019080245ec91a8e17092e55cc2bf405b86d216341619061006a0b5400c8375053e46bc2ee82430f264b5496c805b2666125c0d74375801242fa16ac3690586418401a800f13f611f433b8375217e042423c923d05aa46bc44e841885ab003c15b82d505fa2d1c43688a088f3163497282a50ee20adc3cd82d5048e0bf45a3437588fa27ec1b4858d20c200d414f91af06ea091c3c992d525b211e40d7c00f2ae648d427681ae86eb19dc5a3831d06660dd49228f332b7d11e620a9235111211e415380712459105623280a086d316348309225111e58543f487f30fda58dc96a874f0f3a4c043c8857d235e17746d4805b082a125c1b44415a44a58dc4fd8597245a10542ce847d168e16441998e31248a0074aeb4597ac6e27ec9b5859680b7016c2d685bb245915f691290610b1a223c2be87f28587418431192430b1a0b0c912888f0fe61fb49809309235e15f614f857c8587490c2c687c720c200d416185a9059a490c311800f053e42fc0848a37246a197443695f1196648f451085fc8b530b0c921862320c200d48d785dd1c42272c2cbc47d168d0b0e921906105a20b0c85f829f235e177431189cb13f63704b1b42c3a48616343119061006a02bc08482a5146e48d432e83790b2e47bc2d4963706660b0c32045a9815e10022cbc0af0b2a10022c8d3c50ced163e1068e3308dd) (q (ReplayFast.packedGroup 6 0x9e013802d81aa1754309801f07a5009e01480a903520354068802d084e3c2c0138427277e02fc2ea85d305a2184c05e853908ae03f418340bd841623cc11b80bd29d2083c74e830c817b082c705879909622f0a013c0d5084e3c2c01480a90352060c05f80d105a200b4309801f054601443ca80bd0dca08344d9823701de009c8c640bd8baa0b4429c845701790356068802901520b440168613003e239c4d087c7059a10d477a886102e20d2406a82a300a2036441983ad01ee0ba206ac02901520b3477a83490c26007c43088e701a20b4401680d51bd207ac06c40d5805202a41668ef5069210d40b881830c26007c43089a10f8e239c06882d1005a0a7c06c885701aa53cc0cb883303ce03de241824b1dc5036617589b281a300a405482d1005a184c00f80f711ce26843e382cd086a3bd4430818302e2042c08680db01b20a7c22780d10416120c1c5846b04960fc2068c6130c6625cc068410d86921f1c30988e7283e11d40d593c31c6a145c2ef8679014e204c396811f17b23a8433b849113b5042e1518ee1283e11bc241883281ef10742ea8613003e0f4c07b85750baa0b4430980fd8f3218c416c40f78baa0c1c2138624817b0c1c1b082f10f31005e1b0829d002e14ea014c4330c26022c01484290f2900a6309802908521222014c4291342022c07b8023015206142bd8117059a1f1c30988e705a200b401486790b3500a60c28301277e082c04584770c4600a4709810d071a54f473b83bb03b61f3c037852312263b12014c185097e56fc014803706060cbc0dd8296805300fc05e832f005248148fe8b8922dd02f605e8767028900a6197802902160c741f540f78046045c16689a10c26239c04580a905a200b4a409523133606141808a4f0f5e03a425f83bb0a46016c29488e5005102a621780a881df2b642068d5d0cbe357a054c613005a14041688415084210b49df94f111ce1f1c1058845069202a440083410666266c70982a507e61b8428b8463131a071440d84c3100902a6309801f005a140420a8421277e4a4407b820b085a239c31180a901de100c20284630896139c51a40efa10e1f0c175858d03562934032829d065502a60168421277e21141a4842d01ee080c105861311ce007c280841505a20a5c054891d17b226cc5268e9b071e1c94332835300422f52054c42d0842184c01693bf0422082c4d088e70a02007c2018405089e118c226844b038e139c0a38a1f140a0202023c62321063884819402d805a1b8c3a487450c2600c402380ef0b5e184c00f86e30e8a03bc24e80a90e9200b402380310e1e08dc39480fd041e200c0f7838881fb42f4090805a81df02a437187450e9200b402380310e1e1c44309801f0ae6100c0928129024e19e4077838903be10bc07480fd03360974162805b024209f450290c084bb19e430992f1032a04cc0388423028e094412e40a98dc61d143a4802d008e00c43878613003e02a42b981250252049ca0f867907120fc407486e7028e05f43668d1e81531b8c3a28749005a011c0188613093a02a42d7ce190b5d1276018854281531b8c3a28749005a00c423b80a907ea188c85e9223247e00f44cb817b1d3d02a60188236808f00c4025804f283e08dc2a1867910de0fd4920402d8c26007c0be8047053a1b8c3a487450e1e184c00f802d01ee1274309801f0dc61c3c3a28749053a00b407b80a90b0500b601888cb005a0494ad74047808e013c0d482cd10c11b8e30988a50c650b162ea83070c4a1134211846e82cf145c2ea85d30692018c3a281510eee11bc355862f12f601441d780a703ee0434371407f8a2e175431786310ba60d241668ee1054611bc35586e3058a507c03f8573021a11341d6864d05e2059c0fb46e38b7e1c840074479817e060c45282d1085a109c2ea85d3030a11e4258836d0dc615d42288727053e11ba371c5d50e060d8223cc62f0c6223fc168834912f61f9c3b2846b0dc6051c7708479021a113416c830688f316fc23c800f801e1a041b647e791fe14f40f1c2cd01b60a943f381e2915711bc3558998914b05ec216817d114306a42d8803126de376a38ed5db0efa1c74513489f9a5a36ec5018dac913b1d14a3f86b48baf175c18b831323d9175e89485d7006d226615f8672911f08942cb4889860a43ea41ed2a11cad1e9e41e8c9e80f31e9c6ff400f801e01e223ec00f08f9111e007844687ab003c1ea4577801e15da239c00f08e5157e007855e90fb003c57d4291801e0a4243bc00f1dd90c2600783088227003c08942ab8f4e0aaa436c7a718c104363d3810c846b003c11a4867801e288a432c00f1cdd08be007822e876f003c1db4425801e1092167c7a7059d1d663d38758838f1e9c0e346258f4e18922adc00f0ab5217e00794f88ad7003c2b54133801e04ca346c00f0d19215e3d38e5890ab003c4e741c98f4e0722428c7a713e1213e00789b09087003c4da48338f4e23320efc7a703bd0fc63d383f082ff003c0bf4811801e22d2401c7a710f90ba63d382e882031e9c0804061801e018237bc7a70ded005e3d380168ff3003c5c747f5801e2e823f0c00f14e11f560078b368fa3003c5bc4665801e19923e5c00f157d02b63d380ac8cdb1e9c33647c1801e3b7a3d1c00f1cc91a3e007868e8f43003c4c4479b801e390a3ccc7a71c8d) (ReplayFast.packedGroup 6 0x464435949f054e1d4c8fa85cd00e245a2041c2a706c619b201ec42f000900e618e8036800b00e414e8004807300e47fa82a3000900e6829858d205a00e4827803b007a00dc0da867500ca33c43169055017e414201ec03d208e10b401d803d208e414c81685dd20a218b404b8dd50b9e21a4338963d25aa0a9c1ee807127664134824836307da16846e7863505be3c5481c40058122415401e904720a6020c8258039209e066c1468037000a0f748264091a0a6020c8258039209e066c048828d006d024601e90470072020c0489053017e41442c0904b209e066c36d829f205a0d9406e88ac812311c4a1881b88107066c01c904f007a411c8298083006e013c04884651fea02ac82885810c5a22bc439879d013a4154440892b207102768298039209e18b4457809d10e502ae01e818a813b1e7405a40918072413c01e904720a6066c36d811128621bf408f40838072413c01e904720a6066c36d808320a202fc82a86fd063602442328c868123066c82a831b20a600e437e904f026e07ac45e4083833600e482781b7007a411c82986db0c5a020c2328ff5115e21cc3ce89de810704442a480491ac500e601e904720a6020ca9f80bf1fea41442c0862d012200dc01c809d033606cc032860f205a412c05585ed08c6117c2a48b9f0cf102769cd80828123020c048939b0335024601e90470106166402784092096110c81c953f1fea414c182852e810700f48238083012200f4823804f013a02ee0f780e2813b3fd401d803d208e024482990550b1214bc123837520961e5c2319301022208342fd865f1ac102460488ff5006e415401e904720a621e4297904b08c60b6c82684cf0419024601e9047010711a4050403da0a60fdc0418091007a413c11482c309a2092c2544083807a413c02182a303361b6c04e821b010502760c7804b007a413c1fb84c5209a0a540948215029d00f60c7858b07ee0f9c04e904d007a02ec82585db01ae0ab482a83f90c6e1fa43f692d510a64c0414f902d1b524e9c2548e790c460d8c07185c31e2a1ffc82840d7807a0fdc14040bb807a063c1fb8327050100f604e83f71d660ab401e409d87ee02ec06b90551fea0274712858f0fde40e443a81e9056a066a05dce41031d02760c78e41031e162c1fb8ff50176412c2ed82a92092109c9e790510c6a18b40f0809d1c05035e1fb8655055a08a4161403d8176412c2ed8ff5007a0fdc06b8eb281770fdc0c782290586195475981dd01750b0e1379614856b0fdc14e8090831f0fdc01b9047056a063c1148e79278a09ba15ad047006e0b0c82784d309520c5c15a42c3a08e0ab49e29054855b411c1569047064e00dc151819b062e5552156c0bf20a20a7c8cf8ec8852b0a5405f9055208e0ab4161904f058a390475942c38586020a162c4a906320ad6151819a855b0a5405f9055208e4f1401b4295a03e41443fe90468503024482382291cf212a4137824b86320a740cd418f9fea411c01e858b09ae13342699055209a413c32283fd0fd24b6425d8ddf09de3c2482540919fea411c01e902d0bba024482a80d7817e16148284091a08e19540488eb3097e02ee07195548123092c81690471fea13cc04885dd007a162c7128e0f274a035c4c187e90fda087c0c792d5260202ec0df881d1c021e0c07086050e664cc43d88a130c72216c2d381e084974f1482342298492411c2c58ff5013a08a42df80bf20aa092c816961505021e943d8825d0c0a22545b7425d903a4e0c3d692d50fe221a41fc866b165d092e14e8b41033508a63169050813b3fd4823809d205a0a740cd82290bf64c1c367867920a908a64f59046813b00f42c58091261201947068e2110d206ac09e92d5006e207413b936f054e0d8c04e8264842309f48c14203822206a20f3c95b03ce340a100c0a511b1079e49780170f81078e63a86c3092a1264638801718ed072e2ce8b55092a12645a8801716ad05ce30082b4824719e43a281e302e6072c09186570ff6239a0f1c6790e8a078c0d487ab2862101430a861302ee1e420f1d36f06ee376a0efcc9718b632940158ca083931f2c345840d0726042a07cc73b01f106660458198824b17d4b1b4077824a01da0e3c0310d7907161dc81c8813f080404f41bb806224020cbc295211505e61f88542800f00c4003414590fe4a5a073c39b01cd04960bc8620823f12bc27840e39b8a1742002c4c70009029e01882e8804b10cc012407f859a0182012c031004a18c43178017085a0d840b080bf04560b3408f80a706e2036c00b8371045600c43178631059a047c0718427085a03d403f8474823f246c42f896681eb08ac01881e31e050096213867329e20d840b0802501b6154a012c031085a1a643398427045600942f083811012253a012c4270ce653c43ff880f085a02fc1158031004a19040ec891911560ab2012c0f5004a154a08bc7d1002e13e2086c2cd01fd03f61f280fc821722e431e40fd8452223c2ad40f78bce126468c40ef996a260459e8d5918d10366b2185aa81ab10a4a7840d18c862fba05ec0bf002e229447287f4815310cc40c402d813a0d12014d4f10b49009e5cd8ba9175e2e8c3fb8b9c802f02a40148017005a06a41a48026802f03542ea85d301a200a405482d10c26007c3a28331059a038c1b686b5017e4fcc24980170351))) (q (ReplayFast.packedGroup 6 0xe7413a857c814b027c16886550a9203f40f3834900c24e6c067820b01ae0ebca3380c70ec2029206bc09f2736060c0c282d103ce02f41a4806107761d14375944f01e61dd4206902517d9033e04f939b071e0b440b881830a9203f40308641031206fc06383bb0dd61dd4286843d2ab9031e1d794670f1102f62168061003a027c2df8349002e1dfc006837105a20094391807d14ea16ec4e18d50816335742dd80211aa102966af833b1aa9027e16880a5013e0c0407e801d00c2044403e81e7002e05fc0068e810fc6213403a803b02f600dc1b8856909ae16ecaf98d50814b10cc04fc01702fe080c088801700c250741b884350baa174c71d80bf114a10ec5d689110c6218bc0f984f513160a744bb4061802e0182031c01d0c4642cc28a90b680c30184031809f00c2018c06382cd0efe01d401d8043014a188c2ec856d040a520434d40a588ba3cf405288d280c310cc058806325ba031c00e842d0a9206a42ea85d3107216fc15282cd05a202fc1b6838f00c2079c1108681067a22940ed86d88163018c05e80b0818f0b440bf40bd860210b407840b180c60c0404fc2cd02223bd2031c2cd05a20074326816100c600949b28031045607940a180a510ca1bec22e81990aca102421a406380c6116c50d80a50c81018e168801d25ba0a940318349013e0ebc07e800d0e461dfc74087df110e02c405ac6bf264a3bbc0eb825081631cf428b83710f52354434386a10cce320204fc2d10c9a007496e82a500c60eec659837905da0cdc063877f05d6080403c409b9e5e066a031d2dd003a0a9416882cd08b215e404f8061066625ac031856d048220041dd81d90821018e166845925ba0184199896b05a2007415285e508ba004c00d80a528fa214447383ba80c3099c3eb8264803b007421982a3003a026c1808017008a018c04482d1085e05ec0c0816f0f8e153c03c82cd00c21bfc4b9812d087a063410c817906a1026e0c2801d85a2026c00b801d017e16fc1a48063015e02d405880bd114a11e4213838f018a038c06b851708ce033c44f834901c603f408181cb0106343caf186870cbe28ac924805d111613343c3882f29c613aa081c3490832224414887e30f0e070c09e808681af0d242df80c501ae038e07e80dd045a149497c808281bb11ccac387e081af0d242df80c5019e227c07e80bf2b660d2420c82911952021a067c55f019e17ac6d588a91b59033e97c852510f9031642783091086138c38089bf0d0e363c7c28d8a817b036c058c01d0546026c05a801700c6009405886f30a861dfc1fa82cd10c2317205ac42d013502c628b82370f8a06740e8409b85460074058801705a20d8419087c702fa026c0318623126a02f433b819b00b60d642c3879f052e1fd46fc80b4817b036c3ad40b1803a0b441b087c700c60a8c05881d501d20a7c1c3953906660da2058c063003a0b44151836106421f1c0be809b0c4619dc0cd805b0b0e1e7c1ac8297016202d68bf8325078902c614b82a302fa0a7c6e083871ea2009a04dc0630cf1025e21092b3035101a604b87f4803b026c05080db00d2033c00e82d1053e0a8c0318017084208d40588679015502c64fd89cd07621c72055c2970462020432f82570b51026e76a8069803a0b4415180bf114a3adc04b80bc803b00742168069003a0014168829f0546018c057809b0f8e053406d846908ca3c2c0588245144e54e4055869306ad02c60a6846901b61f1c3ae80ab80c6051c1ee8132813b188c4b681028137108400e4069803a108400e842d000a0b4414f82a300c6033c05087c701b6119412293df0716144c51381470eb9007616682a3035201a476a862f0c6202fca3e809b003a259c5d6406980c6228433c804b0352378c16882cd053e0a8c034935b1e0a4da2034cd950352001403186230ada16d42dc80b100360074034821501d23534a9c848f08c202d4265809d015502d6031853c8163012c13289f7018a12e2055c0050c4647fc9038b410a2a487c05f921a813b467c4f692011c3600d4139409b8f7a239404d86230952480429a91e4813712a48ff4097941e078a048c08f16a9020e6958b090ac101c67f88289202d0196032842f00ca16640278031017e05dc0be8877290a11141bb81ed0d49019605f817d02f610d4a0e8876807f0294432403b800a00f441591fd007e47fc316807112d2027404d90b10076019404180170c66003439787490156378c2e281e701fa0a748fa8e81233a0fa43ef8e210b66221c341865b0d41020e01f8071013620ac8ff91fd0c5a42c401d80650a92165405880ab053a467404b85dd012221a48fd92d5036a0a2c13b8083006d02ae01f809b105647fc8fe862d216200ec032854923ca06cc0bd803680cb42c40d5860f00ca47dc8ce829d1eb206740dd409b81360c042a9802f01aa19ca04ed1fd23fe18b401f8289003242c4180809a80e347f48ff862d105645a430485cd0512218c8589301053e36a48ce403f905647fc0388609007e42c423a846f0122467414e82b723ca55f4a40817b06c6158c2b7803703660e9436786d70cfa4802048c03b23fa18b44158da900ca388443492d51d7a20741b18397054e4794336803727360be201fd1fd0c5a0a7c8ce817b006e00fc710831705464792038d1fd23fe20ac14490b10c5a0a7c8ce8da90bba) (q (ReplayFast.packedGroup 6 0x239c03180430c2251fc01288c101c6254c02e829d00d20184400898703fe1902034c01706121fd4333829680c705f4013c043001e003401e82d10e8a239c308947f1342090477a840508060ca4031806f004e0b3c33f82d1002e01a4031c00d001e00f4473861113420904021874528fe3bd42018329004a005c031836f0c8a048c0b288f92c7a1fd414b93df027e0bbc736847c80c7003c01e82d10e8a010ca3f8ef507ee00ec47380250c46271c28b806b084a09a49b78063079200dc084831d0ff101ae007800d007a1d14460829d008651fc77a89c708c60fdc01d8403080a2684120801d2c7a02b404b809c8087003c0358185007a01d401d8d1711ce26dc367862300860ff43f987ed0f3a4c0462985fb0d3501ae007803d11ce06144db82d1129500f6168803c80c7003c0314051803a188c19a80470212128c40688170f761dcc173954321fd011e007801d1186427424f9096807b0094006801d007a11d4237853d0a0a114c00b8051008e01fc4694051804a003400e803d08ea003c237853d0a0a114c00b81850c8210d4035810c808f003c76a403d8cf2011c0288025001a00f429e84630b3d0146023800f00ee016c090807300ee007402390c1007a145c0078025002e0c2414b88d100a2270203bc03d0a2e009400b871d2bb61df42068cd880e710bc1ac4047804a00f40238cb880a3197c06e4047804a003401e853d08c60eec25f84b6807b19e4166803d02ee003401e8405004a005c3c8403d885e00f400b8421046a003c01280ab007a0d240078025139a24341ae835b03c500f601e800d001e0074217842100a201cc03b8025008e194c1ac829d1cd1011e028800d003a11c40078025002e051cae880811e32011c08487010ff21bb404f4077801e1f1c01284bf06664f7c1bd89cc80e7058400789a1004a0d1c1b480c7097e542a01ec3f7001e00f403a864d007500f60078025003a193401e80370842014413089cd062a042448684d50e090146012800f002e02ac184400f886610b40074047803a4a448429013063a011a007c8a500ee01cc183800d004a0074237847508aa14f4028832d001e02fc47f800d003a11d416884270306059a03bc073060e003400e845111ad01ce2ba800f0ba6175403984b10c6218bc3a6864c80e715d400782d10baa005c039846100360b34a3e86310c5e0b643cc4073801e0034012801d08e214f40a8864d0d220db2007c42d001d009e0f78eda801f16fc012800d002e0074237847505a210cc05488a5017e4f7c013800f0a6213fc039400f85a210cc054800d114a02fc9ef80270c5e18c400e84750a2e16fc01280170a7a25ec0a88bad001d009e3178631001a007423a846f0ba617540128017046a009c03b853d2ba2054447f836d0e9a0e3c19e86c9012a25ec19c4095802e08d40128811011e025404194170bdd025600b835d0abe164430e9341080d023e14b879b0cb901de25884510e9901ce5d680c4804f005c4d18095092a09e2012c00d004a0c0403b8405003a071c21d815f08c60a742ab402585a2007400b8025004e4e6c4b294e10149009e0128031001a007408a8678804b08ac018800d004a01dc202801d011e0dac46083ff070250840f58185084201cc28b864d06663d44043802703c61ea46688358811f0ee405387352bc656dc04740a7859a19340b083b9071e0d2400b80f1022e138c42783d10fbe1f6c3ee88870f6221ec0538517081a543c6ce40a7801a0074369801709c600c403b8405014e1b840c2842100e60924a2280cf1ae20c7c6b340f1801a00943268161077200c403b8403080a007400b80f308e2029c3708965030a1084029807302620ccc13186bb099203ec08480f12c8e04e4aef40f3801a0eb41dc838f0692145c29980f507a2103407987e32a0e1f646d98cfb114e36b207ac017011e11cc041855f0e0e274408d86870282101a079c00d0a66145c1a4840d06aa32c42848dbb004236b2078c5170d1e0674436407780ee03c4012c2d1004901de00680f1003a11bc00b84750a6638dc03b8435045605c43558e670002073c07a4077801a0074078846f002e08ac044807702da1aac08640f1802e0c040d48607060203c2071c5590019035e00e82cd17060a92067c6d3288a35aa063c3bb0a15030e29e84b4817b2cc471340a584160824006801d033a0764464409f8bd2158422484a70d19018600e86230f86421c195858d069a0fba006c09f05a2079c1a4801d001a16ec063809f05a2079c1a4800d014a16ea006c01700c20032052c2f50a91018600b80610f1a3542030c09f05a2079c11283491d02005c05295f30caa030c2bb80610a9202f415c8c8080c3029404f82d103ce0d24030801d28f2055406387db0f9a355467295111901030e04f82d103ce0d24af9865f0419029616881e7014a1d0c39e8d5c814b0b3404f82d103ce0ef41a4801d0c4602941158031002e3a6c06385bb17da27e46ae8c3f1a76339411282af0c1a1f6c3d880c3288a093c64083910cee0ee42bb86610dbe130455b85810b65031e018840d0a2e104430587b8814b02942a480bd1aba3204063851b00b9031e0be809e817b027c16881e7017a0d2420694ad0a2e005c4e38576814b027c16881e7069203f41eb87e30f0e05f406380a50ced031e2a4809f05a2079c1a4820f07ea) (ReplayFast.packedGroup 6 0x4ac019819b06b200d44f789a682570e4c08593df2a0903ae201810f053e119423480eb018a038c0668103074248cc915819b02b2016a075c403021e032414f846508d201340ca861b0aba1c643c08cd50e36051c17980eb04d603a60748e98824b0284201810f05461084216842f08ca11a4b3b8125032a122c3898342824b02ac4e680cd819a02b2083c9cd01550336062852b01c5023e00c8b210932192a006c297003202fc32a8679273604ac1dc9403019a19a41da808f01ba003424c852715c61672066c3b500dd029e1da8678811f2f7c60695f30b5501e632383612a5a1f24aeb8b6b025e0f841bf84b310be121c2db405f8bb63ac402f8dd680db53c40124021817e002e00585370a621ba437786f50caa041c03c84670a2e0a9440482c905760a3c010826f2c6e421c1a4817d03ee029c315862d081a2d1c0f1402181ba0a5c0068019067e023c010806c80f3002c03c84670dd21bbc37a80cd08f616dc152957d06220092083c42900f3007c00584670a621bd415295d129e201960c081852796009200fc00b08c610d2005c6ef0dea01949a980bf003e54fc00584350dde1bd4032801f29c24d64193850509064d4c36a8641014610fc1df401f80ca141437a8125279a191c37786e9017e041c15294e108ba007c03c806506ee141434a88d3090a201a03cc2ed00f1007e323867b0b3212041e5801f0b6e120c51e8546824b1bd4377806526a602fc08382a529c20a6c15b82c9041e049403d4065a9c21bd4255934d037614ea000c00100c903be00080ee82170004085413380022262098c001039100a600080288227000408941298002219a091c001045d048600081ac823f00041ef40198002006208dc0010e6d0466000815c822f000408f411580022152088c00105c9043600095b8820700043e540f580021f02079c0010f45033600080cc8147000405140f180021d02071c0010ef50376000877881af00042a940cf80021dc2063c00112e10316000868a816b00043ff40ad80020d2a03dc00100f502ae00085a48153000440740a780022d22052c0012ba9027e00082d4813b000416b409780024fe204ac0010e9502360008b3c810700046344081800230b203fc0010b9501de00085ac80e700045ab40718002328a035c0011a5d01a60008cac80c700046944061800230ca029c001196901460008b2c808f000469140438002310201ec0011a61009e0008ca6804b0004339401d800216f200dc0010ed1005e0008c690d8e1264633400f860a0522006c0010032197424c8c0c8003009c1a48043007a003c168874511ce009407e87c7002e0004028800d113a25bc2bf836f138e230407189530a2e0e3c1e787e300a61f6420680611942319c4538ca4801b0004028803d05a2009c007800d0e8a239c1a486110c02009407e947f003a005c00d80470806018c23886f7049a15f44ee8655071e02d41e782490fb61ec4035884f0da6045c03480ce80d7018c01e800f001a0b443a288e70afa009c00d801d08e2277405a8249049a0e3c02384030c221bdc32a800100a20d24300947f004a005c035813d00c20a445718b29130a1532035c025007a0b4400680fd001e000402880270692239c031824d071e0f3c3ef88870e8a006c02384030c221bdc32a80170faa021c53a873d29ee3282031c00100a200f4007800d05a2239c01383490c02145c298840d00a601843fc80871942329439e95f3042e19544a98c6680c300040288025002e04f4148859700422e12029c00100a2009c1a48517081a0b4400b884f0fa21cb46c5831d2be501461688025002e072c271813d03c5011e01e8745001e003400e84750a6231f2000c061007a0b44013800f0e8a239c021861128fe26841208017003a011c2bf836f025610d4ac882a50306006c5148000808f018432a803d05a2009c00788e700c60d24012801704d201441848297008e072c5ef86490a4e1caa023c0270692010c168802501fa00747bb888d0d0e01c432e8109008d014601e82d1001e018c00e87c7004a005c0298a21054a19dc28b828300a201ac271839d108501ae021800f007a239c134843507ee0b443a2947f0492018432a802706921804012801709c2207c41388230f621f9442582b100d60a440418a75011901ae0138349004a00f416880fd001e1d14a3f8e810aaa30e2028c03d05a2003c3a2947f084a006c4d08241003a014c152829b06c61f1c5108517004e278400b80d70086239c0308269079618d4031864d0642078c04387a900a1014e007803d05a2188c367802700c6010c28885fb10e2210440a88690e9e018432a8349004a03f400e8017071e4e6c16980530fa2078c3ea808704a629d43438ca080a7009c01e82d1001e1d14473947f0306184401283af130e13bc1c7824900c219541a486010d9e005c02984e3109e1b4c2968069930a2b8c2f14053801a007401e8061004e4e6c2388437071e0b44007874511ce51fc2128611100219040c4826900a6092432a806306921804012801700d20a440418a750bde261462840698086003c21a83f7004e0d2401282d101fa01a4129888d0d0e1a1420b827d201901a6007803d11ce180401282d101fa1d14a3f80170c46072c2af93c70946126c61c88950f661edc411880b1d5e137c272847e80c300f4013800f0e8a)))) (q (q (ReplayFast.packedGroup 6 0x5e03b806b0006018c07a812100fe089c274803d29a6212c443807506b6005c023407780ea020424c80f50ac2172403b80030bce2854333859d0d46036c442887b09d213ec116821d00623a6c30e86b10732047203bc0810932158403b8074810301d46958077012234ac05280750b9200946908a2b0206079c69094691a4a187c44180f7094e20a441896111d46102c21b848880ef0d6c001407597be1924038c499003101a694b800280cb084c0e94053862619da024c67f0072487a022c219000501060ed8002807f1c2c135403b890600fa015c42b0a51009e4728002802f1a1c35340038006005a00dc84b105a5244205848b0912037c38d815a802f048404380a3002e006c046802f006208ac06d81e309ba3a6c02987f70105006e0d580170056033c05180710076009c225859f01de006c2988c848077021c3438121002e15a442388310f62212c416852700ee12540678367114e3a8c2538709086e225c275848d03f20acc040402b810e005c02081e30e860e3c03b846d00760ee4046802b002d00ee020838f002e01dc1138053008a1f8c426803a808b04640f14041802e0e9c1da83b301dd00ae426802a8077534c090402b8ad2048200dc44b185e1ddc2988f830342557200bc0690007021c00b866f0d96006c276851900060fdc01586c50d5e541c35c8687094e050426c86dd104a18b444588fc80570fdc365866f0a32033c02480f30ad2212c4238823106200ac21b803b095a0e3c28086b92c92129c32a84d8807715a442588230a32024c01d81b309b6129c35c403b8ad221243c288471062088c0c8851908ee06fc09d80b70d721dac25392d917f1000e05180170076000c36280db1c6d000e001803b002e1b2c018839e8007011421b803b0356005c00d84ed0cde1b2c05186d10e72019471b86790d8a1abca8380750c5a189c2f985f100823e248638a192946000a020c137008208fa03ac6af0a32498436e84cd11361f6427b40658076036c051404580762174051403b802e1b2c337801b09da146406780f30ad2088c4258847105a1ec4418802b086e12342ff86050d721a1c25388c709d6102c0fc848902e60264159402b9d461ae200dc0170cde1b2c06780a30e72112c00d846b0a6614c407986c50ad615a44258849110e21ec35c859f071e00ea00dc0cf0146112c66a861b0cde0fdc2028403034a040438b82e103e203cc28b84a50d8a15a4a83884b1046136200bc7390932028c06780170896186c66a8c9700360fdc2028403034a1c5c17081f10a2e129465895070a0232842a084d9010a207c38c882912b1006e05180cf192e112c237846b015e145c299853101e632c410f950701ce319c25b859f097e0a844b54017892e126405180cf194a328400b8225192e006c1e6802b01e6148475188a7086e225c2468c2b28ca283c6dc402b992e0f34652822b0062036c26e8e9b1962147c66895070825006e2538687106a20dc41d882d0f6a1f94275802b2c2203c40fc840b141e53c43aa885b1855005e0f18499194232940518739192e129c00d86552a0e32c43a380cb170e03cc00b8521042e180430286270c5225ec615811324fd006e0f1802f0932325c0f18ca10d0e329439c80f30a42011465880650036229c10b88350c52512a00dc4991942329464b84a703c6319c1d58b870d2e02fc93f85c90035019624c8ca51942325c079804519621a1c39c862d0c4e1a74218888b18ce20bc18881de808b148434387390d9e050433c853d2d023f641c2403b8d0e180ca83862d0d39008e3a880591251001e011803b0546011406d8181011205ec0038185085210bc21980d5004a01941f1870f0e260f5424484670896030c0a389870bae266c12a827b0f4d00ee0c28045085e008c06a80252cee00bca0f402381c619540c0808902f6001c0c28045085e10cc056809d0076557425f8a95025a008c65980ff057a0b2430483032806040c09484d3088e0e0c2998130807702b407181810112022c0bd8007030a0114217843300ea03a407280ad01b60a8c06280eb025200ec01b813d2aa903aeb3b83e30e1e05e2074c2f704f60b2a072c46f08ea008433c40e382f6001c0c28045085e10cc071846f08ea02843ab80ac81c70a8c47280ce800f02ac0c28045085e03540458089000e038c1ff8065283d038e01281152cee507a003c2a3030202240b7808b02f603542148045030a10bc0128065000e0f8c11887130912119c2eb801a819b198c08b404580f60614022817b011602240c0809f041a035c06a80a306b600dc09e8549022a1782022c04502de06043d080d7005e035401240a189fe377c25e8575020900ce0508469085e10b420182a3021e00cc06683e101d20314055835901d6038c072824d075103ae1d180ce81d30134050846908ca0a8c14f8403021e1084216842f032a186c2ae87191c8a1c6c126814705e6409474c8bd30035033602680a108d21194151829f0806043c0198421085a10bc06681950c36157438c871b049a04cc0a382f301d103361a480a1015a03140818a75019a0394519940502160e4c1ac80aa819b031407180cd0742119423483f701d500ce05082a3084210b42178125006503ae0cd805b235a48cc14288ba8067100c087829f08ca11a407586cf01ca09340ca80ad018a040c00081070a4e) (q (ReplayFast.packedGroup 6 0x2e01c806100c6009400580bf009e05a40f7804b023d002e030802500e6191c7b3803900c2018c0088003000e002c18b80130035002e01280072c6e002a039c025007201840318001009f0d7c02740638002018a038c07104e20842038c0071b69018e030802505fa000c01c800700c602fc21581630cee39e49e287ea80c7018401282fd000600e4003925d00c60c5c0388e790027004c13e828680e3001c87081932015018e003819b2c6e39e4031406d800e10ac0b196371cf1004600187630666034ca42802b024e07bc008883c80d7001c92f90730e2a4612033c00702950186000806080c7064c8ba4061807201840038027004a19549ef823312be09bc0054051800e000c0288037062e3652030c0070382009201cc0010071010e1d38043253500e62a882a300720f6401282a7053a01840018fd3097e02e403183fb00ce017484690e904ba4362033c31d2152464c13f915480c7001c0238e8d1c4a1fa496a881d20060c7481b40618072000c0308bc91fa6064c8c2831d21c10186003900b063a41ca01cc0392aaa001c43c867f009200dc18e80608073000c33f80391da1018685c829d04fe469a02fcff920e220748184053863a2692028c30f00a500ee4ae8c0a805f1cc433c402d805a0c5c667402d911219da010cb1106c1007e01a802280370094005c02f011e007c02180210016088c00c873f0c0a00bc1e1829700e216a41db864f0d1219442aa88470f62284c42c86190d5e0e9c2509539050656f42fc844b00361972010c00b00862ef460d802f17da000c5178a31074e0a5c01086af182217dc0fe844b01550086344801918361ccc2d586050786019c42c87b511264e3c9db82832a7239ea00fc02f00160ed4b3b834906be007c590802118221afc9c8853117d9008614b8111076a30140c884ef0b56087c0708bbd0d1224ec00180190c0a0f0c3339659027a1f4c5e68b871be60a0c9c785070f661edc3da815302ae221c3c3870d0d3e06f435986b70b8e1704059401facee0d7c1a48111052e0ed43a3800b0032181401783c300e2192c32782230d12007c2aa884b108e221c42c86a90df2195495e401f8a2e14740314013a1ce09c480a400b801605f4012800b00060f841ec8349005e004c369806d0cf2014409e8677072e00ec1d586c10042007c51994c70712031c1058cf8803f0094005806d0cf2004c1a480030da600bc02883d9027a19dc1cb803b0d82061411983e106be228c016801f00be04344cf403b986200ec030405f83460e24770820b033e200c20d8758803f1b4c012800b0006004c017806d0cf2014409e818504660f841af88a30d9e01ac1ec952d00f2575c5b583ab003e217c84388f108ee017c77c406d80d60094005800307b2004c0c2842b06b101ae012800b06be0f6421680bf02fa1b4c027c0031ea24ce4015400b801602fc0128233008600040208007030e02d487e400b809e000401282330026001c9ef800a80a3014430b84991655013e01280438002001c0e0403b878230d2016c5fd0086126461f4013972e01c432c400b92be58f2000c0130016082c000803126de12e4027802d00d611bc241803b0142140c73382c9124639b404a406b805a002c000803126de05dc0be82a30096390403a80eb0c7619e437489230049004e005820b000200c49b784b902fa00b400185432cee03f400988f7299612fc10681e70246027c94c86870cce0c8a009c4832ad2107a005c17702fa00c40008517009e000c2c189910312002c2a1853b1c1259dc0d380fd00fa08340f3820f2726505c3c287dd0235002e0008177006226442c18445009e00b4213846f0a0a14f4005808102ee00c44c88583088a0b8c0b5817d00060a940a2837d0b4601cc78a876f056e159c00940018062013c001800128a61524035820d071e029c0f39417016101ae027800128a600b40bd800302fa0834213809f0cce01b41ad807a800300c4027817d000211d410680030246027c343866700f60d6c035967703ce03f47bb406b8cf20332000c03102ee12e40be802d1322110403a896109060002027c421005900f607d82428027004400982ab04d900b60be817b009e00b401e803126de12e40bb816b000610d42df80bf016a02a403a93cf08de22ac28184610b0639b407f82c9058203f400b8095039a07d43408d11013900f601894f1086a009405f967700ea507a016c17b009e10d4016817b02fa000c04f803d2cee01ec17d8116807b00f406b402d809e00c49b784b902ee01dc035802d00fe16c4a3e803d01520d3c4cc80d681030ebc2988ec280ff05ec027843480ef05f4027817b072a01d2035c04f00624dbc0bd82a5198a10d2027c031097205f401984fd00d6082c02782bd00ee01a420082a480ef01ac02782bd005a0092027c4fd0066013c21683f702f605f40188003026e01dc05d963d03620a5c0888029011e037408480250e3e199c06c9677138a208203bc4fd02fa01ac105817b000619e4a7082ef19820036019842d2c7a003415240758546012c0f78068805b00c49b782c9005a0992039c345253501b60029201062a5852035c03102ee264a016c16106be0b241d3802c80c707ecaf54047832e0c7480b403d884e01b200ac015012d005e03a807700fe018c0358227002e01cc001835b0242149c33380f9008d) (ReplayFast.packedGroup 5 0x531c33c837729c2190c01f83e105921e2caf58cf70d5a118c67c403f801600944048798802b100c216800900060a741ec811f06c2058401080010027002c003843880135854001800b00360b2400b80590012004c1528809005a0a3c0338031047100260058007017e39cc01f80090085004e00d82c9002e006414b873906920e3c1e887db053a001c02c8e1d077a0a9cb0a925d04861e4c96a805f026a526c02a8057044a1d7c0c4804d0006005400982bd040d016600d82c90016100c02c82a510120a4c3cc4059880610b400d82c906c20584153829700060a74010800100b100861b086790de203444a1802080b3002c07d805300ba19840058ccb2856152a027c00b04261db2026d39b08e9012e003827b04fa0012024c00b005a2d1c72a801c808f002c8ff82ff23a5010e0058c8c807f002c647403b8016076c05f803a8073001c0cd830f000900de8ce881d23fd00ae0058213126d00a60058003252e166402280070cf20ddca7081c526de00fa013c00b000e19e4a6386f1038a1e3c23d401d8016001c0cd8317060a401200ac0fb0006002c00380c12c2a064c076806a8027002cb0a883e801f002c18c800e8017002c519800b00260134001842d054607bc215805b00a23b043168018802700740058013004e002c27e800b085a03ec0098003000e10ac0cd805b0cee0c740c984c322fe4dac91840138026000c00583d900860052009c013003b191ca63800a8027002c2168013004a202427e8003000e10ac33b819b00b60c7438a917e80270a7401282a7001610b400e80fb0006001c0be8fd325220d8419080291e3e004c18e8e2721aa46448dd805904b5004e00980468053001c948842d00560c7405e8019007a1e4c14b92d52576170401c802904b200da015c007252210b40098019007a1e4c14b92d525761704015825921d2207486c4047a13a439c14c8ebe8073001c0238751232500de40e91548057001c7468e29211900a60038e8d1c5242a2013c4fd004d0076001800b09fa0056216800710f2012433f8037063a42e431f921c8017000c01580bf001600e405a8029056e007401380311c5a34fca9c8015054a012c20780c90a7e1efc75c4029805600a400180bf0072013c030816907b60a92030c007085619dc18e87ea809f001c2c9831904dd00a6015800b084e00a2015c04f00160b246e0802a80a3001c1ac402b809e002c01580030072001cb1b83171c0a004c323812700620142009c007002501460ba81af25260a92015c00b0592013c1b0804f030605f400583330056191c0d782c7015500ae001800b007201b45f5802a809f00e4008c00100a1))) (q (ReplayFast.packedGroup 4 0x940b880208013002c7a882a307b20094153829d007d0016002807a800f002c7a8801d017e09f45a34005800a0a8c003800b00020112003c011000a036c151800b000e000c00480bf001e026c7a8827102ea0f1c2d88801132100260018009000a0a8c02140118012001415196150016000c0be802c801300cc002c00b0012001403480bf0022002c004800500d202fc0038017005258f200bc00b00d202fc152801b054e0b24404828f0016500c022803100061514037803900b6007c8b3400580120014006c0030096000401d4005800a0a74004961500360a9c16480170006073402390b12cde4e0401b4005885a00240038005009658f42168003007600ac01394c70cf20afc16e400580360b2400b829d0006073400282bf0a1e002c0008040800b000c00d82a7052e001c0068007000a00d40018019085a002c020802b00ca013c01e83dd004617043c9917306e645aa00ac007065601c4843894d0f850026001800b0012005405f8144802b002400a8003008705f40244009802a000c14e811f054e002405f8001007f002c029883f1996152c02e830b04ba423a004c009002a00fc1ec8361053a047c1538043005f097c0174043800e0cac03890870ae21f0a01fc009000605f400940158012000c2168405080600541528051001e) (q (ReplayFast.packedGroup 1 0x3400180050012000400340098002002c21680bf0011002e005800500260a741ec8025054e0a8c002823b047a0d84017801480170014009859907b2) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38120 : (runProg 6 (evenMask 217) (s38120,get4 s38120 0) p38120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,Z6732,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z4616 u38 38) u124 124),Z7651,(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5292 u84 84) u106 106) u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,Z6006,Z2806,Z2806⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3854,Z6878,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z995 u24 24),(R (R Z4777 u84 84) u106 106),Z7841,(R Z995 u24 24)⟩,⟨Z2015,(R (R (R Z5555 u38 38) u90 90) u112 112),Z2015,Z2015⟩,⟨Z3018,Z6146,Z3018,Z3018⟩⟩,⟨⟨Z353,Z4160,Z7101,Z353⟩,⟨Z1291,(R Z4896 u124 124),Z1291,Z1291⟩,⟨Z2327,(R (R Z5718 u38 38) u106 106),Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z6411,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4411 u90 90),Z7356,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1492,(R (R Z5176 u106 106) u124 124),Z1492,Z1492⟩,⟨(R u49 Z2542 49),(R (R Z5833 u112 112) u124 124),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z6560,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,Z6768,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R Z4664 u106 106),Z7691,(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5312 u84 84) u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2855,Z6032,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z6900,(R u65 Z227 65)⟩,⟨(R u86 Z1110 86),(R (R Z4820 u90 90) u107 107),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R Z3094 u44 44),Z6244,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4202 u84 84),Z7125,(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5069 u84 84) u112 112),Z1341,Z1341⟩,⟨Z2355,(R (R Z5739 u107 107) u112 112),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z6450,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4462 u124 124),Z7430,(R u79 Z657 79)⟩,⟨Z1516,(R (R Z5227 u84 84) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2597 49),(R Z5851 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,(R Z6595 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3747,Z6815,(R u1 Z44 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z4710 u112 112),Z7729,(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R Z1892 u38 38),(R Z5478 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),Z6078,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3990,Z6991,(R u86 Z276 86)⟩,⟨(R u88 Z1165 88),(R Z4852 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R Z5606 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),Z6290,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4250 u84 84),(R Z7168 u118 118),(R Z480 u12 12)⟩,⟨Z1389,(R Z5114 u90 90),Z1389,Z1389⟩,⟨(R Z2399 u106 106),(R Z5795 u38 38),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3273 63),Z6492,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z695,Z4504,Z7575,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5245 u84 84) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z5890,Z2652,Z2652⟩,⟨Z3566,Z6660,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z6836,(R u65 Z115 65)⟩,⟨Z961,(R Z4759 u38 38),(R Z7768 u118 118),Z961⟩,⟨Z1923,(R Z5521 u90 90),Z1923,Z1923⟩,⟨Z2978,Z6108,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),(R Z4036 u112 112),Z7058,(R u15 Z308 15)⟩,⟨Z1248,Z4878,Z1248,Z1248⟩,⟨(R Z2162 u44 44),Z5660,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3200,Z6328,Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4366,Z7329,(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5159 u38 38) u107 107),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5814 u38 38) u124 124),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3351,Z6531,Z3351,Z3351⟩⟩,⟨⟨Z717,Z4544,Z7631,Z717⟩,⟨(R u88 Z1650 88),(R Z5265 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2717 49),Z5972,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,(R Z6703 u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3670,Z6737,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4628 u107 107),Z7659,(R u79 Z747 79)⟩,⟨(R Z1763 u106 106),(R (R (R Z5296 u84 84) u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2821 63),Z6016,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3861,Z6882,(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4781 u84 84),(R Z7851 u118 118),(R (R Z1045 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z5559 u90 90) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),Z6158,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4170,Z7107,(R u40 Z366 40)⟩,⟨(R u18 Z1296 18),(R Z4901 u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2338,(R Z5724 u38 38),Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z6420,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,(R Z4420 u90 90),Z7387,Z618⟩,⟨Z1496,Z5186,Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R (R Z5838 u106 106) u107 107),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z6565,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z6777 u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4672 u106 106),Z7696,(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5424 u90 90) u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u40 Z2865 40),Z6050,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,Z6931,(R u65 Z238 65)⟩,⟨Z1141,(R (R Z4824 u90 90) u124 124),Z1141,Z1141⟩,⟨Z2086,(R (R Z5579 u90 90) u124 124),Z2086,Z2086⟩,⟨Z3124,Z6252,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4218 u38 38) u84 84),Z7133,(R u65 Z441 65)⟩,⟨Z1357,(R Z5096 u107 107),Z1357,Z1357⟩,⟨Z2364,(R Z5747 u112 112),Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z6458,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4478 u38 38),Z7434,Z669⟩,⟨Z1529,(R (R (R Z5231 u84 84) u90 90) u112 112),Z1529,Z1529⟩,⟨(R u49 Z2610 49),(R (R Z5857 u107 107) u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z6608,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z6820,(R u65 Z65 65)⟩,⟨Z917,(R Z4718 u112 112),Z7740,Z917⟩,⟨Z1897,(R (R Z5490 u106 106) u112 112),Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z6087,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z283 86),Z4002,Z7015,(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4856,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2143,(R Z5630 u124 124),Z2143,Z2143⟩,⟨(R u127 Z3165 127),Z6300,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4322,(R Z7172 u118 118),(R Z485 u12 12)⟩,⟨Z1394,Z5135,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5799 u38 38) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),Z6500,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z703,(R Z4518 u38 38),Z7584,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5251 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2665,Z5922,Z2665,Z2665⟩,⟨Z3578,(R Z6667 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,Z6840,(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4763,Z7786,(R Z966 u84 84)⟩,⟨Z1968,(R Z5529 u90 90),Z1968,Z1968⟩,⟨Z2983,Z6120,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z317 15),Z4046,(R Z7066 u118 118),(R u15 Z317 15)⟩,⟨(R Z1259 u17 17),(R (R Z4883 u106 106) u107 107),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2211 u44 44),(R (R Z5678 u38 38) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3209,Z6339,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z594 76),(R Z4376 u90 90),Z7333,(R u76 Z594 76)⟩,⟨Z1455,(R (R Z5163 u38 38) u124 124),Z1455,Z1455⟩,⟨(R u113 Z2528 113),(R Z5818 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z6536,Z3359,Z3359⟩⟩,⟨⟨Z721,Z4552,Z7635,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z5984,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,Z6708,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z6742,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4638,Z7674,(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R Z5303 u84 84) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6022 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,Z6889,(R u1 Z200 1)⟩,⟨(R u86 Z1052 86),(R Z4804 u38 38),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,(R Z5563 u90 90),Z2029,Z2029⟩,⟨(R u127 Z3057 127),(R Z6163 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4178,Z7112,(R u88 Z391 88)⟩,⟨Z1300,(R Z5060 u84 84),Z1300,Z1300⟩,⟨Z2344,Z5729,Z2344,Z2344⟩,⟨(R u127 Z3249 127),Z6438,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4436 u38 38),Z7396,(R u15 Z622 15)⟩,⟨Z1501,(R Z5192 u124 124),Z1501,Z1501⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z5843 u106 106) u112 112),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3465,Z6571,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z6783,(R u1 Z36 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4684 u107 107),Z7704,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1860 100),(R Z5450 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u88 Z2903 88),Z6058,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z249,(R Z3907 u84 84),Z6972,Z249⟩,⟨(R Z1151 u24 24),Z4833,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2104,(R (R Z5583 u90 90) u112 112),Z2104,Z2104⟩,⟨(R u63 Z3128 63),Z6264,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4228 u84 84) u106 106),Z7142,(R u65 Z450 65)⟩,⟨Z1366,(R Z5103 u90 90),Z1366,Z1366⟩,⟨Z2382,Z5751,Z2382,Z2382⟩,⟨(R u63 Z3265 63),Z6471,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z686,(R Z4488 u106 106),(R Z7442 u118 118),Z686⟩,⟨Z1536,(R Z5235 u84 84),Z1536,Z1536⟩,⟨(R u113 Z2624 113),(R (R Z5864 u112 112) u124 124),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z6619,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,Z6826,(R Z87 u82 82)⟩,⟨Z925,Z4726,Z7755,Z925⟩,⟨Z1905,(R (R Z5504 u112 112) u124 124),Z1905,Z1905⟩,⟨(R u113 Z2958 113),Z6092,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z288,(R Z4014 u38 38),Z7033,Z288⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4869 u38 38) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2153,(R Z5637 u106 106),Z2153,Z2153⟩,⟨Z3182,Z6308,Z3182,Z3182⟩⟩,⟨⟨Z512,(R Z4342 u106 106),Z7304,Z512⟩,⟨Z1399,Z5140,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5803 u38 38) u107 107) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z6519,Z3319,Z3319⟩⟩,⟨⟨Z708,(R Z4526 u106 106),Z7593,Z708⟩,⟨(R Z1628 u24 24),(R (R Z5256 u84 84) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2673 u36 36),(R Z5947 u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3593,Z6691,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R Z6846 u118 118),(R u65 Z130 65)⟩,⟨(R u18 Z973 18),Z4767,Z7804,(R u18 Z973 18)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5534 u90 90),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2989,Z6126,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z334 79),Z4138,Z7071,(R u79 Z334 79)⟩,⟨Z1277,(R (R Z4887 u106 106) u124 124),Z1277,Z1277⟩,⟨Z2300,(R (R Z5689 u106 106) u112 112),Z2300,Z2300⟩,⟨Z3216,(R Z6344 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4390 u90 90),(R Z7341 u118 118),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1467,Z5167,Z1467,Z1467⟩,⟨(R u113 Z2532 113),(R Z5822 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z6546,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4600 u38 38) u107 107),(R Z7641 u118 118),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,Z5991,Z2755,Z2755⟩,⟨Z3639,Z6713,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3697,Z6747,(R u65 Z23 65)⟩,⟨(R u79 Z755 79),(R Z4654 u106 106),Z7684,(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2847 127),Z6027,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,Z6895,(R u1 Z213 1)⟩,⟨(R u86 Z1059 86),(R Z4815 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2050 40),(R (R Z5569 u90 90) u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3082,Z6168,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z414 1),Z4188,Z7117,(R u1 Z414 1)⟩,⟨(R u18 Z1306 18),(R Z5065 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2349,(R (R Z5734 u106 106) u112 112),Z2349,Z2349⟩,⟨(R u127 Z3253 127),(R Z6443 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4450,Z7422,(R u79 Z646 79)⟩,⟨Z1507,(R (R Z5222 u84 84) u90 90),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z6588,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z6806,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4696 u112 112),Z7720,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5460 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2921 49),Z6064,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3939 u38 38),Z6981,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 Z1158 88),(R Z4845 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,(R Z5589 u38 38),Z2128,Z2128⟩,⟨(R u63 Z3140 63),Z6283,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z469,(R (R Z4238 u84 84) u112 112),Z7159,Z469⟩,⟨Z1375,(R (R Z5108 u90 90) u106 106),Z1375,Z1375⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5791 u38 38),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6486 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,Z4496,Z7485,Z691⟩,⟨(R u86 Z1546 86),(R (R Z5241 u84 84) u107 107),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2635 113),(R Z5870 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,Z6626,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z6830,(R u1 Z91 1)⟩,⟨(R Z939 u17 17),Z4753,Z7763,(R Z939 u17 17)⟩,⟨Z1918,(R (R Z5514 u90 90) u106 106),Z1918,Z1918⟩,⟨Z2968,Z6098,Z2968,Z2968⟩⟩,⟨⟨(R u86 Z292 86),(R Z4028 u107 107),Z7053,(R u86 Z292 86)⟩,⟨Z1236,(R (R Z4874 u38 38) u124 124),Z1236,Z1236⟩,⟨(R Z2157 u44 44),Z5655,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3196,Z6316,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),(R Z4354 u112 112),Z7321,(R u15 Z530 15)⟩,⟨Z1407,(R Z5146 u124 124),Z1407,Z1407⟩,⟨(R u49 Z2510 49),(R Z5810 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6526 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z713,Z4534,Z7604,Z713⟩,⟨(R u88 Z1643 88),(R (R Z5261 u84 84) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2700,Z5959,Z2700,Z2700⟩,⟨Z3613,Z6697,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z153,Z3842,Z6862,Z153⟩,⟨(R u18 Z984 18),(R Z4772 u84 84),Z7816,(R u18 Z984 18)⟩,⟨(R u40 Z1978 40),(R (R Z5540 u90 90) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6131,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,Z7096,(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R (R Z4892 u107 107) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2317,(R Z5702 u112 112),Z2317,Z2317⟩,⟨(R Z3225 u118 118),Z6404,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4404 u90 90),Z7349,(R u76 Z605 76)⟩,⟨Z1479,Z5171,Z1479,Z1479⟩,⟨(R u113 Z2537 113),(R Z5827 u107 107),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z6555,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4607 u38 38) u112 112),Z7646,(R u15 Z735 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5288 u84 84) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5996,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3645,Z6721,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z6733,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z4618 u38 38),Z7656,(R u79 Z744 79)⟩,⟨(R u100 Z1750 100),(R (R Z5293 u84 84) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2814 63),Z6007,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3858,(R Z6879 u118 118),(R (R Z166 u12 12) u36 36)⟩,⟨Z1023,(R (R Z4778 u84 84) u107 107),(R Z7842 u118 118),Z1023⟩,⟨Z2016,(R (R Z5556 u38 38) u90 90),Z2016,Z2016⟩,⟨(R u63 Z3019 63),Z6148,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z354,(R Z4162 u106 106),Z7104,Z354⟩,⟨Z1292,Z4897,Z1292,Z1292⟩,⟨Z2329,(R (R Z5721 u38 38) u112 112),Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z6412,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4414 u90 90) u124 124),Z7359,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1493,(R Z5177 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2543 49),(R Z5834 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z6562 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z6769,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R Z4666 u106 106) u124 124),Z7693,(R u15 Z762 15)⟩,⟨(R u100 Z1847 100),(R Z5418 u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2859,Z6038,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z6919,(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4821 u90 90),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R (R Z5574 u90 90) u107 107),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R Z3095 u44 44),Z6246,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4204 u84 84),(R Z7126 u118 118),(R u65 Z434 65)⟩,⟨Z1343,(R Z5070 u84 84),Z1343,Z1343⟩,⟨Z2358,(R Z5740 u107 107),Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z6452,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4466,Z7431,(R u79 Z658 79)⟩,⟨Z1519,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1519,Z1519⟩,⟨(R u49 Z2598 49),(R (R Z5852 u106 106) u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z6596 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3749,Z6817,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4712 u112 112),(R Z7730 u118 118),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1893 u38 38),(R Z5481 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),Z6079,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z277,(R Z3994 u90 90),Z6995,Z277⟩,⟨Z1167,(R Z4853 u107 107),Z1167,Z1167⟩,⟨(R Z2135 u107 107),(R (R Z5621 u38 38) u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3162 127),Z6291,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4314 u90 90),Z7169,(R Z481 u12 12)⟩,⟨Z1390,Z5127,Z1390,Z1390⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R (R Z5796 u38 38) u106 106) u107 107),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3274 63),Z6494,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,(R Z4506 u124 124),(R Z7576 u118 118),Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5246 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2654,Z5906,Z2654,Z2654⟩,⟨Z3572,Z6663,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R Z6837 u118 118),(R u65 Z116 65)⟩,⟨Z963,Z4760,Z7775,Z963⟩,⟨Z1955,(R (R Z5523 u38 38) u90 90),Z1955,Z1955⟩,⟨Z2979,Z6110,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),Z4038,Z7060,(R u15 Z309 15)⟩,⟨Z1251,(R Z4879 u112 112),Z1251,Z1251⟩,⟨Z2203,Z5662,Z2203,Z2203⟩,⟨Z3201,Z6334,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4370 u90 90),(R Z7330 u118 118),(R u79 Z550 79)⟩,⟨Z1447,(R Z5160 u38 38),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z5815 u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z6532,Z3352,Z3352⟩⟩,⟨⟨Z718,(R Z4546 u124 124),(R Z7632 u118 118),Z718⟩,⟨Z1655,(R (R Z5266 u84 84) u124 124),Z1655,Z1655⟩,⟨(R u49 Z2719 49),Z5978,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R Z6704 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,Z6738,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4632,Z7663,(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5297 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u63 Z2824 63),Z6018,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3863,(R Z6883 u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4782 u84 84) u124 124),(R Z7852 u118 118),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),(R (R Z5560 u90 90) u107 107),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3031 63),Z6159,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u40 Z371 40),Z4172,Z7108,(R u40 Z371 40)⟩,⟨(R u18 Z1297 18),Z4902,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2339,(R Z5725 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z6426,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4422,Z7392,(R u15 Z619 15)⟩,⟨Z1497,(R Z5187 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2547 49),(R (R (R Z5839 u106 106) u107 107) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z6566,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z6778,(R u65 Z32 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4676 u107 107),Z7701,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1854 100),(R (R Z5427 u90 90) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2870,Z6051,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z6959,(R u65 Z239 65)⟩,⟨Z1142,(R Z4825 u90 90),Z1142,Z1142⟩,⟨Z2089,(R Z5580 u90 90),Z2089,Z2089⟩,⟨(R u63 Z3125 63),Z6255,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4222 u84 84),Z7134,(R u65 Z446 65)⟩,⟨Z1362,(R Z5098 u112 112),Z1362,Z1362⟩,⟨Z2367,(R (R Z5748 u112 112) u124 124),Z2367,Z2367⟩,⟨(R u127 Z3262 127),Z6460,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z671,(R Z4480 u38 38),Z7436,Z671⟩,⟨Z1530,(R (R Z5232 u84 84) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2621 113),(R (R (R Z5858 u107 107) u112 112) u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3521,Z6615,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z6821,(R u65 Z66 65)⟩,⟨Z922,(R Z4720 u112 112),Z7744,Z922⟩,⟨Z1899,(R Z5491 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2953 113),Z6088,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z4004,Z7023,Z284⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4857 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2144,(R (R Z5634 u106 106) u112 112),Z2144,Z2144⟩,⟨(R u127 Z3166 127),Z6302,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4326,Z7294,(R u76 Z486 76)⟩,⟨Z1395,(R Z5136 u124 124),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5800 u38 38) u106 106) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6504,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z704,(R Z4520 u38 38),Z7585,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5253 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2668 u36 36),Z5930,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,(R Z6668 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,Z6842,(R u65 Z127 65)⟩,⟨(R Z967 u84 84),(R Z4764 u112 112),(R Z7792 u118 118),(R Z967 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5530 u90 90) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2984,Z6122,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z320 15),(R Z4122 u84 84),Z7067,(R u15 Z320 15)⟩,⟨(R Z1260 u17 17),(R Z4884 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2212 u44 44),(R Z5679 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3210,Z6340,Z3210,Z3210⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4378 u90 90),Z7337,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1456,(R Z5164 u38 38),Z1456,Z1456⟩,⟨(R u113 Z2529 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z6538,Z3372,Z3372⟩⟩,⟨⟨Z722,(R Z4592 u38 38),Z7637,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5279 u38 38) u84 84) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),Z5986,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z6710 u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z6744,(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z4644 u124 124),Z7677,(R u79 Z752 79)⟩,⟨(R Z1787 u36 36),(R Z5304 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2840 127),(R Z6023 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,Z6890,(R u1 Z201 1)⟩,⟨(R u86 Z1053 86),(R Z4806 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2038 40),(R (R Z5564 u90 90) u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3062 127),(R Z6164 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4180,Z7114,(R u88 Z393 88)⟩,⟨(R u18 Z1302 18),(R Z5061 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2345,(R Z5730 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z6439,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4438,(R Z7397 u118 118),(R u15 Z630 15)⟩,⟨Z1503,(R (R Z5213 u38 38) u84 84),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5844 u106 106),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3488,Z6572,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z6789,(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4690 u107 107),Z7708,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5451,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6059,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z258,Z3923,Z6973,Z258⟩,⟨(R Z1153 u24 24),(R Z4836 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R (R Z5584 u90 90) u124 124),Z2107,Z2107⟩,⟨(R u63 Z3136 63),Z6270,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4230 u84 84) u107 107),Z7144,(R u65 Z452 65)⟩,⟨Z1369,(R Z5104 u90 90),Z1369,Z1369⟩,⟨Z2383,(R Z5752 u124 124),Z2383,Z2383⟩,⟨(R u63 Z3266 63),Z6472,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R Z4490 u107 107),Z7449,Z688⟩,⟨(R u86 Z1540 86),(R Z5236 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2632 113),(R Z5865 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,Z6620,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z6827 u118 118),Z88⟩,⟨Z934,(R Z4730 u124 124),Z7756,Z934⟩,⟨Z1906,(R Z5509 u90 90),Z1906,Z1906⟩,⟨Z2961,(R Z6094 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z289 86),(R Z4016 u38 38),(R Z7034 u118 118),(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4870 u38 38) u107 107),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2154,(R (R Z5639 u107 107) u112 112),Z2154,Z2154⟩,⟨Z3188,Z6310,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z524 15),(R Z4344 u106 106),(R Z7305 u118 118),(R u15 Z524 15)⟩,⟨Z1401,(R Z5141 u106 106),Z1401,Z1401⟩,⟨(R u40 Z2469 40),(R (R Z5804 u38 38) u107 107),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3320,Z6520,Z3320,Z3320⟩⟩,⟨⟨Z709,(R Z4528 u106 106),(R Z7595 u118 118),Z709⟩,⟨Z1629,(R Z5257 u84 84),Z1629,Z1629⟩,⟨(R u100 Z2679 100),Z5955,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3595,Z6692,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z6847,Z139⟩,⟨(R u18 Z974 18),(R Z4769 u84 84),Z7807,(R u18 Z974 18)⟩,⟨(R Z1975 u118 118),(R (R Z5535 u90 90) u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2990,Z6127,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z335 79),Z4142,Z7079,(R u79 Z335 79)⟩,⟨Z1280,(R Z4888 u106 106),Z1280,Z1280⟩,⟨Z2302,(R Z5690 u106 106),Z2302,Z2302⟩,⟨Z3219,Z6346,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4396 u90 90) u106 106),Z7342,(R u76 Z602 76)⟩,⟨Z1470,(R Z5168 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2533 113),(R Z5823 u107 107),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z6547,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z728 15),(R Z4602 u38 38),Z7642,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5284 u38 38) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,Z5992,Z2764,Z2764⟩,⟨Z3641,Z6715,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z6764,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4656 u106 106),(R Z7685 u118 118),(R u79 Z757 79)⟩,⟨(R u100 Z1798 100),(R (R Z5309 u84 84) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2849 127),Z6028,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,Z6897,(R u65 Z221 65)⟩,⟨Z1075,(R (R Z4817 u38 38) u90 90),Z1075,Z1075⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R (R Z5570 u90 90) u106 106) u124 124),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3086,Z6234,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),(R Z4194 u84 84),Z7118,(R u1 Z415 1)⟩,⟨Z1307,(R (R Z5066 u84 84) u106 106),Z1307,Z1307⟩,⟨Z2351,(R Z5735 u106 106),Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z6444 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4454 u112 112),Z7423,(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5223 u84 84) u90 90),Z1510,Z1510⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z5848 u106 106) u112 112) u124 124),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3495,Z6590,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3741,Z6807,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z878 18),Z4700,Z7722,(R u18 Z878 18)⟩,⟨Z1886,(R Z5473 u38 38),Z1886,Z1886⟩,⟨(R u49 Z2926 49),Z6067,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3978,Z6986,(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 Z1159 88),Z4848,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2130 u106 106) u107 107),Z5600,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3151 127),Z6284,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z477,(R (R Z4239 u84 84) u112 112),Z7160,Z477⟩,⟨Z1376,(R (R Z5111 u90 90) u112 112),Z1376,Z1376⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5792 u38 38) u112 112),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3270 63),(R Z6487 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z692,(R Z4498 u112 112),Z7487,Z692⟩,⟨(R Z1549 u90 90),(R Z5242 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2636 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z6627,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z6831,(R u1 Z92 1)⟩,⟨(R Z940 u17 17),(R Z4754 u90 90),Z7765,(R Z940 u17 17)⟩,⟨Z1919,(R (R Z5517 u90 90) u112 112),Z1919,Z1919⟩,⟨Z2969,Z6099,Z2969,Z2969⟩⟩,⟨⟨(R u86 Z293 86),Z4030,Z7055,(R u86 Z293 86)⟩,⟨Z1239,(R Z4875 u38 38),Z1239,Z1239⟩,⟨(R Z2158 u44 44),(R Z5656 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3197,Z6318,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),(R Z4356 u112 112),Z7322,(R u15 Z531 15)⟩,⟨Z1409,Z5147,Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R (R Z5811 u38 38) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6527 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z714,Z4536,Z7611,Z714⟩,⟨Z1645,(R (R Z5262 u84 84) u107 107),Z1645,Z1645⟩,⟨(R u49 Z2706 49),Z5960,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,Z6699,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3847,Z6870,(R Z162 u12 12)⟩,⟨(R u18 Z985 18),(R Z4773 u84 84),Z7837,(R u18 Z985 18)⟩,⟨(R u40 Z1983 40),(R Z5541 u90 90),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6132,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4154 u38 38),Z7097,(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z4893 u107 107),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2318,(R Z5704 u112 112),Z2318,Z2318⟩,⟨(R Z3227 u118 118),Z6406,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4406 u90 90) u112 112),Z7350,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1480,(R Z5173 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2538 113),(R Z5828 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z6556,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4608 u38 38) u112 112),Z7648,(R u15 Z739 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5289 u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z5998,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3649,Z6727,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,Z6735,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4620 u38 38),Z7657,(R u79 Z745 79)⟩,⟨(R u100 Z1751 100),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u63 Z2815 63),Z6008,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3859,Z6880,(R (R Z167 u12 12) u36 36)⟩,⟨Z1037,(R Z4779 u84 84),(R Z7849 u118 118),Z1037⟩,⟨Z2019,(R (R (R Z5557 u38 38) u90 90) u124 124),Z2019,Z2019⟩,⟨(R u63 Z3023 63),Z6155,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4164 u106 106),(R Z7105 u118 118),(R u40 Z360 40)⟩,⟨(R u18 Z1293 18),(R (R Z4899 u112 112) u124 124),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2330,(R Z5722 u38 38),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6414,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4416 u90 90) u124 124),Z7361,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1494,(R (R Z5179 u107 107) u112 112),Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R Z5835 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R Z6563 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z6775,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R (R Z4668 u106 106) u124 124),Z7694,(R u15 Z766 15)⟩,⟨(R u100 Z1848 100),(R Z5419 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2860,Z6040,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3883,Z6920,(R u65 Z233 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4822 u90 90) u112 112),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2083,(R (R Z5577 u90 90) u112 112),Z2083,Z2083⟩,⟨(R Z3096 u44 44),Z6248,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4206 u84 84),Z7127,(R u65 Z437 65)⟩,⟨Z1355,(R (R Z5071 u84 84) u124 124),Z1355,Z1355⟩,⟨Z2360,(R Z5743 u112 112),Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z6454,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R Z7432 u118 118),(R u79 Z659 79)⟩,⟨(R Z1525 u22 22),(R (R (R Z5229 u84 84) u90 90) u107 107),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2608 49),(R (R Z5853 u107 107) u112 112),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3508,Z6599,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z6818,(R u65 Z62 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z4714 u112 112) u124 124),Z7731,(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1894 u38 38),(R (R Z5488 u106 106) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),Z6080,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3995 u90 90),Z6997,(R u86 Z281 86)⟩,⟨Z1174,Z4854,Z1174,Z1174⟩,⟨Z2141,(R Z5625 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3163 127),Z6292,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4316 u90 90),(R Z7170 u118 118),(R Z483 u12 12)⟩,⟨Z1392,(R Z5129 u38 38),Z1392,Z1392⟩,⟨Z2401,(R (R Z5797 u38 38) u106 106),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z6495,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z697,Z4510,Z7577,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5247 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2656,Z5915,Z2656,Z2656⟩,⟨Z3575,Z6664,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z6838,(R u65 Z117 65)⟩,⟨(R Z964 u84 84),(R Z4761 u106 106),Z7783,(R Z964 u84 84)⟩,⟨Z1957,(R (R Z5525 u90 90) u106 106),Z1957,Z1957⟩,⟨Z2980,Z6112,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z314 15),(R Z4042 u124 124),Z7062,(R u15 Z314 15)⟩,⟨Z1254,(R Z4881 u124 124),Z1254,Z1254⟩,⟨Z2204,(R (R Z5676 u38 38) u112 112),Z2204,Z2204⟩,⟨Z3202,Z6336,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z555 79),(R Z4372 u90 90),Z7331,(R u79 Z555 79)⟩,⟨Z1452,(R (R Z5161 u38 38) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R (R Z5816 u38 38) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,Z6534,Z3353,Z3353⟩⟩,⟨⟨Z719,(R Z4548 u124 124),Z7633,Z719⟩,⟨Z1659,(R Z5267 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2738 113),Z5980,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z6706,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,Z6739,(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z4634 u112 112),(R Z7665 u118 118),(R u79 Z749 79)⟩,⟨Z1783,(R (R (R Z5299 u84 84) u107 107) u112 112),Z1783,Z1783⟩,⟨(R u63 Z2826 63),Z6019,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3864,Z6885,(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4783 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2027 u104 104),(R Z5561 u90 90),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3036 63),Z6160,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4174 u112 112),Z7109,(R Z374 u24 24)⟩,⟨Z1298,(R Z4903 u124 124),Z1298,Z1298⟩,⟨Z2342,(R Z5726 u107 107),Z2342,Z2342⟩,⟨(R u63 Z3247 63),Z6428,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4426,Z7394,(R u15 Z620 15)⟩,⟨Z1499,(R (R Z5188 u112 112) u124 124),Z1499,Z1499⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z5840 u106 106) u107 107),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3463,Z6567,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z6781,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),(R (R Z4678 u107 107) u112 112),Z7702,(R u79 Z786 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5428 u90 90),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u40 Z2871 40),Z6054,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z244,Z3895,Z6961,Z244⟩,⟨Z1145,Z4827,Z1145,Z1145⟩,⟨Z2095,(R (R Z5581 u90 90) u112 112),Z2095,Z2095⟩,⟨(R u63 Z3126 63),Z6256,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4224 u84 84),Z7136,(R u65 Z447 65)⟩,⟨Z1363,Z5099,Z1363,Z1363⟩,⟨(R Z2369 u38 38),(R Z5749 u112 112),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3263 127),Z6462,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z680,Z4482,Z7440,Z680⟩,⟨(R u86 Z1534 86),(R (R (R Z5233 u84 84) u90 90) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2622 113),(R (R Z5859 u107 107) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,Z6616,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z6823,(R u65 Z68 65)⟩,⟨Z923,(R Z4722 u124 124),(R Z7746 u118 118),Z923⟩,⟨Z1900,(R (R Z5492 u106 106) u124 124),Z1900,Z1900⟩,⟨(R u113 Z2955 113),Z6090,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4006,Z7026,(R u86 Z285 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4858,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2145,(R Z5635 u106 106),Z2145,Z2145⟩,⟨Z3175,Z6304,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z496 76),Z4328,Z7295,(R u76 Z496 76)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5801 u38 38) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z6511,Z3317,Z3317⟩⟩,⟨⟨Z706,Z4522,(R Z7586 u118 118),Z706⟩,⟨Z1606,(R (R Z5254 u84 84) u112 112),Z1606,Z1606⟩,⟨(R Z2670 u36 36),Z5938,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3589,Z6670,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,Z6844,(R u65 Z128 65)⟩,⟨Z969,Z4765,Z7793,Z969⟩,⟨(R Z1972 u104 104),(R Z5531 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2986,Z6123,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z328 79),Z4130,Z7069,(R u79 Z328 79)⟩,⟨Z1273,(R (R Z4885 u106 106) u112 112),Z1273,Z1273⟩,⟨(R Z2214 u44 44),(R Z5683 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3213,(R Z6342 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4386 u38 38) u90 90),Z7339,(R u76 Z599 76)⟩,⟨Z1464,(R Z5165 u106 106),Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R Z5820 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3373,Z6539,Z3373,Z3373⟩⟩,⟨⟨Z723,(R (R Z4594 u38 38) u106 106),Z7639,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5281 u38 38) u84 84) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z5988,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z6711 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3694,Z6745,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4646,Z7682,(R u79 Z753 79)⟩,⟨(R Z1788 u36 36),(R (R Z5305 u84 84) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2841 127),(R Z6024 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3874,Z6891,(R u1 Z211 1)⟩,⟨(R u86 Z1057 86),Z4808,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2039 40),(R (R Z5567 u90 90) u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6166,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4182 u124 124),Z7115,(R Z401 u104 104)⟩,⟨(R u18 Z1303 18),(R Z5062 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2347,Z5731,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z6440,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4442 u106 106),Z7411,(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5215 u84 84) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2569 113),(R (R Z5845 u106 106) u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3489,Z6580,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3737,Z6790,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4692 u107 107),Z7709,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5452 u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2912,Z6062,Z2912,Z2912⟩⟩,⟨⟨(R Z269 u38 38),Z3927,Z6978,(R Z269 u38 38)⟩,⟨(R Z1154 u24 24),Z4838,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R Z5585 u90 90),Z2108,Z2108⟩,⟨(R u63 Z3137 63),Z6272,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z455,(R (R Z4232 u84 84) u107 107),Z7146,Z455⟩,⟨Z1370,(R (R Z5106 u38 38) u90 90),Z1370,Z1370⟩,⟨Z2384,(R (R Z5789 u38 38) u106 106),Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z6480,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,(R Z4492 u107 107),Z7478,Z689⟩,⟨(R u86 Z1541 86),(R Z5239 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2633 113),Z5867,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z6623 u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3767,Z6828,(R u1 Z89 1)⟩,⟨Z935,(R Z4732 u124 124),(R Z7757 u118 118),Z935⟩,⟨Z1907,(R Z5510 u90 90),Z1907,Z1907⟩,⟨Z2965,(R Z6095 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z290 86),Z4018,Z7035,(R u86 Z290 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4872 u38 38) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,(R (R Z5648 u112 112) u124 124),Z2155,Z2155⟩,⟨Z3194,Z6311,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),Z4350,Z7306,(R u15 Z525 15)⟩,⟨Z1403,(R Z5144 u112 112),Z1403,Z1403⟩,⟨(R Z2477 u44 44),(R (R Z5807 u38 38) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,Z6523,Z3321,Z3321⟩⟩,⟨⟨Z710,(R Z4530 u107 107),Z7596,Z710⟩,⟨(R Z1630 u24 24),(R (R Z5259 u38 38) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2685 100),Z5956,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3596,(R Z6695 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z6855,Z141⟩,⟨Z979,(R (R Z4770 u84 84) u90 90),(R Z7813 u118 118),Z979⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5538 u90 90) u112 112),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6128,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4144,Z7081,(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R (R Z4890 u107 107) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2303,(R Z5692 u106 106),Z2303,Z2303⟩,⟨Z3222,Z6348,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4400 u90 90) u107 107),Z7343,(R u76 Z603 76)⟩,⟨Z1471,Z5169,Z1471,Z1471⟩,⟨(R u113 Z2534 113),(R (R Z5824 u107 107) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3393,Z6548,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z731 15),(R Z4604 u38 38),Z7643,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5285 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2774 u38 38),Z5994,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3642,Z6719,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z6766,(R u65 Z25 65)⟩,⟨Z758,(R (R Z4658 u106 106) u112 112),Z7686,Z758⟩,⟨(R u100 Z1801 100),(R (R Z5310 u84 84) u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2850 127),Z6030,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,Z6898,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4818 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5571 u90 90) u106 106),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R Z3092 u44 44),Z6242,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4198 u84 84) u90 90),Z7119,(R u1 Z420 1)⟩,⟨(R u18 Z1308 18),(R (R Z5067 u84 84) u107 107),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2352,(R (R Z5736 u106 106) u124 124),Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z6446,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4456 u112 112),Z7424,(R u79 Z648 79)⟩,⟨Z1512,(R (R Z5224 u84 84) u90 90),Z1512,Z1512⟩,⟨Z2594,(R (R Z5849 u106 106) u112 112),Z2594,Z2594⟩,⟨Z3496,Z6591,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,Z6808,(R u1 Z42 1)⟩,⟨(R u18 Z879 18),Z4706,Z7727,(R u18 Z879 18)⟩,⟨Z1887,(R (R Z5474 u38 38) u106 106),Z1887,Z1887⟩,⟨(R u49 Z2929 49),Z6068,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3980,Z6988,(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1161 88),(R Z4850 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5601 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3152 127),(R Z6286 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,(R Z4242 u84 84),Z7162,Z478⟩,⟨Z1382,(R Z5112 u90 90),Z1382,Z1382⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5793 u38 38),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R Z6488 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,(R Z4500 u112 112),Z7567,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5243 u84 84) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z5872 u124 124),Z2645,Z2645⟩,⟨Z3557,Z6628,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,Z6833,(R u1 Z103 1)⟩,⟨(R Z941 u17 17),Z4756,(R Z7766 u118 118),(R Z941 u17 17)⟩,⟨Z1920,(R (R Z5519 u90 90) u124 124),Z1920,Z1920⟩,⟨Z2976,Z6100,Z2976,Z2976⟩⟩,⟨⟨Z295,Z4032,Z7056,Z295⟩,⟨Z1241,(R Z4876 u106 106),Z1241,Z1241⟩,⟨(R Z2159 u44 44),Z5658,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3198,Z6320,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4358,Z7324,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,(R Z5157 u38 38),Z1412,Z1412⟩,⟨(R u49 Z2515 49),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z6528 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z715,(R Z4538 u112 112),Z7622,Z715⟩,⟨(R u88 Z1647 88),(R Z5263 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2707 49),Z5968,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z6700,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3848,Z6871,(R (R Z163 u12 12) u36 36)⟩,⟨(R u18 Z986 18),(R (R Z4775 u38 38) u84 84),Z7839,(R u18 Z986 18)⟩,⟨Z1989,(R (R Z5551 u38 38) u90 90),Z1989,Z1989⟩,⟨(R (R Z3016 u90 90) u106 106),Z6136,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4156 u38 38),Z7098,(R u79 Z346 79)⟩,⟨Z1287,(R Z4894 u112 112),Z1287,Z1287⟩,⟨Z2319,(R Z5707 u124 124),Z2319,Z2319⟩,⟨(R Z3228 u118 118),Z6408,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4408 u90 90) u112 112),(R Z7351 u118 118),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1490,(R (R Z5174 u106 106) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2540 113),Z5829,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z6558,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R Z4610 u38 38),Z7649,(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5290 u84 84) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5999,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3651,Z6728,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z6736,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4624 u106 106),(R Z7658 u118 118),(R u79 Z746 79)⟩,⟨(R u100 Z1754 100),(R (R Z5295 u84 84) u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u63 Z2820 63),Z6015,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 Z174 100),Z3860,(R Z6881 u118 118),(R u100 Z174 100)⟩,⟨Z1038,(R (R Z4780 u84 84) u112 112),Z7850,Z1038⟩,⟨Z2022,(R (R Z5558 u38 38) u90 90),Z2022,Z2022⟩,⟨(R u63 Z3024 63),Z6156,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,(R Z4168 u107 107),Z7106,Z364⟩,⟨Z1295,(R Z4900 u112 112),Z1295,Z1295⟩,⟨Z2331,(R (R Z5723 u38 38) u124 124),Z2331,Z2331⟩,⟨(R u63 Z3237 63),Z6416,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4418 u90 90),(R Z7368 u118 118),(R u76 Z612 76)⟩,⟨Z1495,(R Z5183 u112 112),Z1495,Z1495⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5836,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3456,(R Z6564 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z6776,(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z4670 u106 106),(R Z7695 u118 118),(R u15 Z767 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5420 u90 90),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u40 Z2862 40),Z6042,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,Z6929,(R u65 Z237 65)⟩,⟨Z1129,(R Z4823 u90 90),Z1129,Z1129⟩,⟨Z2084,(R Z5578 u90 90),Z2084,Z2084⟩,⟨(R Z3097 u44 44),Z6250,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4210 u84 84),Z7131,(R u65 Z440 65)⟩,⟨Z1356,(R Z5072 u84 84),Z1356,Z1356⟩,⟨Z2361,Z5746,Z2361,Z2361⟩,⟨(R u127 Z3260 127),Z6456,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4472,Z7433,(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),(R (R Z5230 u84 84) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2609 49),(R Z5854 u107 107),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z6600,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,Z6819,(R u65 Z63 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z4716 u112 112) u124 124),(R Z7732 u118 118),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1896 u38 38),(R Z5489 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),Z6086,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z282,Z3998,Z7000,Z282⟩,⟨Z1181,(R Z4855 u112 112),Z1181,Z1181⟩,⟨Z2142,(R Z5626 u107 107),Z2142,Z2142⟩,⟨(R u127 Z3164 127),Z6298,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z484,Z4318,Z7171,Z484⟩,⟨Z1393,(R Z5134 u112 112),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5798 u38 38) u106 106) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),Z6496,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z702,Z4512,Z7578,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5249 u38 38) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2658,Z5918,Z2658,Z2658⟩,⟨Z3577,(R Z6666 u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z6839,(R u65 Z118 65)⟩,⟨(R Z965 u84 84),(R Z4762 u107 107),Z7784,(R Z965 u84 84)⟩,⟨Z1959,(R (R Z5528 u90 90) u112 112),Z1959,Z1959⟩,⟨Z2981,Z6118,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z315 15),(R Z4044 u124 124),Z7065,(R u15 Z315 15)⟩,⟨(R Z1257 u17 17),Z4882,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2210 u44 44),(R Z5677 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3203,Z6338,Z3203,Z3203⟩⟩,⟨⟨(R u76 Z593 76),(R Z4374 u90 90),Z7332,(R u76 Z593 76)⟩,⟨Z1454,(R Z5162 u38 38),Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R (R Z5817 u106 106) u107 107),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z6535,Z3357,Z3357⟩⟩,⟨⟨Z720,Z4550,Z7634,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5277 u38 38) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z5982,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z6707,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3690,Z6740,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z750 79),(R Z4636 u112 112),Z7666,(R u79 Z750 79)⟩,⟨Z1785,(R (R Z5300 u84 84) u107 107),Z1785,Z1785⟩,⟨(R u127 Z2834 127),Z6020,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,Z3866,Z6888,Z194⟩,⟨(R u86 Z1051 86),(R Z4799 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2028 u104 104),(R (R Z5562 u90 90) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6162 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4176 u112 112),Z7110,(R u88 Z382 88)⟩,⟨(R u18 Z1299 18),(R (R Z5059 u84 84) u90 90),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2343,(R Z5728 u112 112),Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z6436,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4434 u38 38),(R Z7395 u118 118),(R u15 Z621 15)⟩,⟨Z1500,(R Z5189 u112 112),Z1500,Z1500⟩,⟨(R u49 Z2549 49),(R (R Z5842 u106 106) u107 107),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,Z6568,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z6782,Z35⟩,⟨(R u79 Z787 79),(R (R Z4680 u107 107) u112 112),(R Z7703 u118 118),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5429 u90 90) u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u88 Z2892 88),Z6056,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z247,Z3903,Z6970,Z247⟩,⟨(R Z1150 u24 24),(R Z4832 u107 107),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,(R (R (R Z5582 u90 90) u112 112) u124 124),Z2096,Z2096⟩,⟨(R u63 Z3127 63),Z6260,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4226 u84 84) u106 106),Z7139,(R u65 Z449 65)⟩,⟨Z1364,(R Z5102 u90 90),Z1364,Z1364⟩,⟨(R Z2372 u38 38),(R Z5750 u124 124),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3264,Z6464,Z3264,Z3264⟩⟩,⟨⟨Z682,Z4484,Z7441,Z682⟩,⟨(R u86 Z1535 86),(R (R Z5234 u84 84) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2623 113),(R Z5863 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,Z6618,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z6825,(R u65 Z70 65)⟩,⟨Z924,(R Z4724 u124 124),Z7747,Z924⟩,⟨Z1901,(R Z5493 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2956 113),Z6091,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4008,Z7031,(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4868 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2146,(R (R Z5636 u106 106) u124 124),Z2146,Z2146⟩,⟨Z3177,Z6306,Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4334 u38 38),Z7296,(R (R Z510 u90 90) u106 106)⟩,⟨Z1398,(R Z5139 u38 38),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5802 u38 38) u107 107),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z6512,Z3318,Z3318⟩⟩,⟨⟨Z707,Z4524,Z7587,Z707⟩,⟨(R Z1627 u24 24),(R Z5255 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u36 36),Z5942,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3591,Z6672,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,Z6845,(R u65 Z129 65)⟩,⟨(R u18 Z972 18),(R Z4766 u124 124),Z7795,(R u18 Z972 18)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5533 u38 38) u90 90),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2987,Z6124,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z331 79),(R Z4134 u90 90),Z7070,(R u79 Z331 79)⟩,⟨Z1274,(R Z4886 u106 106),Z1274,Z1274⟩,⟨Z2295,Z5684,Z2295,Z2295⟩,⟨Z3215,(R Z6343 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4388 u38 38) u90 90),Z7340,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1465,(R Z5166 u107 107),Z1465,Z1465⟩,⟨(R u113 Z2531 113),(R (R Z5821 u106 106) u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6540,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4596 u38 38) u106 106),Z7640,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5282 u38 38) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2750 u118 118),Z5990,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3637,(R Z6712 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R Z6746 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),(R (R Z4652 u106 106) u107 107),(R Z7683 u118 118),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),(R (R Z5307 u84 84) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2846 127),Z6026,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3875,Z6892,(R u1 Z212 1)⟩,⟨(R u86 Z1058 86),(R Z4814 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2040 40),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3073,Z6167,Z3073,Z3073⟩⟩,⟨⟨Z406,Z4186,(R Z7116 u118 118),Z406⟩,⟨(R u18 Z1305 18),(R (R Z5064 u38 38) u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2348,(R Z5733 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3252 127),(R Z6442 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4444 u106 106),Z7412,(R u79 Z645 79)⟩,⟨Z1506,(R (R Z5218 u84 84) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2570 113),(R Z5846 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z6587,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,Z6792,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4694 u112 112),Z7719,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5457 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6063,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3931,Z6979,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1156 88),Z4844,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,(R (R Z5586 u90 90) u124 124),Z2109,Z2109⟩,⟨(R u63 Z3138 63),Z6280,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z459,(R Z4234 u84 84),Z7151,Z459⟩,⟨Z1371,(R Z5107 u90 90),Z1371,Z1371⟩,⟨Z2394,(R (R Z5790 u38 38) u107 107),Z2394,Z2394⟩,⟨(R u63 Z3268 63),Z6484,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,Z4494,Z7483,Z690⟩,⟨Z1542,(R (R Z5240 u84 84) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2634 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R Z6624 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,Z6829,(R u1 Z90 1)⟩,⟨(R Z938 u17 17),(R Z4751 u84 84),Z7758,(R Z938 u17 17)⟩,⟨Z1911,(R (R Z5512 u38 38) u90 90),Z1911,Z1911⟩,⟨Z2966,(R Z6096 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z291,(R Z4024 u106 106),(R Z7036 u118 118),Z291⟩,⟨Z1235,(R Z4873 u38 38),Z1235,Z1235⟩,⟨Z2156,(R Z5654 u38 38),Z2156,Z2156⟩,⟨Z3195,Z6312,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z529 15),Z4352,Z7320,(R u15 Z529 15)⟩,⟨Z1405,Z5145,Z1405,Z1405⟩,⟨(R u49 Z2509 49),(R Z5808 u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z6524,Z3322,Z3322⟩⟩,⟨⟨Z712,(R Z4532 u107 107),Z7601,Z712⟩,⟨(R Z1631 u24 24),(R Z5260 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2695 u84 84) u124 124),Z5958,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3601,(R Z6696 u118 118),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z147,Z3830,Z6859,Z147⟩,⟨Z980,(R Z4771 u84 84),Z7814,Z980⟩,⟨Z1977,(R Z5539 u90 90),Z1977,Z1977⟩,⟨(R (R Z3013 u90 90) u124 124),Z6130,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4146,Z7095,(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z4891 u107 107),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2316,(R Z5698 u112 112),Z2316,Z2316⟩,⟨(R Z3224 u118 118),Z6402,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4402 u90 90),Z7345,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1478,(R Z5170 u124 124),Z1478,Z1478⟩,⟨(R u113 Z2536 113),(R Z5825 u107 107),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z6554,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4606 u38 38) u112 112),Z7644,(R u15 Z732 15)⟩,⟨Z1712,(R Z5287 u84 84),Z1712,Z1712⟩,⟨(R Z2775 u22 22),Z5995,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,Z6720,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,Z6767,(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R Z4660 u106 106) u112 112),(R Z7687 u118 118),(R u15 Z760 15)⟩,⟨(R Z1817 u107 107),(R Z5311 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2852 127),Z6031,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R Z6899 u118 118),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4819 u90 90) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5572 u90 90) u107 107),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3093,Z6243,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4200 u84 84) u90 90),Z7124,(R u1 Z424 1)⟩,⟨Z1311,(R Z5068 u84 84),Z1311,Z1311⟩,⟨Z2354,(R Z5737 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z6448,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4458,Z7426,(R u79 Z656 79)⟩,⟨Z1513,(R (R (R Z5226 u38 38) u84 84) u90 90),Z1513,Z1513⟩,⟨(R u49 Z2596 49),(R (R Z5850 u106 106) u124 124),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,Z6592,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3746,Z6814,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4708,(R Z7728 u118 118),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1891,(R (R Z5477 u38 38) u112 112),Z1891,Z1891⟩,⟨(R u49 Z2932 49),Z6072,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,(R Z3982 u84 84),Z6989,Z275⟩,⟨(R u88 Z1162 88),Z4851,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5604 u112 112),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3153 127),(R Z6288 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z479,(R (R Z4246 u84 84) u124 124),Z7167,Z479⟩,⟨Z1388,(R (R Z5113 u90 90) u124 124),Z1388,Z1388⟩,⟨(R Z2398 u112 112),(R (R Z5794 u38 38) u124 124),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3272 63),Z6490,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z694,Z4502,Z7574,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z5882,Z2647,Z2647⟩,⟨Z3559,Z6659,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,Z6835,(R u1 Z104 1)⟩,⟨Z960,Z4757,Z7767,Z960⟩,⟨Z1922,(R Z5520 u90 90),Z1922,Z1922⟩,⟨Z2977,Z6106,Z2977,Z2977⟩⟩,⟨⟨Z300,(R Z4034 u112 112),Z7057,Z300⟩,⟨Z1242,(R Z4877 u107 107),Z1242,Z1242⟩,⟨(R Z2160 u44 44),(R Z5659 u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3199,Z6326,Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4362 u124 124),Z7328,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1426 76),(R (R Z5158 u38 38) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2518 49),(R (R Z5813 u38 38) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z6530,Z3327,Z3327⟩⟩,⟨⟨Z716,(R Z4540 u112 112),Z7627,Z716⟩,⟨(R u88 Z1649 88),(R (R Z5264 u84 84) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2712 49),Z5970,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3616,(R Z6702 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3849,Z6873,(R Z164 u36 36)⟩,⟨Z990,(R Z4776 u84 84),(R Z7840 u118 118),Z990⟩,⟨Z2003,(R (R (R Z5552 u38 38) u90 90) u106 106),Z2003,Z2003⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6140,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z349,Z4158,Z7099,Z349⟩,⟨(R u18 Z1290 18),Z4895,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2326,(R Z5717 u38 38),Z2326,Z2326⟩,⟨(R Z3229 u118 118),Z6410,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4410 u90 90),Z7352,(R u76 Z608 76)⟩,⟨Z1491,(R Z5175 u106 106),Z1491,Z1491⟩,⟨Z2541,Z5831,Z2541,Z2541⟩,⟨Z3418,Z6559,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R Z4612 u38 38),(R Z7650 u118 118),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R Z5291 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6000,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3661,Z6730,Z3661,Z3661⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38120 ok38120)
