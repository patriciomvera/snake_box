import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s22912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482479148) (lf 57349) (lf 57349)) (node (lf 56628003266567) (lf 113254932774952) (lf 56628003266567) (lf 56628003266567)) (node (lf 47834326425623) (lf 7305676342096147333132) (lf 47834326425623) (lf 47834326425623)) (lf 2056439)) (node (node (lf 110511187370117) (lf 85767007469584) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638579221) (lf 810743595539005486) (lf 31339638579221) (lf 31339638579221)) (node (lf 942183) (lf 11408965674) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 10134659219) (lf 1134990677302935576) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 1044909887320743944) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 3539291)) (node (node (lf 10537361547) (lf 8265042150715703230492) (lf 10537361547) (lf 10537361547)) (node (lf 1053962173398212802) (lf 990902975072010314) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712114357) (lf 123156241842192))) (node (node (node (lf 1335435) (lf 837768497676632116) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 1135026961187029032) (lf 7046766601) (lf 7046766601)) (node (lf 104576584825608357357895706) (lf 107761535320076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227907)) (node (node (lf 11476770955) (lf 131948911886352) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 1135006070465986612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990819) (lf 120958225186866) (lf 1990819) (lf 1990819)) (lf 3359035)) (node (node (lf 10182836931262867980292) (lf 9298059816646293913624) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 47834058006599) (lf 1004418175557320724) (lf 47834058006599) (lf 47834058006599)) (lf 7584210991) (lf 3260771)) (node (node (lf 10478164982626875768844) (lf 98959536521256) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12322920488879339946054) (lf 6124949611188743929864) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16577880247) (lf 85766403620892))) (node (node (node (lf 10000343173) (lf 123158389325900) (lf 10000343173) (lf 10000343173)) (node (lf 3020251149) (lf 1116991671687872556) (lf 3020251149) (lf 3020251149)) (node (lf 68725718605853) (lf 6567806583544469602324) (lf 68725718605853) (lf 68725718605853)) (lf 3375377)) (node (node (lf 81000834017453136196747268) (lf 138546787221520) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524279119913) (lf 8265123239698251857992) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781959) (lf 8560181070686570725444) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 3691192343) (lf 900805692213231644) (lf 3691192343) (lf 3691192343)) (node (lf 7896134315035445444742) (lf 882803389875388466) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1974505) (lf 3277173)) (node (node (lf 221199) (lf 1116988373152940072) (lf 221199) (lf 221199)) (node (lf 16107962574) (lf 91268592222216) (lf 16107962574) (lf 16107962574)) (lf 8389615707) (lf 95668450738216))) (node (node (node (lf 13355786375) (lf 1117015863829921888) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 123151745384492) (lf 1466419) (lf 1466419)) (node (lf 1135030266232520860) (lf 8560054953404329705510) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3244315)) (node (node (lf 11745222791) (lf 927825091356852248) (lf 11745222791) (lf 11745222791)) (node (lf 1532085) (lf 9298167937122211463254) (lf 1532085) (lf 1532085)) (lf 136905372803303) (lf 3490127)) (node (node (lf 10330320810210796666888) (lf 981870486713892892) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15638012101) (lf 945863680263340100) (lf 15638012101) (lf 15638012101)) (lf 66528306159669) (lf 3506559)) (node (node (lf 6509830169) (lf 963870381587218472) (lf 6509830169) (lf 6509830169)) (node (lf 16443482323) (lf 127552476479496) (lf 16443482323) (lf 16443482323)) (lf 14020102025499227619420) (lf 98966985670700)))) (node (node (node (node (lf 155659) (lf 138551552344108) (lf 155659) (lf 155659)) (node (lf 1035927981531652258) (lf 131948912148520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118211661586583) (lf 9002776796880513089548) (lf 118211661586583) (lf 118211661586583)) (lf 2023647)) (node (node (lf 900803497552822404) (lf 100059182333968) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825639445) (lf 837768491838160948) (lf 3825639445) (lf 3825639445)) (node (lf 1925349) (lf 11945836594) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 12013723795) (lf 6715425574329711493144) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 9396019212) (lf 1613893) (lf 1613893)) (lf 1126030764498567338) (lf 3293533)) (node (node (lf 12550627467) (lf 1008892084881031196) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478159274122) (lf 990907373118521426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543) (lf 138549404860432))) (node (node (node (lf 7158066364012550996100) (lf 1008906383028650038) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841543503883) (lf 1117024657037197352) (lf 25841543503883) (lf 25841543503883)) (node (lf 138003407790235) (lf 108861046964236) (lf 138003407790235) (lf 138003407790235)) (lf 3318163)) (node (node (lf 11476885643) (lf 900818886352863248) (lf 11476885643) (lf 11476885643)) (node (lf 100617260679318) (lf 9298167918430513791028) (lf 100617260679318) (lf 100617260679318)) (node (lf 16443547845) (lf 13153894456) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 10268876947) (lf 1080947480969445400) (lf 10268876947) (lf 10268876947)) (node (lf 47834057990151) (lf 1004423673115541524) (lf 47834057990151) (lf 47834057990151)) (lf 16175194343) (lf 3211625)) (node (node (lf 10537361549) (lf 5100634152) (lf 10537361549) (lf 10537361549)) (node (lf 16040714443) (lf 7305541231908302716936) (lf 16040714443) (lf 16040714443)) (lf 2039929) (lf 878300893853155356))) (node (node (node (lf 13221666949) (lf 138551552344140) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1116992771199516716) (lf 1433647) (lf 1433647)) (node (lf 68725718491165) (lf 7305712375291212873748) (lf 68725718491165) (lf 68725718491165)) (lf 3490065)) (node (node (lf 10470137994) (lf 702645107438092312) (lf 10470137994) (lf 10470137994)) (node (lf 1531963) (lf 1008919572671742028) (lf 1531963) (lf 1531963)) (node (lf 1908841) (lf 8560235113882099269700) (lf 1908841) (lf 1908841)) (lf 3424585)) (node (node (lf 10268893331) (lf 1008892084880736284) (lf 10268893331) (lf 10268893331)) (node (lf 1646665) (lf 990889780932476978) (lf 1646665) (lf 1646665)) (lf 8255332435) (lf 3424633)) (node (node (lf 86441664369572614215221262) (lf 900818886352863272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033618214931) (lf 93467615510536) (lf 50033618214931) (lf 50033618214931)) (lf 16980599019) (lf 109962102112296))) (node (node (node (lf 13355901063) (lf 83565568262160) (lf 13355901063) (lf 13355901063)) (node (lf 63225878470707) (lf 981897974504865836) (lf 63225878470707) (lf 63225878470707)) (node (lf 778319) (lf 882796790993584166) (lf 778319) (lf 778319)) (lf 3490077)) (node (node (lf 10035172900632860393480) (lf 1080947480969150488) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16980074653) (lf 9298276037806919712880) (lf 16980074653) (lf 16980074653)) (lf 136905372803273) (lf 3227987)) (node (node (lf 84122707067016) (lf 1134992876326191132) (lf 84122707067016) (lf 84122707067016)) (node (lf 1044945627757707400) (lf 990899676537126980) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1675405039932162100) (lf 10939072528)) (node (node (lf 1466531) (lf 1135007169977434152) (lf 1466531) (lf 1466531)) (node (lf 16443400341) (lf 7231790286609372577804) (lf 16443400341) (lf 16443400341)) (lf 16980549853) (lf 109962102112300)))) (node (node (node (node (lf 1204357) (lf 95668450983982) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 1117005965339246632) (lf 3825541159) (lf 3825541159)) (node (lf 1108007568553951382) (lf 882782497342423052) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658067569)) (node (node (lf 2885787659) (lf 131948911853584) (lf 2885787659) (lf 2885787659)) (node (lf 12148170901) (lf 8265042163909842763828) (lf 12148170901) (lf 12148170901)) (node (lf 1925351) (lf 108863597101106) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 14161436819) (lf 8855247886883911794712) (lf 14161436819) (lf 14161436819)) (node (lf 11953832472922519257092) (lf 1004396185324437524) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7583932461) (lf 3408225)) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 51132458688525) (lf 14967079004) (lf 51132458688525) (lf 51132458688525)) (lf 7986798679) (lf 107212584615960))) (node (node (node (lf 4630585349) (lf 1008908582051905594) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380184383498) (lf 95662612267052) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9224371956933029609626) (lf 8117477196528920117260) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408135)) (node (node (lf 1155085) (lf 1080962874132037648) (lf 1155085) (lf 1155085)) (node (lf 1107986125593821334) (lf 7896107283534492270646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7047274535) (lf 13556596792) (lf 7047274535) (lf 7047274535)) (lf 3178821)) (node (node (lf 99516071190661) (lf 8265123213309972791320) (lf 99516071190661) (lf 99516071190661)) (node (lf 98531217785703672605851654) (lf 1004410480183771174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943791) (lf 3260781)) (node (node (lf 121506572181645) (lf 123151745122344) (lf 121506572181645) (lf 121506572181645)) (node (lf 8781650092016033906830) (lf 6272559592575707807752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872528070710259417144) (lf 981874339434151964))) (node (node (node (lf 4764803079) (lf 1135020366734786638) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 981894675969933356) (lf 11745452175) (lf 11745452175)) (node (lf 139103322218715) (lf 7453367392674450538516) (lf 139103322218715) (lf 139103322218715)) (lf 3277077)) (node (node (lf 1140973575) (lf 8855139800492854706200) (lf 1140973575) (lf 1140973575)) (node (lf 11585104751532957843482) (lf 1080983764853276748) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642281) (lf 8560280149878373056580) (lf 66528037642281) (lf 66528037642281)) (lf 3342667)) (node (node (lf 12282159251) (lf 783712100156801052) (lf 12282159251) (lf 12282159251)) (node (lf 57729259970569) (lf 122609103093816) (lf 57729259970569) (lf 57729259970569)) (lf 16846332147) (lf 3219847)) (node (node (lf 1237135) (lf 981883680853491752) (lf 1237135) (lf 1237135)) (node (lf 12470512453668770955282) (lf 9127264264) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16846315707) (lf 13086851112))) (node (node (node (lf 40133315338245) (lf 83567984181264) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816619585683) (lf 1117010363385823276) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827023) (lf 1098969576328593446) (lf 1827023) (lf 1827023)) (lf 3473695)) (node (node (lf 1224996691971784712) (lf 810731499300421656) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 138550948823196) (lf 882780300131205128) (lf 138550948823196) (lf 138550948823196)) (lf 1117020816129425608) (lf 3424599)) (node (node (lf 10268868744) (lf 8264952078723155656732) (lf 10268868744) (lf 10268868744)) (node (lf 50032947060747) (lf 14966898758) (lf 50032947060747) (lf 50032947060747)) (lf 16712114419) (lf 98966985670672)) (node (node (lf 160532187676712) (lf 109956263641128) (lf 160532187676712) (lf 160532187676712)) (node (lf 16443285653) (lf 6272640659568023879692) (lf 16443285653) (lf 16443285653)) (lf 1056863) (lf 113260637044780)))) (node (node (node (node (lf 1204359) (lf 1116988376039227438) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 1135024762163740712) (lf 57728185999399) (lf 57728185999399)) (node (lf 51133398278219) (lf 1044912086343680012) (lf 51133398278219) (lf 51133398278219)) (lf 8657969249)) (node (node (lf 5033385995) (lf 109955994976272) (lf 5033385995) (lf 5033385995)) (node (lf 134152566751380) (lf 981883680853688372) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990891) (lf 8117477217419641045042) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 29139004497941) (lf 8855274908481676066840) (lf 29139004497941) (lf 29139004497941)) (node (lf 13490495621) (lf 882786897200971796) (lf 13490495621) (lf 13490495621)) (lf 1957999) (lf 3514795)) (node (node (lf 85837127537679366701088780) (lf 9298140883638609985564) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5167947789) (lf 16376389748) (lf 5167947789) (lf 5167947789)) (lf 16712130791) (lf 1116999920173121560))) (node (node (node (lf 172037) (lf 1135014320964337722) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 98961147199532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725987057755) (lf 134149814779916) (lf 68725987057755) (lf 68725987057755)) (lf 3326217)) (node (node (lf 42333143965709) (lf 109956263641104) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772715033) (lf 981894675969966152) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257863) (lf 16375513144) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 12147990677) (lf 85764860084252) (lf 12147990677) (lf 12147990677)) (node (lf 118210990497927) (lf 1004423674323501094) (lf 118210990497927) (lf 118210990497927)) (lf 1974385) (lf 3482023)) (node (node (lf 270363) (lf 810743593928343592) (lf 270363) (lf 270363)) (node (lf 16175079625) (lf 7453151213295266594824) (lf 16175079625) (lf 16175079625)) (lf 16712122612) (lf 1134996726765027356))) (node (node (node (lf 79187223900077411688054791) (lf 1008926176385433690) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 96218744414351) (lf 1135017065582231596) (lf 96218744414351) (lf 96218744414351)) (node (lf 139103053766813) (lf 120956211920916) (lf 139103053766813) (lf 139103053766813)) (lf 3408153)) (node (node (lf 5301723143) (lf 819738698689347608) (lf 5301723143) (lf 5301723143)) (node (lf 12550758555) (lf 8043744299713359953998) (lf 12550758555) (lf 12550758555)) (node (lf 13282196226605860044840) (lf 127558113624156) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359055)) (node (node (lf 7896026202252887867526) (lf 900805692213264412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 110514274869385) (lf 127550328922168) (lf 110514274869385) (lf 110514274869385)) (lf 16846315699) (lf 3359103)) (node (node (lf 2214830105) (lf 1135006070465789992) (lf 2214830105) (lf 2214830105)) (node (lf 16309248211) (lf 7453376393276635529224) (lf 16309248211) (lf 16309248211)) (lf 9298289549712696230074) (lf 138549404860456))) (node (node (node (lf 40134926082057) (lf 85764591550480) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061900174174208146) (lf 1117015860944044076) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12987084341976450695200) (lf 127554489745446) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3195173)) (node (node (lf 3422724115) (lf 981868287690637336) (lf 3422724115) (lf 3422724115)) (node (lf 565315) (lf 9127583752) (lf 565315) (lf 565315)) (lf 876619) (lf 3391835)) (node (node (lf 6107127819) (lf 819740899189112860) (lf 6107127819) (lf 6107127819)) (node (lf 99740291179273090748661770) (lf 945866978798223434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980582645) (lf 10939367440)) (node (node (lf 1368103) (lf 1008916274136809512) (lf 1368103) (lf 1368103)) (node (lf 134154513055892) (lf 8560036924712169029644) (lf 134154513055892) (lf 134154513055892)) (lf 974959) (lf 123156241842220))))) (node (node (node (node (node (lf 155653) (lf 136350381572140) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 117653516156968) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12618104422856248672278) (lf 93467883945996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056431)) (node (node (lf 83572078723204) (lf 1008892084880637968) (lf 83572078723204) (lf 83572078723204)) (node (lf 3557187605) (lf 9150395804158429397038) (lf 3557187605) (lf 3557187605)) (node (lf 942187) (lf 1098971775351849002) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 10403094675) (lf 6641611576436974796824) (lf 10403094675) (lf 10403094675)) (node (lf 1630403) (lf 882782499154460684) (lf 1630403) (lf 1630403)) (lf 16846250187) (lf 3178845)) (node (node (lf 14698127515) (lf 927827290380402716) (lf 14698127515) (lf 14698127515)) (node (lf 981897982089117834) (lf 1099000918181838922) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980549861) (lf 123158389325840))) (node (node (node (lf 1597579) (lf 1008905283517022260) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 1080987063388209192) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510733439179) (lf 8117450174931155845132) (lf 121510733439179) (lf 121510733439179)) (lf 3252619)) (node (node (lf 13624254603) (lf 136347495268368) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 8265123228703135580212) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 127555295051826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 10182836931263069331460) (lf 927825091357147160) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 56630151028807) (lf 9932890132) (lf 56630151028807) (lf 56630151028807)) (lf 7449927727) (lf 3309923)) (node (node (lf 86322065875085) (lf 100059182366760) (lf 86322065875085) (lf 86322065875085)) (node (lf 12322920488879339945998) (lf 6272523563778688778248) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577781943) (lf 107212853051420))) (node (node (node (lf 13221568645) (lf 131952334995532) (lf 13221568645) (lf 13221568645)) (node (lf 368683) (lf 1135006070465789996) (lf 368683) (lf 368683)) (node (lf 68725987057741) (lf 765693304271880212) (lf 68725987057741) (lf 68725987057741)) (lf 3408145)) (node (node (lf 85771370446980) (lf 1008923970718318608) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279119897) (lf 9298239987019668127816) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577781927) (lf 111063828348996) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 5838675991) (lf 85767007567900) (lf 5838675991) (lf 5838675991)) (node (lf 8486430125394151096454) (lf 1004410480989077554) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1990771) (lf 3309941)) (node (node (lf 188431) (lf 1135002771930857512) (lf 188431) (lf 188431)) (node (lf 16107962568) (lf 8560036922513145774088) (lf 16107962568) (lf 16107962568)) (lf 8389615675) (lf 98960543219752))) (node (node (node (lf 11208351879) (lf 1117015865977405536) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 131948912148524) (lf 32439284441139) (lf 32439284441139)) (node (lf 794719) (lf 801731996895559718) (lf 794719) (lf 794719)) (lf 3375389)) (node (node (lf 13892706439) (lf 963853888912687128) (lf 13892706439) (lf 13892706439)) (node (lf 1532061) (lf 8855446081551400173658) (lf 1532061) (lf 1532061)) (lf 136904835915977) (lf 3539279)) (node (node (lf 10330428900450345598996) (lf 1008892084880769052) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13490495625) (lf 1004418178778546244) (lf 13490495625) (lf 13490495625)) (lf 68727329415221) (lf 95668450910254)) (node (node (lf 6509830161) (lf 1008906378532012072) (lf 6509830161) (lf 6509830161)) (node (lf 14832787605) (lf 134149546344456) (lf 14832787605) (lf 14832787605)) (lf 139105067245789) (lf 107214463729708)))) (node (node (node (node (lf 9518817189505810874372) (lf 810743601377476654) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1035923583015338118) (lf 136347495530536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116066455) (lf 801717703244398604) (lf 135804116066455) (lf 135804116066455)) (lf 1958111)) (node (node (lf 109961364447366) (lf 109955994943504) (lf 109961364447366) (lf 109961364447366)) (node (lf 7852204085) (lf 8855274923874838855732) (lf 7852204085) (lf 7852204085)) (node (lf 1990885) (lf 990889780730855474) (lf 1990885) (lf 1990885)) (lf 3309867)) (node (node (lf 14161207443) (lf 7379508360984463310872) (lf 14161207443) (lf 14161207443)) (node (lf 42336097181701) (lf 14966423564) (lf 42336097181701) (lf 42336097181701)) (lf 8389484621) (lf 3342685)) (node (node (lf 14698111115) (lf 1080949679992700956) (lf 14698111115) (lf 14698111115)) (node (lf 5167996997) (lf 1004423677276291154) (lf 5167996997) (lf 5167996997)) (lf 8121147495) (lf 89620398538776))) (node (node (node (lf 1089541) (lf 102265520750650) (lf 1089541) (lf 1089541)) (node (lf 32438613270539) (lf 1135039055815114792) (lf 32438613270539) (lf 32438613270539)) (node (lf 9224371956933029675210) (lf 8117459182130410602508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326211)) (node (node (lf 13624369291) (lf 98961147199504) (lf 13624369291) (lf 13624369291)) (node (lf 135252212596902) (lf 9150666023434607001652) (lf 135252212596902) (lf 135252212596902)) (node (lf 134155989721284) (lf 990899676335603768) (lf 134155989721284) (lf 134155989721284)) (lf 3522875)) (node (node (lf 10537312403) (lf 1116976278525280280) (lf 10537312403) (lf 10537312403)) (node (lf 56630687883271) (lf 1044916484390510612) (lf 56630687883271) (lf 56630687883271)) (lf 16175194319) (lf 3309929)) (node (node (lf 121506572230797) (lf 113254932512808) (lf 121506572230797) (lf 121506572230797)) (node (lf 13893197967) (lf 76974940848136) (lf 13893197967) (lf 13893197967)) (lf 66528306077753) (lf 819744752848519196))) (node (node (node (lf 1105927) (lf 1008919577168183374) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 102259682132012) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492374438441861196) (lf 97866467393556) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3522833)) (node (node (lf 85771370446980) (lf 702645107706527768) (lf 85771370446980) (lf 85771370446980)) (node (lf 11584834533905444192282) (lf 981902372551442508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66528037642343) (lf 120959433146436) (lf 66528037642343) (lf 66528037642343)) (lf 3162443)) (node (node (lf 10268893319) (lf 1080949679992406044) (lf 10268893319) (lf 10268893319)) (node (lf 57729259987013) (lf 107758515421240) (lf 57729259987013) (lf 57729259987013)) (lf 8255332403) (lf 3449251)) (node (node (lf 1269911) (lf 98961147199528) (lf 1269911) (lf 1269911)) (node (lf 12470512453668972421186) (lf 7453286321284087955464) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16980599003) (lf 109955995164712))) (node (node (node (lf 13356032135) (lf 83565836697616) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158069854226) (lf 1080977167783411756) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1843423) (lf 11140530214) (lf 1843423) (lf 1843423)) (lf 3522845)) (node (node (lf 10035172900632860393480) (lf 1116976278524985368) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1482909) (lf 1826879) (lf 1482909) (lf 1482909)) (lf 9150666052579048063176) (lf 3277139)) (node (node (lf 84122707067016) (lf 783712102170083356) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663051) (lf 1044942872669577284) (lf 1663051) (lf 1663051)) (lf 1675407238955417652) (lf 10939105296)) (node (node (lf 3557138473) (lf 102259682132008) (lf 3557138473) (lf 3557138473)) (node (lf 16443482309) (lf 7453151215494289850380) (lf 16443482309) (lf 16443482309)) (lf 139105000128732) (lf 10939367468)))) (node (node (node (node (lf 1335429) (lf 107214061273134) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1008923970718318632) (lf 2751782921) (lf 2751782921)) (node (lf 1108007568553853078) (lf 909804095509299212) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658067553)) (node (node (lf 5033271307) (lf 136347495235600) (lf 5033271307) (lf 5033271307)) (node (lf 16443154611) (lf 8855337974269622157364) (lf 16443154611) (lf 16443154611)) (node (lf 1990887) (lf 8117459203021131530290) (lf 1990887) (lf 1990887)) (lf 3506479)) (node (node (lf 1220629) (lf 7379517368183718068248) (lf 1220629) (lf 1220629)) (node (lf 1459205866317692932) (lf 801722103908155412) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 8389238829) (lf 3440993)) (node (node (lf 18143888187405) (lf 8265105201110486532124) (lf 18143888187405) (lf 18143888187405)) (node (lf 5167996941) (lf 15570108511) (lf 5167996941) (lf 5167996941)) (lf 7986798647) (lf 783715955561054232))) (node (node (node (lf 1409392645) (lf 1080971125435793466) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 927837185984806956) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956382669815962) (lf 9002920912068589207564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457287)) (node (node (lf 42332338626571) (lf 1116991671687872528) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339772813353) (lf 8265123229802647207990) (lf 31339772813353) (lf 31339772813353)) (node (lf 6912794663) (lf 14093533240) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 10268876933) (lf 8855446045267516456984) (lf 10268876933) (lf 10268876933)) (node (lf 98531217821732469624815622) (lf 909818390569893926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911055) (lf 3285391)) (node (node (lf 14832345237) (lf 131948911886376) (lf 14832345237) (lf 14832345237)) (node (lf 15101190345) (lf 6567707497755597504520) (lf 15101190345) (lf 15101190345)) (lf 136905775554793) (lf 1008895937198424092))) (node (node (node (lf 2617368583) (lf 1135020368882270286) (lf 2617368583) (lf 2617368583)) (node (lf 16040452267) (lf 1008916274136809516) (lf 16040452267) (lf 16040452267)) (node (lf 123709890977949) (lf 107762072190996) (lf 123709890977949) (lf 123709890977949)) (lf 3293461)) (node (node (lf 3154255887) (lf 83565836828696) (lf 3154255887) (lf 3154255887)) (node (lf 12550824107) (lf 1117012562409111628) (lf 12550824107) (lf 12550824107)) (node (lf 62129453998121) (lf 127556637229126) (lf 62129453998121) (lf 62129453998121)) (lf 3375437)) (node (node (lf 14429642899) (lf 810733698323677212) (lf 14429642899) (lf 14429642899)) (node (lf 1477220814650114056) (lf 516152) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 16443662547) (lf 3391869)) (node (node (lf 1826967) (lf 1008905279020367912) (lf 1826967) (lf 1826967)) (node (lf 14698602707) (lf 990866690986672136) (lf 14698602707) (lf 14698602707)) (lf 16846250203) (lf 113260637044776))) (node (node (node (lf 22541666230281) (lf 981868287690473488) (lf 22541666230281) (lf 22541666230281)) (node (lf 6863008549520194945170) (lf 1008926169741606956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843297) (lf 7305793449980110340134) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 1224996691971768328) (lf 819738698689380376) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 516155) (lf 891787499385962504) (lf 516155) (lf 516155)) (lf 1117024664621465800) (lf 3473751)) (node (node (lf 1269787) (lf 8855247889082935050268) (lf 1269787) (lf 1269787)) (node (lf 58829040082955) (lf 990900776048754758) (lf 58829040082955) (lf 58829040082955)) (lf 136905641320629) (lf 107214463729680)) (node (node (lf 160531650772996) (lf 927851479636181032) (lf 160531650772996) (lf 160531650772996)) (node (lf 134155184259268) (lf 747674507715854348) (lf 134155184259268) (lf 134155184259268)) (lf 1056831) (lf 117658683621420)))) (node (node (node (node (lf 1335431) (lf 1116999921649516590) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 1008926169741606952) (lf 57727112241161) (lf 57727112241161)) (node (lf 67626206978075) (lf 1098955282677432332) (lf 67626206978075) (lf 67626206978075)) (lf 3162371)) (node (node (lf 5033517067) (lf 5100634128) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 1008905279020564532) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 9002920932959310135346) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 29138736029701) (lf 8265042148516679974936) (lf 29138736029701) (lf 29138736029701)) (node (lf 15369543813) (lf 1004410478975811604) (lf 15369543813) (lf 15369543813)) (lf 7584211051) (lf 3539297)) (node (node (lf 10478164982626875818004) (lf 9298167905236374257692) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6241755149) (lf 1044956066809110620) (lf 6241755149) (lf 6241755149)) (lf 16712130775) (lf 89620666974236))) (node (node (node (lf 4630683653) (lf 109962102145096) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 981883680853491756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332555816989) (lf 8560280119092047478796) (lf 53332555816989) (lf 53332555816989)) (lf 3178765)) (node (node (lf 42334217707533) (lf 113254932774928) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524279136297) (lf 1008916274136842312) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257831) (lf 1044956066809086008) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 6641530511650192507012) (lf 783712100156768284) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 127008023109831) (lf 882798991828877354) (lf 127008023109831) (lf 127008023109831)) (lf 1657395039200723048) (lf 3506545)) (node (node (lf 270351) (lf 900815587817930792) (lf 270351) (lf 270351)) (node (lf 131956429406408) (lf 81372987424776) (lf 131956429406408) (lf 131956429406408)) (lf 16712122600) (lf 1135014318951071772))) (node (node (node (lf 9597689991) (lf 1080983770423492698) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 113254932774956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16980386013) (lf 127553281785876) (lf 16980386013) (lf 16980386013)) (lf 3424537)) (node (node (lf 5301985295) (lf 837753097467265048) (lf 5301985295) (lf 5301985295)) (node (lf 16845856939) (lf 8265123247394833252438) (lf 16845856939) (lf 16845856939)) (node (lf 13282160193960348811304) (lf 134155183489116) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3408207)) (node (node (lf 1253401) (lf 85767007600668) (lf 1253401) (lf 1253401)) (node (lf 15638012103) (lf 1004411581708681284) (lf 15638012103) (lf 15638012103)) (lf 16309182643) (lf 3383707)) (node (node (lf 2214830097) (lf 900819985864507432) (lf 2214830097) (lf 2214830097)) (node (lf 14698569875) (lf 108860778528776) (lf 14698569875) (lf 14698569875)) (lf 2072701) (lf 138551552344104))) (node (node (node (lf 79791760605864921497911300) (lf 85764859985936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929061901273685835922) (lf 1117024657037197356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450695200) (lf 8560280133385698639910) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227941)) (node (node (lf 5570207763) (lf 1008889885857513496) (lf 5570207763) (lf 5570207763)) (node (lf 581699) (lf 14966390792) (lf 581699) (lf 581699)) (lf 876587) (lf 3440987)) (node (node (lf 6107389979) (lf 837755297698627612) (lf 6107389979) (lf 6107389979)) (node (lf 99740291233316286277107722) (lf 1004418179181199434) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 139104933028021) (lf 13086851088)) (node (node (lf 30239724216359) (lf 1080973869248479272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1098999269451923604) (lf 9002758782482003574796) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 974943) (lf 123158389325868))))) (node (node (node (node (node (lf 90119) (lf 136352529055788) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 119852807847976) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12618104422856248573974) (lf 8117333081340843999244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056415)) (node (node (lf 900803497552822404) (lf 2953117712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7852171315) (lf 7379517383576880857140) (lf 7852171315) (lf 7852171315)) (node (lf 1594336947366314050) (lf 8560172049193664806954) (lf 1594336947366314050) (lf 1594336947366314050)) (lf 3309863)) (node (node (lf 12013707411) (lf 783709903146827800) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 1004413776973873164) (lf 1663171) (lf 1663171)) (lf 16846250155) (lf 3244381)) (node (node (lf 12550627475) (lf 963856087936237596) (lf 12550627475) (lf 12550627475)) (node (lf 1053955576127045770) (lf 14093639762) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980549813) (lf 131954482479120))) (node (node (node (lf 1335443) (lf 1135014320561684532) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 138003542139083) (lf 8560172032700990390284) (lf 138003542139083) (lf 138003542139083)) (lf 3285391)) (node (node (lf 11476787339) (lf 95662612267024) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 8855446060660679245876) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443580645) (lf 134152364916786) (lf 16443580645) (lf 16443580645)) (lf 3440955)) (node (node (lf 86321931657363) (lf 981868287690899480) (lf 86321931657363) (lf 86321931657363)) (node (lf 56630687899719) (lf 14966489108) (lf 56630687899719) (lf 56630687899719)) (lf 7449731119) (lf 3342691)) (node (node (lf 10537361557) (lf 102258474057768) (lf 10537361557) (lf 10537361557)) (node (lf 12322920488879339913230) (lf 630578718380752904) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577650871) (lf 783715955829489692))) (node (node (node (lf 10000375941) (lf 131954482479180) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 100060658843692) (lf 3020251149) (lf 3020251149)) (node (lf 53332555702301) (lf 801722101290909716) (lf 53332555702301) (lf 53332555702301)) (lf 3440913)) (node (node (lf 85771370446980) (lf 1008926169741606928) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279021593) (lf 963883575726948428) (lf 66524279021593) (lf 66524279021593)) (node (lf 15503777959) (lf 8117477227315245695044) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 5838659591) (lf 963856087935942684) (lf 5838659591) (lf 5838659591)) (node (lf 8486466154191170060422) (lf 11946156082) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7852679251) (lf 3252619)) (node (node (lf 778263) (lf 819754091852234792) (lf 778263) (lf 778263)) (node (lf 1728595) (lf 765686707202113544) (lf 1728595) (lf 1728595)) (lf 8255135803) (lf 107214463729704))) (node (node (node (lf 13355835527) (lf 1135030262339436640) (lf 13355835527) (lf 13355835527)) (node (lf 63225610018867) (lf 136347495530540) (lf 63225610018867) (lf 63225610018867)) (node (lf 778331) (lf 97867675353126) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 13892968591) (lf 981868287690604568) (lf 13892968591) (lf 13892968591)) (node (lf 2072763) (lf 9150593986731289870426) (lf 2072763) (lf 2072763)) (lf 136905372803301) (lf 3162451)) (node (node (lf 10330428900450345598984) (lf 1080949679992438812) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 128106595131529) (lf 13154115652) (lf 128106595131529) (lf 128106595131529)) (lf 68727597867061) (lf 123156241842243)) (node (node (lf 1368227) (lf 1080963973643681832) (lf 1368227) (lf 1368227)) (node (lf 16443400389) (lf 6272559594774731063308) (lf 16443400389) (lf 16443400389)) (lf 16980599029) (lf 100066497314860)))) (node (node (node (node (lf 1106053) (lf 819750800632234030) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 138546787221544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553951430) (lf 7231925394598193938444) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 137455464202462)) (node (node (lf 109961364447364) (lf 5100601360) (lf 109961364447364) (lf 109961364447364)) (node (lf 64325255864341) (lf 9150422829054728552500) (lf 64325255864341) (lf 64325255864341)) (node (lf 1876163) (lf 107764085456946) (lf 1876163) (lf 1876163)) (lf 3359023)) (node (node (lf 12013756563) (lf 810731500911099928) (lf 12013756563) (lf 12013756563)) (node (lf 1459208065542299714) (lf 990868890211549196) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 8389533773) (lf 3318163)) (node (node (lf 14698373275) (lf 1116978477548535836) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 1044950569250971730) (lf 42336231399437) (lf 42336231399437)) (lf 8121147479) (lf 107212584583192))) (node (node (node (lf 872488965) (lf 927843788759089210) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 1135043453861691432) (lf 58827831877675) (lf 58827831877675)) (node (lf 8191345281055680184474) (lf 8560181039900245147660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3416479)) (node (node (lf 13624500363) (lf 981883680853491728) (lf 13624500363) (lf 13624500363)) (node (lf 135252212596886) (lf 9298239976024551850036) (lf 135252212596886) (lf 135252212596886)) (node (lf 1892455) (lf 1044942872669356088) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 86321931657349) (lf 1134990677303197720) (lf 86321931657349) (lf 86321931657349)) (node (lf 98531217821735768226848834) (lf 122606687027238) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194287) (lf 3178861)) (node (node (lf 14832345243) (lf 117653515894824) (lf 14832345243) (lf 14832345243)) (node (lf 16040714439) (lf 8117197971152999383048) (lf 16040714439) (lf 16040714439)) (lf 13872528070710259515496) (lf 837759151358033948))) (node (node (node (lf 1006706695) (lf 1008919579315667022) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1080966172666970156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839366271999406604316) (lf 8560090972305744085012) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3178773)) (node (node (lf 10470137988) (lf 702645109854011416) (lf 10470137988) (lf 10470137988)) (node (lf 11585104751532957909034) (lf 1008923970718318668) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 62129454243881) (lf 127556503011396) (lf 62129454243881) (lf 62129454243881)) (lf 3244363)) (node (node (lf 12282175639) (lf 1116978477548240924) (lf 12282175639) (lf 12282175639)) (node (lf 40136939708425) (lf 122608700391480) (lf 40136939708425) (lf 40136939708425)) (lf 7718199347) (lf 3506553)) (node (node (lf 1269903) (lf 927840484519739432) (lf 1269903) (lf 1269903)) (node (lf 12470404365078690807826) (lf 97865662087176) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16980598971) (lf 109964249595944))) (node (node (node (lf 1122313) (lf 810731499300257808) (lf 1122313) (lf 1122313)) (node (lf 11289920815357093109778) (lf 981902372551442476) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1827035) (lf 990883183661088806) (lf 1827035) (lf 1827035)) (lf 3359007)) (node (node (lf 1224988445433233416) (lf 1134990677302902808) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2072757) (lf 666607515869544456) (lf 2072757) (lf 2072757)) (lf 1117024664621465828) (lf 3342675)) (node (node (lf 10268885140) (lf 810733699934355484) (lf 10268885140) (lf 10268885140)) (node (lf 50033081294923) (lf 1099000917779185732) (lf 50033081294923) (lf 50033081294923)) (lf 1675407239156768820) (lf 13086588944)) (node (node (lf 3020234757) (lf 1008908577555300392) (lf 3020234757) (lf 3020234757)) (node (lf 14832672917) (lf 81373255860236) (lf 14832672917) (lf 14832672917)) (lf 1056891) (lf 5100822572)))) (node (node (node (node (lf 1597573) (lf 963865988708352046) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 1080981565829988392) (lf 7046766631) (lf 7046766631)) (node (lf 9076798001593970114710) (lf 9395699724) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034801)) (node (node (lf 2885804043) (lf 138546786926608) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573461) (lf 9150485879449511854132) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892547) (lf 9002902918560800620594) (lf 1892547) (lf 1892547)) (lf 3522863)) (node (node (lf 15944596496403) (lf 9150404799263056248856) (lf 15944596496403) (lf 15944596496403)) (node (lf 1459208065340948484) (lf 1004400583371014164) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1639371844128178220) (lf 3473761)) (node (node (lf 51129237020685) (lf 8265123215508996046876) (lf 51129237020685) (lf 51129237020685)) (node (lf 6241755205) (lf 15571083368) (lf 6241755205) (lf 6241755205)) (lf 7986667575) (lf 878300893584719896))) (node (node (node (lf 106501) (lf 1116999922454822970) (lf 106501) (lf 106501)) (node (lf 129204361715851) (lf 819754091852234796) (lf 129204361715851) (lf 129204361715851)) (node (lf 1810525) (lf 120955675049996) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 42333143932939) (lf 1135006070465789968) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772813337) (lf 900822185156345914) (lf 31339772813337) (lf 31339772813337)) (node (lf 16040927463) (lf 14764703800) (lf 16040927463) (lf 16040927463)) (lf 3227973)) (node (node (lf 12147957909) (lf 9150593950447406153752) (lf 12147957909) (lf 12147957909)) (node (lf 98531217821735768159698950) (lf 11140849702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911023) (lf 3375473)) (node (node (lf 14832345229) (lf 136347495268392) (lf 14832345229) (lf 14832345229)) (node (lf 16174932169) (lf 666607515399782408) (lf 16174932169) (lf 16174932169)) (lf 136905708437736) (lf 1080971123422527516))) (node (node (node (lf 4764852231) (lf 1008923975214694486) (lf 4764852231) (lf 4764852231)) (node (lf 11745419407) (lf 1080973869248479276) (lf 11745419407) (lf 11745419407)) (node (lf 16980353243) (lf 8560172037099036901396) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 5301739535) (lf 783709901133512728) (lf 5301739535) (lf 5301739535)) (node (lf 12550824091) (lf 1135026961187029068) (lf 12550824091) (lf 12550824091)) (node (lf 66527500509225) (lf 120959835799626) (lf 66527500509225) (lf 66527500509225)) (lf 3391821)) (node (node (lf 12282159239) (lf 819740897712635932) (lf 12282159239) (lf 12282159239)) (node (lf 1477237857281687560) (lf 778296) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 16443662515) (lf 3416479)) (node (node (lf 1826959) (lf 1080962874132037672) (lf 1826959) (lf 1826959)) (node (lf 16309215443) (lf 1044909887320424456) (lf 16309215443) (lf 16309215443)) (lf 16846250171) (lf 123156241842216))) (node (node (node (lf 40133852274697) (lf 1080947480969019408) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273753084066) (lf 1080983764853276716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1585337444088922204) (lf 8560172046994641551398) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3522847)) (node (node (lf 1204243) (lf 900803493190008856) (lf 1204243) (lf 1204243)) (node (lf 516151) (lf 909801897895477256) (lf 516151) (lf 516151)) (lf 1117024664621449416) (lf 3539287)) (node (node (lf 3959660571) (lf 9150395794262824747036) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233317385855918146) (lf 1004423676470984774) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16980549875) (lf 100066497314832)) (node (node (lf 160532187643908) (lf 963880277192015912) (lf 160532187643908) (lf 160532187643908)) (node (lf 120960373522580) (lf 7305658327697637818380) (lf 120960373522580) (lf 120960373522580)) (lf 1007735) (lf 119857706909740)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 1080983764853276712) (lf 3825541129) (lf 3825541129)) (node (lf 50033349713947) (lf 7305793435686459179020) (lf 50033349713947) (lf 50033349713947)) (lf 3187075)) (node (node (lf 9597722763) (lf 113254932512784) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 1080962874132234292) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925283) (lf 115460666966066) (lf 1925283) (lf 1925283)) (lf 3506487)) (node (node (lf 10182836931263069331474) (lf 8855337958876459368472) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1026930679425286276) (lf 909808494965243924) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584211047) (lf 3162467)) (node (node (lf 10478164982626875817996) (lf 9150666010240467468316) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12249052438445024641036) (lf 1099000919389798492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16712130743) (lf 107212853018652))) (node (node (node (lf 565253) (lf 113260637044812) (lf 565253) (lf 565253)) (node (lf 1053937981793255562) (lf 1008905279020367916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725718605901) (lf 747678905762365460) (lf 68725718605901) (lf 68725718605901)) (lf 3244301)) (node (node (lf 42334217805837) (lf 119852807847952) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136281) (lf 1080973869248512072) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 1098999263142838328) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 1237015) (lf 810733698323644444) (lf 1237015) (lf 1237015)) (node (lf 127008023044231) (lf 14966669354) (lf 127008023044231) (lf 127008023044231)) (lf 16175194345) (lf 3539313)) (node (node (lf 778273) (lf 95662612267048) (lf 778273) (lf 778273)) (node (lf 15034073288) (lf 6272640657369000624136) (lf 15034073288) (lf 15034073288)) (lf 16712106216) (lf 10939105320))) (node (node (node (lf 10134560903) (lf 1117012567442522202) (lf 10134560903) (lf 10134560903)) (node (lf 1974447) (lf 117653516156972) (lf 1974447) (lf 1974447)) (node (lf 15101304989) (lf 134150351650836) (lf 15101304989) (lf 15101304989)) (lf 3490073)) (node (node (lf 11745222795) (lf 900803493189976088) (lf 11745222795) (lf 11745222795)) (node (lf 16845856923) (lf 8855419057754612645974) (lf 16845856923) (lf 16845856923)) (lf 13282196222757367775272) (lf 3440975)) (node (node (lf 31337759285257) (lf 927827290380140572) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512009) (lf 909834883244310596) (lf 13490512009) (lf 13490512009)) (lf 2007157) (lf 3408255)) (node (node (lf 6509830173) (lf 100060658843688) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 111059801817096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067573) (lf 95668450738220))) (node (node (node (lf 79791760605869319544422404) (lf 810733698323546128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 1135039055815114796) (lf 1482805) (lf 1482805)) (node (lf 1585337444088922144) (lf 8560090984400371990570) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3260709)) (node (node (lf 5570256915) (lf 1080947480969183256) (lf 5570256915) (lf 5570256915)) (node (lf 614467) (lf 990866691188293640) (lf 614467) (lf 614467)) (lf 7181262891) (lf 3473755)) (node (node (lf 85232590957988797898440714) (lf 900805692481929244) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 99740291233317385788735498) (lf 13556768842) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712114405) (lf 113260637044752)) (node (node (lf 30239321546759) (lf 1117002666804314152) (lf 30239321546759) (lf 30239321546759)) (node (lf 134155184144532) (lf 765688906225369100) (lf 134155184144532) (lf 134155184144532)) (lf 909407) (lf 131952334995500))))) (node (node (node (node (node (lf 155655) (lf 138549404860460) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 123151745384488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804116164807) (lf 8560054939110678544396) (lf 135804116164807) (lf 135804116164807)) (lf 2023663)) (node (node (lf 109960357789828) (lf 98959536488464) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412501) (lf 819754093328646196) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 127554758180906) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 14161191059) (lf 9150368770466037219352) (lf 14161191059) (lf 14161191059)) (node (lf 1728707) (lf 9395757068) (lf 1728707) (lf 1728707)) (lf 15772246187) (lf 3277149)) (node (node (lf 14698111123) (lf 981870486714155036) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173196812426) (lf 14966997074) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9298276040563618513076) (lf 136352529055760))) (node (node (node (lf 1597587) (lf 837769597188259894) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 1135030259721961512) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733373595) (lf 9002893890470824935436) (lf 121510733373595) (lf 121510733373595)) (lf 3293443)) (node (node (lf 13624270987) (lf 837768490630152208) (lf 13624270987) (lf 13624270987)) (node (lf 135801968320663) (lf 9150593965840568942644) (lf 135801968320663) (lf 135801968320663)) (node (lf 15638241477) (lf 909834881834975288) (lf 15638241477) (lf 15638241477)) (lf 3473723)) (node (node (lf 99516071190675) (lf 1008889885857775640) (lf 99516071190675) (lf 99516071190675)) (node (lf 47833655336967) (lf 990873288258060308) (lf 47833655336967) (lf 47833655336967)) (lf 16175194347) (lf 3178857)) (node (node (lf 121506572230805) (lf 109955994976296) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893198023) (lf 7231754255613330292744) (lf 13893198023) (lf 13893198023)) (lf 9150697582724241866934) (lf 810737553593761820))) (node (node (node (lf 13221601413) (lf 138549404860492) (lf 13221601413) (lf 13221601413)) (node (lf 368653) (lf 1080963973643681836) (lf 368653) (lf 368653)) (node (lf 68725987057693) (lf 7231925398996240449556) (lf 68725987057693) (lf 68725987057693)) (lf 3457297)) (node (node (lf 9463480452) (lf 1080983764853276688) (lf 9463480452) (lf 9463480452)) (node (lf 11511025036863824265240) (lf 981897974504865868) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076870068535266164902) (lf 9002920942854914785348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 5838921751) (lf 981870486713860124) (lf 5838921751) (lf 5838921751)) (node (lf 8486466157489704943750) (lf 14966734898) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852679219) (lf 3375481)) (node (node (lf 778255) (lf 837768490630152232) (lf 778255) (lf 778255)) (node (lf 63228026216531) (lf 7453250292487068925960) (lf 63228026216531) (lf 63228026216531)) (lf 16980599027) (lf 102265520603176))) (node (node (node (lf 11208417415) (lf 1135039058432458864) (lf 11208417415) (lf 11208417415)) (node (lf 32439284424723) (lf 138546787221548) (lf 32439284424723) (lf 32439284424723)) (node (lf 778327) (lf 8560090982201348735014) (lf 778327) (lf 778327)) (lf 3473693)) (node (node (lf 927837190347636870) (lf 1008889885857480728) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16980074677) (lf 9298167939321234718810) (lf 16980074677) (lf 16980074677)) (lf 136904835899593) (lf 3195219)) (node (node (lf 84122774184073) (lf 1116978477548273692) (lf 84122774184073) (lf 84122774184073)) (node (lf 15638012041) (lf 14966882372) (lf 15638012041) (lf 15638012041)) (lf 1675407239156768882) (lf 89620666875920)) (node (node (lf 1400995) (lf 1116992771199516712) (lf 1400995) (lf 1400995)) (node (lf 14161584277) (lf 6567707499954620760076) (lf 14161584277) (lf 14161584277)) (lf 16980599005) (lf 102265520603180)))) (node (node (node (node (lf 1138821) (lf 837765199141748782) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1008919572671741992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999917328870719638) (lf 8560090967907697573900) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658067577)) (node (node (lf 1138699) (lf 123151745089552) (lf 1138699) (lf 1138699)) (node (lf 7852171285) (lf 8043681235024925491252) (lf 7852171285) (lf 7852171285)) (node (lf 1876131) (lf 8560172053591711318066) (lf 1876131) (lf 1876131)) (lf 3408175)) (node (node (lf 14161240211) (lf 8264952076524132401176) (lf 14161240211) (lf 14161240211)) (node (lf 11953832472922519257092) (lf 765693306889125908) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8389533741) (lf 3375457)) (node (node (lf 8043618171440365453450) (lf 1134992876326453276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6241755211) (lf 14764728412) (lf 6241755211) (lf 6241755211)) (lf 8121147447) (lf 89620398571544))) (node (node (node (lf 73733) (lf 981886984287633466) (lf 73733) (lf 73733)) (node (lf 10994736874783114616842) (lf 810743593928343596) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 9224371956933029675162) (lf 111060070252556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3383707)) (node (node (lf 7453250302387237781643) (lf 1008905279020367888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135252212498582) (lf 9298276004821570879540) (lf 135252212498582) (lf 135252212498582)) (node (lf 7047274567) (lf 13288128568) (lf 7047274567) (lf 7047274567)) (lf 3547567)) (node (node (lf 10537345173) (lf 9150512885654113337368) (lf 10537345173) (lf 10537345173)) (node (lf 98530627489893313900199942) (lf 882796792805621798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040943823) (lf 3244397)) (node (node (lf 10537312397) (lf 119852807585832) (lf 10537312397) (lf 10537312397)) (node (lf 13893165199) (lf 8559919828922833928200) (lf 13893165199) (lf 13893165199)) (lf 13872528070710259515448) (lf 89620667269148))) (node (node (node (lf 2617319431) (lf 1080977173353726030) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 109956263641132) (lf 11745452199) (lf 11745452199)) (node (lf 15101305051) (lf 9932570644) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 1140973579) (lf 8043483061248158040088) (lf 1140973579) (lf 1140973579)) (node (lf 11585104751532957909018) (lf 1008926169741606988) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642313) (lf 134153572876356) (lf 66528037642313) (lf 66528037642313)) (lf 3260747)) (node (node (lf 14429659287) (lf 1134992876326158364) (lf 14429659287) (lf 14429659287)) (node (lf 57729259986953) (lf 111057050353720) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691) (lf 3187075)) (node (node (lf 1826971) (lf 963869282075574312) (lf 1826971) (lf 1826971)) (node (lf 12470512451469747699730) (lf 882780298319167496) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16846315739) (lf 10939367464))) (node (node (node (lf 13745036271623) (lf 900803493189845008) (lf 13745036271623) (lf 13745036271623)) (node (lf 102816619602099) (lf 1080981565829988396) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827031) (lf 1044926379994841126) (lf 1827031) (lf 1827031)) (lf 3408159)) (node (node (lf 1224996691971784716) (lf 783709901133545496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2072733) (lf 666607518017028104) (lf 2072733) (lf 2072733)) (lf 1080992019110461640) (lf 3359063)) (node (node (lf 10268885128) (lf 8043591149838238384156) (lf 10268885128) (lf 10268885128)) (node (lf 58829979623499) (lf 13288333382) (lf 58829979623499) (lf 58829979623499)) (lf 139104933028083) (lf 95668450738192)) (node (node (lf 3557138437) (lf 1116994970222805032) (lf 3557138437) (lf 3557138437)) (node (lf 16443482261) (lf 8559955859918876213260) (lf 16443482261) (lf 16443482261)) (lf 1056879) (lf 13086851116)))) (node (node (node (node (lf 1138823) (lf 1008901984982138926) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 1117010363385823272) (lf 31338833174537) (lf 31338833174537)) (node (lf 1794139) (lf 990868890009927692) (lf 1794139) (lf 1794139)) (lf 8658034785)) (node (node (lf 5033287691) (lf 98959536521232) (lf 5033287691) (lf 5033287691)) (node (lf 16443154581) (lf 9298059832039456702516) (lf 16443154581) (lf 16443154581)) (node (lf 1892515) (lf 111062620389426) (lf 1892515) (lf 1892515)) (lf 3162419)) (node (node (lf 15944596496389) (lf 837753098675372056) (lf 15944596496389) (lf 15944596496389)) (node (lf 15369576645) (lf 81370236256276) (lf 15369576645) (lf 15369576645)) (lf 1639378441197944876) (lf 3490145)) (node (node (lf 10477894764999764770828) (lf 8855419025868775440412) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 51132458639373) (lf 16375513183) (lf 51132458639373) (lf 51132458639373)) (lf 16712130803) (lf 1008895936929988632))) (node (node (node (lf 4630618117) (lf 1135009371618508858) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022219) (lf 900818886352863276) (lf 129205167022219) (lf 129205167022219)) (node (lf 53332555817037) (lf 127552744914956) (lf 53332555817037) (lf 53332555817037)) (lf 3293449)) (node (node (lf 24740957921293) (lf 102259682131984) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524279136309) (lf 927851479636213832) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577798375) (lf 15570108472) (lf 16577798375) (lf 16577798375)) (lf 3260741)) (node (node (lf 10537312389) (lf 9298239960631389061144) (lf 10537312389) (lf 10537312389)) (node (lf 118211393167559) (lf 14966636582) (lf 118211393167559) (lf 118211393167559)) (lf 16040714415) (lf 3457393)) (node (node (lf 990878240020267148) (lf 138546786959400) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16175079631) (lf 7305577260705321746440) (lf 16175079631) (lf 16175079631)) (lf 136905708437736) (lf 1116999920441557020))) (node (node (node (lf 4765048839) (lf 1008926174237950042) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 1117002666804314156) (lf 16040452263) (lf 16040452263)) (node (lf 14832853149) (lf 108861583835156) (lf 14832853149) (lf 14832853149)) (lf 3375385)) (node (node (lf 3154239495) (lf 810731499300388888) (lf 3154239495) (lf 3154239495)) (node (lf 16845856947) (lf 1135030259721961548) (lf 16845856947) (lf 16845856947)) (node (lf 13282196226605860044872) (lf 127556905664586) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457357)) (node (node (lf 14429905047) (lf 837755296490553372) (lf 14429905047) (lf 14429905047)) (node (lf 13490512069) (lf 1826872) (lf 13490512069) (lf 13490512069)) (lf 16577880243) (lf 3539325)) (node (node (lf 122056126677134) (lf 1116991671687872552) (lf 122056126677134) (lf 122056126677134)) (node (lf 14430134419) (lf 107761266884616) (lf 14430134419) (lf 14430134419)) (lf 16846119099) (lf 136352529055784))) (node (node (node (lf 40134926016521) (lf 1116976278524854288) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 1080987063388209196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1585320401457348640) (lf 120957419880486) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178789)) (node (node (lf 1812111379) (lf 83567984345112) (lf 1812111379) (lf 1812111379)) (node (lf 516143) (lf 945830694914506760) (lf 516143) (lf 516143)) (lf 1925227) (lf 3359067)) (node (node (lf 6107144219) (lf 9297969746852769595420) (lf 6107144219) (lf 6107144219)) (node (lf 99739700883462732043010058) (lf 1044943972181205062) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 139104933028069) (lf 102265520603152)) (node (node (lf 160532187676676) (lf 981894675969933352) (lf 160532187676676) (lf 160532187676676)) (node (lf 134155184259220) (lf 91268860657676) (lf 134155184259220) (lf 134155184259220)) (lf 1007727) (lf 119859854393388)))) (node (node (node (node (lf 1204363) (lf 819754099167117364) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 1117012562409111592) (lf 7046897705) (lf 7046897705)) (node (lf 104576584825608357357961242) (lf 7453367388276404027404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3219847)) (node (node (lf 10403029131) (lf 123151745122320) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 1116991671688069172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 8560235103986494619698) (lf 1990851) (lf 1990851)) (lf 3211577)) (node (node (lf 10182836929063844724740) (lf 9150485864056349065240) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630279) (lf 1004413777510744084) (lf 1630279) (lf 1630279)) (lf 7584211023) (lf 3228003)) (node (node (lf 10478164980977407000588) (lf 95660598984744) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (lf 16577880279) (lf 89620667007004))) (node (node (node (lf 9463472261) (lf 113262784528460) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 1080962874132037676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398229021) (lf 8560036929110215540756) (lf 51133398229021) (lf 51133398229021)) (lf 3326221)) (node (node (lf 81000834017446539126980612) (lf 123151745384464) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638497305) (lf 1135017065582264392) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040911015) (lf 108864805060676) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 1677910023) (lf 819740897712603164) (lf 1677910023) (lf 1677910023)) (node (lf 8486466157489772093634) (lf 990885382885965866) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1974511) (lf 3178869)) (node (node (lf 221207) (lf 1008901980485435432) (lf 221207) (lf 221207)) (node (lf 16107815112) (lf 747672308692598792) (lf 16107815112) (lf 16107815112)) (lf 2056315) (lf 4496654376))) (node (node (node (lf 11208302727) (lf 1135026963804553306) (lf 11208302727) (lf 11208302727)) (node (lf 1966254) (lf 119852807847980) (lf 1966254) (lf 1966254)) (node (lf 16980353181) (lf 765703199876530214) (lf 16980353181) (lf 16980353181)) (lf 3522841)) (node (node (lf 13892706443) (lf 83567984312344) (lf 13892706443) (lf 13892706443)) (node (lf 1126002723126591642) (lf 8855446079352376918102) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13282196226605859799080) (lf 3457359)) (node (node (lf 84626873552489231146975240) (lf 963856087935975452) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 128106595147913) (lf 1004413780731969604) (lf 128106595147913) (lf 128106595147913)) (lf 68727597867123) (lf 3473791)) (node (node (lf 2214797329) (lf 927841584031383592) (lf 2214797329) (lf 2214797329)) (node (lf 14832787653) (lf 120955406614536) (lf 14832787653) (lf 14832787653)) (lf 8389566557) (lf 107214061027372))) (node (node (node (lf 110511187370119) (lf 900805692213133328) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825639475) (lf 1135043453861691436) (lf 3825639475) (lf 3825639475)) (node (lf 15101313244) (lf 909820588183715882) (lf 15101313244) (lf 15101313244)) (lf 3309861)) (node (node (lf 5570453523) (lf 1116976278525018136) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 1004423672310235144) (lf 680003) (lf 680003)) (lf 16040943819) (lf 3490139)) (node (node (lf 10537361555) (lf 8043681221830785957916) (lf 10537361555) (lf 10537361555)) (node (lf 129207314800843) (lf 14966931530) (lf 129207314800843) (lf 129207314800843)) (lf 136905641205941) (lf 119857706909712)) (node (node (lf 56628540153895) (lf 1135017065582231592) (lf 56628540153895) (lf 56628540153895)) (node (lf 1761367) (lf 7231889365801174908940) (lf 1761367) (lf 1761367)) (lf 115457138689183988937637950) (lf 131948912074796))))))
set_option maxRecDepth 524288 in
private def p22912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbe419182a3197235a401f8041182a313c147862d0d7218a433f8d3303ea09046a18c809ad300f419182a31972123c24680291a9a1adc35c86250c52194433f8d6d1902350c0fa828f1ad135b601e8d6b01ea090460a86cb189e030c1478191024135ae0fb8d331ad30a1462781051911359e246848706920d2c1a28cae9abb08fc6404323864600d46ae8c149acb030c0d181d69ac7017402d82d903ad358618885171abf1ad46acc7450e5d0c8e1918d589abb017402d800d16ae030c0d481d69ab3017c635805d00b600641518cb9091e122c5ab821503ea09f41428c8904f20b540eb4d53854632e42478489042a07cc0fa82431aa30a146ac8c80864700640258061195e19dc30e871d0d0e1a0c02f8c6b095e0bec00682a31972123c2458215040a0a6c1918c8109f6090c2428547191209ec164823101220ebe0638c14864712242478061195e12bc02f8c6b0cee1874341804b042a080c124823c854735441d78323095232a401e848f091a121c5ab8d5d03ee07cc13e8215044231ac5e8805f1a8608341058c8104aa354c627828319120a8c6af8029021a075a6afc4fb05f2123c2458011007e09e460a82c90732024411883111a8b35143434d53891e12340208d529abb0c8c2548ca9007a123c244824704863054640823d047e093c1698c6b191208540fa8283189e356e02286cb835e030a1d7c323095232a401e82f9091e1234244848706920d2c1a883af195e2f44627806106860e7c1d38cb1071635443658c811a8607d41418d59847e0b4c6444d43891e121c10a8d428d9713e404d824306f207cc36584d30c3a1cb428a4323895232a401e82f91aae356418883490645356669b808f002e12a4654803d091e121c35886b90c3a18a4343867f03e60854635820b049e092467c8c809aaf0e2c1cc8cb1014630526aac39f074e32bc257805106610ebe2548ca9094a32dc247848d090e2d5c1a4834b06a232bc5e88061068601041d78d53820200a26a8c67f0c521ae42548ca9007a0be46a88cb107160c526a8c4a9195200f417c84a5196e1234243831306920d2c1a88caf17a20e9c03083429a9f1bac3a08d2d0ad6177c65a4d3d894e32dc247848d0916121c5ab8d3303e607dc6278221042a09f4024810517a231ac13c827700be0a8c10582d5005203740eb4d3b848e00d465c848f09160be41848399095634f469d8d3303ee3224627827d020a09e416482d31902024427d8d4b84621a1c30e86b1062934f61cc82f90cfe18a435c83149a77129465c8247050a07da31ec5a502ae0ab2191c323196202b40518c81182a09041918cb11a961ae4314867f0d6a188c31e80a3182a353c0478d3d017d0c8e6a782f9090e023c01180171a9a1ac435a86b90c3a188c31486cb0e3a1cbc33f8d3b196e129465c8d3709f2145c0fb83790ac60e7c2428343064632ba69dc017001e0d4469d4d4f96ae00dc01d8031182a313c5e88663813e198a6a6c2f90629352e17c80a3182a352601b83149a8f1b2c6a2c74f0d61350e6358d41849e082a69ec0a3182a00dc69e81f29a7f0e9c1a14d3d802e003c03b8d3b810e2f4269bc243048e32040508c1499eb023c69b8c4f1a7630541c9824709f20bf42548cb907da0f9c65a8cb30bbe10646868cf506f534ee69b8c4f09f20bf42538cb7011e2d5c04f80a10cc632045e88243005e08841f683e703e632d46598677071e106430e86cb06f534de27c82fd095232e40478b5316aa00e41478d37182a028464082431a6619dc33d867d0c3a188c312861b0d0e1b2c3978651046234ec1c78cb507be349c659817501f604fa69dc4f905fa0de469cc515073e14e41df4d3789f2023c1238d1e8cc7005c007809d010a18be0b381d68c5b00ec18a413f8242047c00581d9027e067433186650c5e18b43368659039201340b24d3581f60482699c28f03ed34c62d28157082134be0ee81c908f219b43ad870e9a5b105c2118cb31a570bfc2a280fb07a134a606a85170a2a18442f080f10ea61d543214d2787d60f7c65c8cb3051e03ec0fb8d258242348e33e8d218e661942337c1c90df21d543374d1f806a0bf41c98d1f19720a3c0fb86770cf6187431186cb0e3a18f4397837906f6030428b8515073e110429c8cb507be0efc1b08357196632dc6578545095e121268fc2fd07ca0fac6598cb5083206541c8837b01823476365874f0c75346e2d9860c9a33011c18e4d178286163468ac1650b62344e32e87190e99344617a81410b1e0a842d886990eb61d1a687c5cb085d023605080c281170234006808a9a170c146854d0d89f20e3c28b4d0b8a0e02b41c24d098142341e127823c820704ec080c1030202075a67eccfd0d05341623885370761337e0f4829519bd340e2a3826a8d8b1c3436247358eb61cd2680c74f0d9533fe30e86bc99fb1d3c39346d78e721b5a67dc74f0d0d33e627d822e99ef053c0eb47298c4a1baa30fc61f0e5133ce2538cf28d7f187c35f4cf58d961d3c3964cf386020d8418e4cf18a8213ba677c74f0d051a263a2868899db03cc675c7150c8f1ce43234ce982aa05440144ce7829605240144ce58b96060c2174ce381a603c2670c06b041909660f282590471337e082855504ed329e1c98399194d2f6e1a5835117b50c3e17c830e973f00bc01c8035173d33761cc83951869) (q (ReplayFast.packedGroup 6 0x35de1a8831298630e3c60fcc31072a307a6bac6010b7535ce30885e09adb053c2084d6b839605aa6a5c39909f60be404880371a951ae638686b89ac7072c0b74d5d9a46047a329c70d0ca5355e29e860c9aab07a40a58109041a124c13b46eb8dd61b94399874f0cfa1cfc0fa82c50ad1354e35d86558d5a19526a8c4910926176235ec4c50d79353e29082f701a6092a6a1c4630c3211ea6a0c4fb012235bc1178cfb0ced34fe066860c9a770c0c238846f068d34b612d80a701ca0e12693c09b045d1a5e3a786969a3f04441ee429f85ea0a7a188c0310621341e181806501ca0d1a67ac0a3070533860c1818107051cbe3ad868c8333118c23d81990e2f1c442e4c7550cc9171e0a7816e819b17242e384a28193032400780cc8417079410546bd83ca3382343c503070a0e0401085cf09451a0e0e080ee8ca305dc21046358a4214ea314c52103f60932312c0a3070d188e2e783d9085d187638c87168bab05340b743af8b8a05ec16743238baa149c306431788d6117423f42e788da175c30642a380920c7214dc4851a5a145a090c28701f2048209fc4b300ae0cca065c6790ea218d2016c48b091e00b465b84a7094a32a465c803d1a763054151813f1a6607dc6b58c4f04fa0a1414d8045035e322435882790c3a0b241698687190213ec118808f019504fe0168cb7094a129c65482a3027e34ec60a848f091a12245ab82431a6e341c6ae8c8118d608f416c821304a22f4401f8d6303ae339c04142a3805a32dc2538ca9094a34ec60a867f0c521ae4151802d196e19fc31486b905cd0a8e1c58395196232d40da8d57005a32dc2538ca9094a34ec60a82a317a20c5601f80c485cf129c65482f9007a0c52151c02d196e129c65482f9007a12342448313069a1af214dc02d196e129c65484a51a76305417c803d19720a3c6278045035e0c546ab80c4827f00b465b84a7195200f42528cb9091e12240f981f5048634dc6a8402d805a0c8c5e8813f18d6013c2588221005e123c24482431a6e32046a9823d0cee092430e8683040500b61918bd1027e31ac02784b10992088415185bd005e00b46588cb9091e122c0f986770c3a1a0c38e82051a860a6c2a38d6d191209dc13d82e7136a157c4db413f86462f44017802d196234fc640809b0442350468381f30cfa1894328867b0c461cbc33b861d0dca186c27c82a319720c5c18d8cf5027e145c1c983ae827f13e417e8b5316aa177c65a83df07da32cc627854501f6349c68f828f027e05dc1e84d3f86462f440178d41005a32c42478489049e35cc11e4d07891e12241218d371a0e3202204c24904bd00b6016848d0912102417d86bd995e0e9c1c24409805a0c8c5e882a3197212342448409195208841c28d3f182a011c35e81f5051e032c0d78c4e9a7f088412381f30d7b19dc30e86bd1aaa0e9c1a78cae9a7b356433d46cb8dde1d6c32b4409805a0c8c5e8835106261ac430e86bd091a12246aa8384805b0c8c5e880a3182a00b42048ca905f20d44189832317a2028c60a802d015a320412086b90c5219fc316c22103e510261918bd10146305401680ad1902090400b82a319721234243822109f607cc33b867b0c3a188c38e872f06b232d41ef8cb305fe151424284af195e0d5c69f43598bbe0e6c28b4323854632e4247848d0916121c1918017003e023c3168481090615142a38cb31912353c6548d371aea32c405680a31902305401a8d3d0cee1874341868704621b2c1648c6b04f6085414d820500ae32bc1ac83450812101c1574d758646353c6548d73862e33d26b8ccff0d61353e1848d4185461324255430d85f20c32316c32305461324255862d06c633d2696c72d0e9e1c72316c4c9054612ac1918d37197232c40518c15006a18b463586cb0d0e187433b8d3d1ade0a1464446cb864632c40568c8109f634dc0478017091e121c1178249041518b619180a3182a00d40568c8109f6132415184ab1a6e005c2468487096208540f986770c3a1c7424282fb195e0d6469f4323854632e4247848d09120c8c696862d1952010c01486cb189e00e46b68d4118d612c46a986770cfa1874312871d1a9e350e17e84f9090935061518cb90646123c2468d2d0c5a32a402180291ada1b2c62780390912121c6a08d430416320412484fb048607dc33b867d0c3a1894343822f0136353e6a78cb09adb15142a38cb3022232226a0c6cb189e00e41518cb9064634b40fa86770c3a1c74343867d0c4a123c246862d1952010c014848716ae350464084fb048635b465882fd0136121411784af049232bc1078359068a0f5c6984d6d891a12246a7cd4f070d3506191848f090e3502365c2a319720c8c696848f091a18b465480430052041464485471ada1b2a6aec48f0912090c6ae46cb9ade1b2c60a4d6f806a091c0fb4d6d8cfa18943a0856b0bbe0fb465a4d6789f21452696c48f091a0a3c1428c4f1912010408280288c5b18b41518cb9091a12246b686770c3a1b946b3803f00823054627838d072e32c465a8d2d070d359e6b6867f0c521ae433e86250ca200f417c8323091e123401480f51ace313c189811f0692056c0424d6781ea19fc31486b90cee187437282f9054632e40828107191232cc2a383cf06260ffc6b34d6d807a0c8c0fa81f71a8632041208c151ad300fc063462d807a) (ReplayFast.packedGroup 6 0x170c0ba82f3088e184c0ee84630e1e1c4435085c90e460b44167819b033a178404884fb0a8e03e405c85150e5a33ec34b8671045e09ac2c985230ce9275e28f8de48eaf0114062466b8cd61d5a4bac247180522ce55782ef153e2abc4eb8aa7155625d40ee844505ca09745208a8d11662a0c05e817501a637ee0ce8df98cce03ba6fbc5750bd537ce0a682ae952b017c10549d7955e0bbc4ba82e5151a05d45208aab13ae0ee454f88b3152a02f40ed807701e6190c2e48ddb03392abe5578df3153d37d60a181649be7144c52040e98cce03a26f8c177088237be2e084208a2f34f428b4de783ba379a6f6c12f036d37ae0c685d708612aae5558a9f0a222902229c4531b1537a60ee84789bcf347c38b819c9bcb03541d14de381aa35026f0c64701e1375e30c851f1bae14ea6efc175033937760ce871708f1376e21a8d8a9bb3172432c4dd79ba211f26eacd33010d374e22e81b69ba3187439d4dcf8db219026e6c5250499372e25d8d829b0f03c46c0c73d0a7535de0ce80f30ccf191c3334d658e521ada6b0c1d102dd355639187109a93347c6a0cceb01e133b60f180bb19da11e2699c05b00ba075a697c6270cc91a0e341819c8e7b192c39e4d2d807e030c693c0170105344619b84128ca317043284d0981aa03c23b0c6130ebf111c23c475d85a21d6e355871a8eb304442ad82788eab01146b2475388c634ba3a8c2f91ac11d3e0f28d868dd70a2c375419983ba06623a5c3051a591d1615e8d1088ff11ac23f47418732352239cc0311aed1cde17b8d808e6705346aa4719848e3502188c2f906211c3627e8d268ca3119432846ff807234ca343c3050d0d048601d81208d5f079c684424b85ee092a1bec2fd06f90cb617d832c86670bec19942a185ea0a82126c2f704990de617e8378859b0bcc16643cf85fe0f3a197c2fb065d0cc617d8330866b0bec19a43cb85fe0f2a1e6c2ff079910862328420874711a41d146338d5e18ca355c6af0d551a5635786948cbf1abc32f464b8d5e192a0e4c719039119a638c86688dc31c6437046ad8e321bfa324c7190c91197638c865c80171ab400546818d5a1a0231fc6ad0c7d18e635686388c4f1c3431347098e1a1c22315c7390c551c9639c87368dbf1ce436f46918e721a42378c74b0de11b263a586c88e471d543a946f98eaa1be236ac7550da91a8e3aa86a28ceb1d6c33a46318eb618c237bc75b0ded1bbe3ad86ee8db31d6c36c46a18eb61a8234cc75b0d311c8639987408e0f1ccc383417d8e8a05f2382c7450e091b363a286cc8d3f1d4434f46718e9e19c230dc74f0c351b963a786e48bff1d7c2ff471f8eba17fa38ec7610bfd19d63ac85fe890b1c8424246738e3e1212338c71d090919b639284848ccb1c8c24241c98ce60722330c671039118ce33a81c88c6319b40e4417d8cc205f202cc63100b118ae3198058801718ac00546278c4e002a310c6210015186e30d800a88f70774231847b0e221d54332817503361d4c2e185e10e1e1d6c3508287059d0b2e17982ca859f0bcc16742d185e60b4220fc465083d100e2338402880b119c20243a188d20e821d2c46907490dde17e837686f70bf41bd437585fa0dd21e8c2ff07a111e6231847888eb118c23a447788c611da6d8c1e71b6136b62368dac9a1f11b46874d8383ca360a6b6c46f1ad936360f38d8c9a3f078c6a14ce1860a338267ac30519e934662ad8d1e8c4b0c1431243af85e60eba09fc2fb027d0a8e18082a299cb0c0468c462388da188a22cc45919c90ec623883b08473079c11c423d83ce08f211dc1e704750c76180831c885711b42154389860a0e221c1c30507050e061828380841b0794106420983ca0822107c1e5041d08fe0f3823e84b3029412c427383d209ca13bc1e904ed0f7618383dc840f0794103434586060d1220ac46f0829104e2378412882311bc208427b83d209ea13ac1e904e909e60f48278868f0c0c1a3434386060d0a19fc303067d0d061818340870b0c141c24387860a0e1a206c46f0819103e237840e886711b4219442f88da10ba216c46d085910c623684309b570c0c6d54d7f83ce35fa698c46f1a6137260238cf29b8f01046c2813a9b8b12942c34dc382c63706389865b8e96196a6dfc12f02d536f601d83129b7703ec6a94db9894a13b424985868d371d2c34d4db780c6075a6dac56906261ae43a14db381f2354a6d8c251014a08f26d7c6530e8536b60c58d0e9b5701ac262834681c3038406e802886270be41894da9892a00741054da78b3a36960a682ac88ff116c23f4da382ea066a6d0c1dd0e36066c335c6af0cd511f6231847c9b3f12ec2784d9d8a52149c2514d9b829a0aa26ccc7130e931d2c3a44d97897613b26cac05f1b2701040414c3387160e646194d918c0217aa6a9c2f90076047c6a983129b1f0c1c18083f88f0f1f5c3cc80730f0d363618285070945362e235847e9b13005400e80829b0f1cd46c14d858032020a6c1c05f04191cd626184bf0c1918de38686368d1b079425d82088c53034c17a85210c3218a429d87350d193606069824c9aff141c056823e9afb183c2b285e09af714d429884a2846302441184d7986d20eb41a34cd3917225f405b8a4e997f334c666834f197d352e1228d4a99a70d441a68cd2986330540ae8bec983f307c618838b1845))) (q (ReplayFast.packedGroup 6 0x35bc33b8d0104022f720c9c04300922eea07ec049008603f202cc0430092016407ec0fb1775016678480fd0a8a0c6402180490056003402c8bb90126064c33b8bb51add064e24884f705fe1b94338861b079e0ffc1958bb680b33c2402c828709ee151401582ff1ade34946ae86770cfa064c34b86e50ce21c84136826b07a20f3c2b585690b8a051c15e84650bba05942c88e750cad08c6127820a81b3024c1c88edc80b313dc2a282ff01b2016433840d98cee035e12386fe80b3016401580fd0922151418c8043001a0bfc68086e507a20f3c1ff834501ae036430d832b17b2080612386ff1a7219ea06cc09317962f1c5ec828f1a4a0b4c19280b51569035e2328d0105e60ebc2e2817b0d521ab406b861b0126108414781951a49035e0a2832b17b20a3c6928379032603640e44059805613dc2a282ff048a035c02c867081af091433b86fe80b3024467d8231045e0bfc372861b07a20f3c0a280d704020cac1d786a300b103f631582610092010c785850709ee151417f85ff1ade03ec07e86770cfa2bbc5768bb119f619c439082470e3208c42b585690a46170c307858b0e3e1a8c167462b808601242ff80ff01f62eca2ffc02b0092010c78585450a0e35bc33e87210ad215ac30784f705fe19dc33886e507a20f3c23285c1179216462c880910e32186c17b8523028a035c100832b0c5617fa785c28f176b0a2c5da4f0980862f8a69ccd591a713c1e25c83429a4b34946b74bb7868a2eda782cec107953c0e2e5842a9e0308f477fc49104153bf628383869df738640f94d3989f20e4c69c83789df3024c1c980be86f3024c27c83789def12bc1a7805106613bd627d824504613bce257834f09b90de61c983789abb35746b74ef187320c3a20ac5a508293bbe2448487074e0d0c00b83849a5f00f40fb41ff806a00bc5d341fd83fa07fc6974eed81fe15341e84053812a014c00546278136189c3864eeb89f61452774c017018d3af601f8ebc9dcf35346af85149dcb119c1e74ee380223b8600f80c49dbf091c0f9435989f60d6276ec41906f534f669e85149db703042208d0c9db312bc26d4ed783ea380418746658d8a199276ac0b50c353b4e6a2830e841f08ec10782389da3050c66e8ecf9a26058a766c4990b0d3b2e70c84d88a17142c3384ec9807a38ac0fa4ec79c5607ca762ce1909b53b0e24883849c2f385c34e4ec18e521b0a70dce1b03e93afe27485b4841f124400b820e9d7b021475dc01701893ae62a083ba9d6f0e9c685432d895e0cb275ac06106893ace04980c09d6312a4757c04306c60c72756c69d0cba058a755c1110ab609ea754c04306393a9e2aa82749d4b0d3c25780510665348e01c811f1a4607d2751c03d06253a862a680ff079d3a7e0fb8e9d8ad21c8433e4e9b808633ca74cc5470ad13a5e1f78d8a9d2b04d40b64e9380be081a70fc2f30b8619d22acc5591c3d3a462c685ac9c43036c7104e8f8732314a3b0c14f02d51bce21c85c10bc3184c0ee85e10ec11bbe06a86f30dde1b7c38783a50bde39fa065c02f043a0a2c03e80cb03e93a360a186171d170784744c1630cb61c4c23e4e87831a175c2174e858af216e2727c6131c9d3a0e0ba85c3059d3a06309843908f138b60f18e2c9cff078c23e42a18b2a051c1504e7d844e33da73dc447033939e60a1858d08051a9634d86a48cdb1a043364e7791da143c47442d183ba0b42662c2bd198939d63508cf69ce70af40a0858f054139c61f08432882b055c20a4e4b83c2059266ec58d0b5d33160a08e28821f307c1c983991989042e087810b03ad29fe288850d14fd0d5626983549333110c22284371331332e66e8cca9c53185c701c1e11c051a0e03a8e2889eb051c72542d182ea171421d82d11c860672279c4f3090e13d2324c1db0c9219a43414e6d817239b2737c0d51cdb076c735c7611cd333ac0774e67825204cc0144e279c4e03ba6fec1e31bfa03c2732c3d30821398e282823e9cc307743b04e5f82ca397632e869c9cb701040424e598dbe1c5272bc2a90b4209e26b9c263075d35566aa8d729cab04141394e5382ae104a728c14f0825393e23c85e19aaa1782726c1c301e1392e2ca829e9c930214723c019027539166ec81969c13382436e4169829a05a403680f09c8719a4354447b888e11ea720c14f1a2138fe1e98d308c4f189c3454e3d8c3e1aca71dc0411a6600a271ccd33010538de26083449c6b0f141fc4e33829a05b2718c6f10e2538be6758e0e8df31be43884e2d81aa03ba715ce0106250606377870f08f905fe0bf8181005138a60a081649c4f191c33046db8df21b6a712c4d300ee361a6a7c0d30e1e1c5439786471a9e09140774e2386da388629283a29c3f155c3064e1d8a4a092a70dc4dd1c33187c33c4e178c3a11f270ac3d3085e18042084e138d920d52708c1db0b261d82707c0d301dd383630984788c6b1c5439286470e1e1cbc06985210c6a1cdc10d80f099ef05d42e182d0825b11bc67b4125825a04940144e0b844e0b42704c6f10809381e09781709c0b078c03a8e0388fa37040b24e018d021aea6ffc07501e637f6675847c9bcf1cbc3204de58b8a0db42104c0399d20aba557c0db07491cf639e80ee9557175c2194aa783ba02dc68f8de7153f1c540e08a8d8c8e03ba541c321148316540a384048b27) (q (ReplayFast.packedGroup 6 0x46e258860919fa136a07bcbe117b62f5a04cc5650c1e035423481df0b5e1d343a3865d0dc2072470f867502c605941d180f70132170408c811b00de05f43104db7831a060c1784daf85aa09e26c2c1e10b1e050430b847d0e26357632d869b0e920a7c0b182870b5d356630785650b5d354e30b8d3b83c211f269cc00d1d752f2e16189a08d8b06a4061431187160c42342c045179504fe34286c5027d0eb61d6806b06851b7670986dc9a6b0b6411f4d25857a0b144d14d199486143451c4d0d82323a22681c9a3136a0af44694cf9836a03225e5c1af1dc204ea100c20108f92f1e2c785b097730d7c0308f06976f0d9c0454b9d9b3211f25c5c9b31412144c5154b838286380a5bdc061068503f607e830e81f303e46814b75802e08f25b6c0351a492d8e0ef8dfe864b0e2c1924b5b83ba39ea341c1df0d052c6e0ee8b1a899b10ec2664b51806a3b7a569c03915a52d3606d8e2282f705ec6f24741848a2d32316c02f0c5907fe01e81fe85f30be43a0473985f21ce222cc46d08b12d360488cf8968716947294b3d896a12dc3064231897608c214fc58f053d2ce61c5830c966f060c2174b3180f20ae4725434180d20d02596c1cb036d019603281d696531cd4106814b1b6d2c862ac8278963f079418184c501992c6e21d8478962314bc251499181aa147c1d247018156109c1c346ff807a2f1a355c0a1047d18ee30185ea8acf10dc68f44d78b0216f2266c177071110660ee819a871307740ce432981aa37e46ef41818c2e33720b5c61703c2060473c40c1869636f2047c56705f6073c236847109920e241f2816b16162e1c06c803302260fac0db8b91032a133420c8b7f176e0e0c59e808f048a0e6c060898713060ca431d441988320e444c344cd88d611bc2368985132210dc4c9416b87120f945c383f1164a0fac5c884a90d562dfc20c81d308da0e3c757816b15f62c4449243898ace0bec1bd846d08e213242668b6709ae036459283e90dfe2c2c5c38b47007a15341c486710d620c3c1c58cf516fd0e2627b84f907122dfa37fc4c909ae2c942b384cd01b22d9c6948b0b16ae1aac01e821f16fe0e2c18786bb0d0207cc12182d31679135e26b8b670ace133437f8b4701f21c0237fc4d716ce159c2668bb1170e03ec37f8d528e3f154c1ee44d796ce159c266803b06261acc30f871f06f6135c26d82c516ad2c460ae8b5695ff15542c34ad3851207d255ac03f00be020a3a8c2d305e11c061418d528dff0a245ab467b807e021a336c22103e915a608280450ad10e26236847101460e222b1c0a1018d13361a58b66879309dc16f437b896212bc2b340d9964a0dec27d80d9048e00d45ca846b08da11c45dc83830702005c24884891a7613343368edf043e08541e485628cdb13ec23584710cf635642b1c6ff0a29133627d803507360e6426683f107da3abc5ce870117162bfc2a282ff0cda18b2266c03516b62c445b182fb099a19dc76f821f1699133627d8cfb0ce23bd42a6854505922d0c6948b6c879302443968cfb045e09241058b2c86f703645db8b3c85fb041409d40d981b22c941238ab515a60fb427c8035172a0f8c17e862d06f50bf617e86770cfe1ae45e58b6316da2c442a2867086f70e4c27c809305fa00d45ca84351dbe35bc10f8b4d07920c9435886bb0d6a134c2668d010ce218fc6ac875106f20dec77c80c10b82158c68c4ad381b20fbc5924ab5806a0fbc1f18b7b170615145ca8b51043e16ac1458e9d03e51826258804f0436080a1e4c46b08e20c4c083c3490779036659280d91722041c5bf83c907ce18242da839108da2e1c20c8ad2879303645ca8ab517310ca61e483290c352c5606a8dfc962311bc23884b1095e2cc46d58b5a820f041c5b34aed842a1372083c0d917222e545cc8107156b16ac5ab456788de11c459b8dab16e1041e5cc803715da1adc390810707e5150e0828278820f11bc236810707ba150c2ef85668e0311bc23884b1095e2ce46d58b7481b302c40e78ab516522c7c0db8093072213e406c8b2107ca2c6c01b8d4d0d621aec35a8d010c7e356438040d989f20bf420c80d90d9e340439486b10e5a3bb43a08b15163612a469a8b11048e34342ed82d305260bc269ac5550c12091468685db052616ec2c34d298aaa041414a8278956b0fc45b38ab5172134660ed8d28956b0be43a086b51ab21aec31f86b11a020e6401b8b7f012613e4380c37b048e024c76d46fb80223612355c46d08e233d22b4c1af027509b62a28ab51a6909ae1b183bc840336642d8405580aa186a029c5470caa0be4143812101f215ac2b481d902ee0804136826b0882107c0a086fb0e021a6c35586331ce6014c67b4bdd828607843098dc308f12f6654d896d08762a625e5c38d1a992f1e6a68e011a5d0d661228358977311bc236847107060e0400f849907b92ede2368471015a141c1c44bb58aaa09e25d9c5ef08f12ec6237846d0a952bb61cb8d4c956b36bc2b5471f88d611c437fc539078118ae06d8e1c8bff11ac23883bc836306c406445dd8c32347c2c8cdd10a75162e1a8834f16ce2dc41a0833f001a121c18e454b860e3462291c06106810c9627c8ee68403152c2e1826c8327110c2d78d9908f103f671e84da80b3016478480fd03260a3c2a283190086003c6b786770dca0f4420b8387051e) (ReplayFast.packedGroup 6 0xdf2381c3750e06112a7dac0a31ad1113633f87090899356e0518d5a9f67028c0634d659aca0c327d8c28f0b3d0dde234846506ed3ebe1898d651f5b151423284670795112e232846308953eae23284670a8a3eac6a6444b8bbe112a7d5cd6507953ea63948fa49d833b047d2437588d2119427c8374865b11a4233832c95a7087c569437781260dda7d3c19508993e96232846701f60f327d1c3770e0734043814fa180a20cba035c3a706ae01aa7cfc6c719fe1a04393862d0a223b62718ce3d1c621012691c0db1a453bf62ce860c898b02b477e406b80d61312615c4e509c2128a614c0130042031a5d6cc2118520d2c61b474d987630ac1a7834b175a1d346114ef981763be2262c4c506853e7603c807710d9398e16d8e629f37124424484f09f33156413a4f97897608327cac5510a9e18327c9c1db016e06726e6c0db1b992d5e5ab81d68e6f14940fd87369f2316642cb84a29f1f16342d84f8d8b3616d27c5c4e90b7539160a18e44819b138c0664f898c3239fa066c4e701993e1e2cd814f1ca2171c0b680411f0b0d747ba4f838c2a39fc38987150e921c942d685f90a753e062cd84129eff13043064f7d967a13aa7bdc4cf13a93de60f2825a9eef35fc12d471f87fa1c7c1fa4d238a4a3884691824c9eeb01840434f738a060e027a8c6151ea12afe0ab8b431a62072455f4f7189ca13840664e758c563884691c6e10d25023e0478b94824703ec691411d8246000c08e4e1389720d7c2774aaf857a39d2336c525155d167e017866c87ab167c1ea4d798b4a384a0e4c4c50391064e30781928b8317046bc4f559eaa38f27b7ccb7042a31aa7b6c21f042231e27b5c61708f137060f08dc0997731b410a8cba97ff091c1218bfe8113004c00d80889ecb017c7b246b58e0a1ad276bc03d1dad12fe25f82089cbb05040b18e5d09e931fe27c84fb18fd2e8e1238ba29b8707846e14f69974a0d446084f6780f205925d4cba906962eba7b0c21317f138ae10e821318e134be5d08215175d2f56697803d1c552f0e6378bd5043e08445e14bd59ec22f52637c21d0442084c6374f65897e082a7b1c4bf04ae082a7b0c215177d3d7e1218c5e8ad7151c2b54f5d8a8a15aa6ecc1dd1bb13d6e5e8821318d52e8e1218ba292eb090c4ba4f5999ce05ba6dac03b1b69145e12385169eaf090c5e24f558c32164278dc2bd1e351a9e35386910c553d4e113862a9ea338f42678590883305dc21d8418985b0d346164f4f8af616da2e0c30306020da220fc5c102ee110420f475b9cc21d6c67b41818c2e2e740c04f4d839607440578ce6853f0a7c0df82ce9e9711542f54c1f83c63d2a087cc1f0736043a7a5c0b9088a377204cc2c30b1a050c04c420580ae08123afc60f0ebd3d2608981629e8f113c6c542018c2e16341004f4582260a6219ac057066938160f186089bff185c03a8e05038637fa7a1cc29069e30da6fbc6031bed3d066578cb7069632a279fcc19073232b279ec4bd068d3cee2aa827687af0f5c2084f3985863c3a547ca97152210e45474ab1828605045584d799af212f41b44f378d420b2a79ac44908822b3a31dc5830c753cce27f8384813f027c04e81d69e63043416a82729e5f140411e4f2d84c613d2795c0a903ad390e72182ca9e5316ac5f04f2786a22eaa6becd7d0cad3c9600b83428cd7170422081770cd53c8e2218439153117d62b286170be93c86280823a9e3f143c2888aa09e1711140cc4d5d8282163c6ae42b18c0e055c7858415060635ec0f281e905613c2e29885350c0e0c1c7858d7b03ca0ac275fc6071d7d0eb625e83ac9e3b12d42774d7d82ee18c2335c19b0cd635f278dc1410b1e3b3a365c6cb1cf13c6615682ab02aa082a78bc6130232111c6de4f0f8c1e3c3a78ac1cb1a1d3c3e0ee8f0e9e2710e47274f1183ca07a41554dbd83b211e438987110cb617246de81629e1f111c2b285f58bea11e2588c533162137066e0816098af314c62b834d17753c366548399182934360a081e1056a343272cce5907413c2e0f483070ab6128a784c78f0f22128a747c803100a128a3fdc7f90ff6128a6b6c4cf09aa26ca1eac3d51ad92fb67478bec9d3b0f5469844758c2611d2391c183036d11d622184748beb1c4c38887490e4616bc2fa8d7c9bb33a7423b46db873630820bdc17b0db62d32598c14116610e9606d814707490b362e182cc874b0c842ca83a482bf37640af4ecf9d9e16ba783c61708f93be605c89589ddb007c00c80e69b87370c23b4ee182ae0ac276fc14708053b7630385b49b43368423c4edb83c2077c4474ebb8c2e28a274ec71707113a2608c81629c130b941768278874b38241d24e7b817a11147294e7582820a7a729c1dd1bbd32fe30b8cbe9c2f046470b4e458b1a101265fc1e1197d38f630c847c9c47186423a4e1783b239140b14cbf9c2e39ca07bccbf01ed329e08081589827329c608838b18250cd625983349c3b0e2c6a64d1382ca344c2d74e1382ae0aba700c7490b5937fe0f1847d19d603aa6d7c10d1b5d37e661b8399199937966db843083430b4c14c419f833e06e40d04dd187c234c26dec1bf033511ee309847a99fb0b8411f4bdb80ce0832362c09f0d892afe3ac82b08e9b010c042462191ba04644a046098c2e080226dc50f0a222afa0e4c06b041505f628785111419)))) (q (q (ReplayFast.packedGroup 6 0x32241428cb88edb0e2c1cc8c2e86071db42468301092a0c0c3e68cf101ed1f363b687cd0fae2f443ef821f17c11f7e3b6848d092a33c23ebc76d0fae1f342468495044233c465b47d7843a1f323ddc813150620fa3c2c6010b711db6181830106d213242a087bb06521f7c3f7848d0936200424f80230602125400a8305018e1db408785910f0a1fec22d880889670ca412f4205896608123ddc7bb12ea008c24d832904791eee0118015018d1ed621b817a8daf115436b47a983c603ba3cec1e31cd211e22c9c2bf05861f5a194c593065209743ce845d1e091e763da87a90f4607ac3ce47b584ba1ed23c2c50f0f091ed617682eb0f6a1eea41cc61501aa147c2688d868f6b1ed428787a2906709741e043298b262124194880904ba20043c2c50d0fdd0ca612e8785016e076c21a8a83060a0c1c194884f01aa03bc32185c91f26377c0bb88331556216a194c785016e076c21a8a831ec239bc2878853065220e27b0c50f0fb539be17081eb0a1e2092424c8490b252ece1108f609093097422d8f048ccf199c266478584ba1e143b685110ef5164e2c98a8304ba0c5c1e04593804600540618592908b02dc73746d7860a0c1c781459395060c04182810f04ba21143f7850f109211fc1e0447b9cc211ec2c946d38da61b5c36c871517660e8a7b1c7150c8e38b2783c14f081d3c161e08a838a6e3c12377c3210dde2a0a782c303060a03941d847738ee601cc3e24d0f9c5a379c3154d0581ca34121d7cbb50eb2043468742818b3a0ab415581d302aa3d8c306419b82ea077430b8b1b0e261c3c38887490d4217241d7819b05020a1c66e4ef9829e05b2777c4c10b4a3ad236ec6dd0cd937760ba8445017a3772770c62f036d3b560ee843b1b413b36260859b1d693b1e0a082bd1c953b0e2ce8e849ca7328c4744e2789123b32088c1111a610f5e2cd83d69ab3181c2dd45778ade15dc2514cf3807a3b1a651ca290586275205fc093017d327e0a7859b0821327625d8c94993700b42768cb686ab38f438986c906a9325e0f18f06992b05345ed489991323254442807910d5325603b807511a522664d3889900e623d2641c5a51dc11a966418c1a89eb098c6b986a509e9324e7de8daa99233c147524c659df22262212c503084a0e1a272c4e51f212db605685070479142e12d825e882f029c1d58382865710947b9431b8a8213ca02cc399191a0164625839b07da328207aceef074e0c74006800f1d860d0a02cc0f500b20d5c64840598726016400780f5063a325c7778c9081eb0c6c07a83df05f60164007828f01ae19dc33e86e50e422db463280fb0a8a105c285832b079d31966798c9e96db0bec2578c9d0a1715142858f5c863703d41f58ca480d7005c007808680b30e6c18d8c9d18ca0164028839b19420fac5b6405980b20e6c1c98c9300d63192649c4890922324c1ab831d001a0d0c1d38c969927324c1f58c9498cb01642448c6480b3016407a83df193932662a083c281eb0e6c65040598736328407a805918cb3abc5e6405999460fac07a831d00b232641c9806b1936389c64a406b8726105c0278c65192e01ac6484c9980a22db620b8ca481eb12a4652839b01ea327418dc3df194103d6180831b091e03d4014804b082f03ec17f8033051e035c5b68ed50ced03d625483930736326464b80f5070e105c65280d70cee1b946ac8c9c99330f7c1ed83871931328e1c98ca306920d5c6488c9704420e147cf839f1ded328e1b08ca2859705d438787110d421724729824505953f2e2bc85ea9dff124c24584f084f7156413d425584aa082a0ddc40b068d03ce1278eff0d5d03b607681bb01e51be621b836d08f21be42104fc9842e086c2d84f19847208ec00f8f1896eb0824103849116e9320e1228c829e5708e40528f2a9f8f16742dd45918a4218642c88f889a9f353c7c44f198922126413c8f189f8b3f1445982c513953f1615f82c314153f0e3038f65055d329e65381d695d3143c5684a7f94fe29ec2898ae89f83124424484ec9f7f125c24784ec9ef3079c7bc4fbd9a621af2779cb43039235e275cc59d1be534f669e8b509c4f0e9c1c240918122186a083c46b08e2041a70cc0a11ad135f623584711d7135662a283d08e8f09741df4683844218b470c8ef28be723a44a5811913a90a7e15b82630b1e170c14f87471ab10a7e34c86a1053d178622385e0874b17cc50683a51416185c23f8a06874b1a0c503861907491a0e2f9847f141917ce307861114160e9650485f3141a184c5038fbf074a27722f9c5f30be204f423f8a07111a0b94177825d03c627ac4d48943137a05d405b80d31c4d15ee2cd840c874b17bc30786111416282412e83b9076e26f44f8857b14020e94501457b8b361a0c7de85b9141215ec3088a0c8d0722346c5868301aa28041db8a090c22116c50646839f0e22346c5845b141a184450483b913e2237c0ef85f30be204f44e582b5062e3d1c34189431afa28127dfc59d1f7b15042dd4fbb8afa15c42514ddd83ba37720c3c18b030d2cde2e784a306fe10c22fdc4d50bf5154e2a88553166d3ee625c8eb49a23166c6884187830e00a27dbc1cd08652aae0c68aaa8b9f173c2e984a29a2b0f4c56745fb80f20b142fd81bd038a17c468a4fb1849e0722563c3d3158d13f63408fb0813711a4232809b09fa) (q (ReplayFast.packedGroup 6 0x56c1628083045a13a4401460f8eea00940fd876303d2006c0f2801305d61f943b5879f1906099c13481db0fe61e3c041880300e608b430784c91a2d1eae3ba802503f61d8c0f481e50fca1ff4641826704d20bac3f9878f10063efc3cf81d9058a18542688c6f1a2d1e96247849719e1022601281fb0ec6123c24b87ab004a07ec3b187a503ca02245e147ab89e21e9e13487e48f4b099c3f24775804a07ec3b181e90036079400987e51b36025c3c78da901063d6a3b1c7630f4a009401081e700260b84175826701861e9c0fd8775104e1eac11380b704222ff23d3c02100261d8c17580c303ca079c3d1c243048e2fc23b1c7a5004a09240f4802103ca079c0098d9b04be1ec40fd87630f460b8c06181eb0ee21e9c05b824317e11e8e0f588208ec700940fd801b03ca079c00982c9044e07ac3b18c5f0f460aec04384e911651ec60f5881e8ec700940f281e703f607ac3b18c61043e317a3d2c01b0026020c3d1c1e503ce090c3d18213043a3d7a3d1c1e503ce2f141088bbc8f33180416f479589d21e4e2cd85ba8f232fcc10a8c188ca310f4328478d8b963d2a3c3c03d03e506ee26081ba8f07028473140f586ae03d2070c01504920094070405388ca014a3bdc1dd1b411de615b8d5c832707840c9475f83b21d7a3b9c2c31b091dbe1218bc88ec7009441082270fc1016602c8c0c8ebb0db473a475781721faa204c409004919a614285471d3d196605d87ae8557196422382aa8cb31ec421c87b28557110442b429d8306115c6f6426983d2079404b426783d207946cd42459eda3dba116c1e5178508ae0a78f80831b15e42de415f8c32147c6c08e2c804b00940af818d106506760f38ba2831b00940c6825d033907f65d98d2e83db2fcc1098ba4833b11fc0ce87fd0a26219a0cec5110a1a201a0c6c18d185220ec3bc801b03ce004c04387cf0fd601dc5d1418d831a067423f8846833b143c3f5418d8772210a0afc0e50a6e3de2012c7dd0f8207b43c98025101a05040ce818d101e079415c81fd03d6202c17682eb103a1e942c087571c56044c122815e83fb00940fe880c804b07b43c981e903ca320c40a8143031a203c01281e70026025c15588190b1208ac40e82ef05da1e9409d880b0fba05d408c82c31c2e0904621422b83da1e4c40c81430c1e07b43c9819d0ede1f040ef8073058a344a0f6c1e903ca07b46cd880c83db06740c6880f00420794009822b0cb2202c17682eb103a1e943ee822d1d061dbc06180b70f8207b414e858117f508b60c6880f0cb2202c17587a502ea0bb440e87dd0d5219a43b780b71f262d6c21a875c84571f040fec819057607b60c6880f0ec607a401081e503ce004c3ee876f03d6202c17587a5018602dc5f98bfd181608b4115826904ce07b40fe419d8ee6067417587a4833b067440e82ed0ee7202c32cc7dd03d61f020cec19103d2006c01081e50026067432c8793012e20343ee87c10ede030c04182b9016e01cc5d2475d9b16205a3abc1e903ca025c14c880d10160ad41318119188919662ed855d031a064417881e90cb106762ae81e910321594405819d0f26196609a8298833b0674122c449102106763e081d91032063440781e903ca0b143ee819d048a203464188150532050c7a44245831a203c40c82c503d205043ab8f4502bd06760ba86570cb21a842e48cf7048a06720afc1d902be368a3abc0730edd063617287dd103a144c4084027831a009a36bc53104b51a96728814f0b8e05b40208f748b6b00542bc8601019a16d22ebc0a30ead17167778df28b2714b47e144b389622bb224fc599098d12560218086860b03143ab803f0ec10c0e230871e86031154218402783d2079c2eb82de80470f4c64f401d8486320200ac01d004e125410680150fbe0c0c1b384b31edd00560118301002a0c14063849e804f204c01387ef1d7112ce00e80150966021c18144b38966009c274801d00460c0424a8015060a3e2c2ce820d018e3db424fc76d0fa1126e2ce82ae87f730cc6638393184d0ca60f18c97017638ba013c3fb004e1b5c42e847f10c60ca440d82ef100a0b943db883503ba05dc21d85c5044e1d7423b448d83c6378c64b43fb804e0fec23f84b30dae21643ef87830046005418283b50fae2134420836d0176031c61743fb860601b40118301002a0c14063876d0ef61eec0f18d41192d066e21d819a804f009c4048027150620940f587da860f078c6a740279506216c24f848d0b0e009c24d8301092a00541838d8f02760fec2c987e30f223a3c3d18f3903b204643fd866b089e1fda2c9cd8f0046126c194823d10b6123400a8a83093e161c0618d890f1a164c35287871745164e73485930f891a9635285650ee62e8a3c6c7990f2a1e3416085650d4939a66d4879905821e526d4c2bf058a22ca6c7c49f091a2a0c2c38301060e0fe40d983f290b7008c24d8329047a216c541849f091a161c0978d8e955707743354a8385d6008c24d8329047a216e3eb830300460c544ba4853839605b2427c3ef0b7919b6190866c8f77035406987ba8ca30db432848498b3a16e241fc2471829204e6c4830290030d9c27747ef865236a204bc59d0555015604b8054858f0bd416340e9833e076c07447df8606007400a80868faf0c0c0118d6906020c143f7876d8eda330c1c98c208f9b) (ReplayFast.packedGroup 6 0x68c081408f800201941a1405393321812000c10704d6000430581d503a6073c2ff835d06ce2dc45ca837b00a62e1c06c8dbb01821ac43598cef0c3e194c0478b570432137415e820481b30bdc5c88b2501b206c458540538bfe00041b38b9506ba2dc4575826b00da182c17b8b9108d611bc23683c507c20f8c5d88b99164a2d1c01d80c1050e151c35886bb0d6e36d434b86550e4216ac02980f9024233140a081d915b61b2c0b2465384d6044c1848e34850f09ac17b8b9107c22ec45cc8287168d162e0fd8d2288e30d9c2dd426b96ce0004235847104d5122e170823a88830d2418d40cb8926122c277400195f61da4351821d005e182c17b8b911732162c76481f516ce19fc1f6865308822c9400080ca8ed30bdc5c8858b07d61a8c10e860b1d922d9a379c3510de5162e57d846f08e20d243b4858b17291da61a48d7c8ecf05dc76a4765891613b238ec02f1c351bce1108ec88d4f23f43b98a468c17182c351c1cf03aa074c5ab461d801a391a305c60b0c3a0bdc1f78b908c3b0a2c5cc4569852215a2143c2871b6511060ea81d3039e1102305c289164915ce020813a8ad712ec2774563850a15aa250c4cf09a62532220cb5715f6057459242f788820bdc23584a10ac61872220c2f708d612842b18a9b05d611022b1c2f708d612843058a6085ef15cc175856305de0bda2b1c2ef094211b42b181eb0ccd1a3e12e896a8cdf00fc77480868ccf283421c8a048ae7199c250844112b60bb42b981eb1285199e23684a10876297c0c8857f05da15cc0f58a048cb3050c745418183c20b0c0c0461d85da2a6a305c1eb140d1106250846b08da181456b8acf08822622302c57f131e10e44c3457f8876111c56a42f7894211ac23682f7154115ce250846b08da2f622b1ca5f0872299a250c46d08e212841c0838f16fd14ce0068ee88943182c30284a10a1214cc0238395071e2d7a023c0470ac514ce1cd838f16091286236847119ea0e6c585449d8c0e14cc2978497860216e2247c17708ca035433786508813165476f4389807e38e2180c57f0ae608b2071c0df01c61e3a17bcf23153610f4551424b849617dc70542ab816e39aa0cecc1b050a302a044c28f1889009e2cd85b88037102404487bd004e006c24781e7002615041da87cf063a30a404387c917fe06741a88df8837337b4097885282e7186429d409987a6103a013c2f7037202643b4802502e61fe441887b3016e009c17281db1c1e215c432864302ee0aac134c5c91f2505ce04c82f7037205cc3cf87ad05ca1ee428987ae82e7078c0128269092e02dc70786410c86191c36c85c90e2a398424e882d106e20bc710836b02e6111441541738b960e240b98300893b009c172885e892f1f9c01387f484d305dc24b87e705ca0b8440382690fc1125e0f18025016e199c70742f7837202643b487670f021ddc013877f02ee0b9417087890ee209a630986f3051e3b520dcc1b904d10b3611386a71cf909a604c8769004a1d9c3be87810ed607740ba82270c561a4c347861d0d46382c2f6847c837302643b480250372212c3fc87b3044e076c05b862b1bce383a0dcc099037202243e941b98372099e04487bc837300941138d0f016e196204cc769004a0b8c17780990f12201c41b885110ca089c68780bb108d026617582e30ed2009417b81e903ca06e424b884b0eca1fe441888230a4a089c315868f0d460b3413188291906099c13488550f2e0264430449785c6125c04487c6892f125c3f885131079125e2e1861308c6009417b81e903ca14943ec86930e3a18ac11384970fe6320c3f287370f79125e250848f093a125c2c685950f4e3a3a3ecc6130c3a39fa0dcc0250efa1e043b587770c26170c113862b0d261a3c30e86a31c1606e423e4769862e1f64012876901a602243cd87d30f7a076c05b80ef0c821cbc315822705ca1f1a3b4c0890ed11f6604487bd01121f6428987ce80cb01a403247fd89ce138c11647fb8c3237a23fbc0b90c911fbe3ab81b68fd7038c01447e3887227da3efc3d31cca115478a466583c6352208fc047018d00060008007023d0cc6332833087a303ec1e8413f827e08122bbc4bb100112f625e8f7e802b00542bb44e5802a13923eec0151f751f6e00a8b368b9f00542e74187802a061a0bfc01502fd033600a80cc8faf00547b847d1802a3e423e2c01518051f0600a8c2a8f7700547ac47b7802a3d323d8c0151621049600a81248f1f00547334775802a35ea3abc0151c751a4600a8d9c8cc3005469f460f802a33a2251c01519cd00a600a8028845b005425140c3802a346c2828fba811302243b1801b03ca004c116876b0186200c330878f01060ae430740c38ec61dac3ba82eb0f3e008400980c3045a02240f282bb0eae2fca330c7630ed61dd4012824905d61e7c0ed82e10fce05d4176880701a6097c11682f70f621fcc23381470c62198438786910e6e1fc41db8e610ff11ec62cd8ef9052e16e23d5c59b0b0216e23bac22d0ec61f84159808903d20794631828304c60a1461e87e718e2009c17182e50fea1e7c40383ef088231b2116c76303ca1f94044801b002608b4133826910060b143b580830c1f01cc5df40898ec61dd404482ed100d022601281fb0ec6183c044822d8942123c24e84970fca099c78440898f5602243b1801b0026))) (q (ReplayFast.packedGroup 6 0x16f42f58beb17f6087442e8243048e2f245d5824f046200340464bfb93a6221c4ec89c911ae184c5b1c24716c52fae3c285eb103a2ef40f582890f0a20745de85b908de166c5f58bf191ba0ad44ed4beb902e2f3c5f4c8ed17bb144c46f4bcf856a01d44f489e313c2184c0a187c6977b11bc5de8bcb97960afc15988f29797234c15a89a2978b2efc15a8e76977f279428789e8977b23c44d08b8b857228d2542ca8512160ae44e4417d82fa2e2a5dcc52f147d24566d482c112292ece2a085bc9763091c61b436586ca0fe2483c92f1b9a241a5d4c4911b061b5a0d6c1ad020506a60d481029037181c40d49099166242445989c5057a235a5d3cd25057229225d1c5e306f52e667e288de8fc30a243f04909858a24225cac9c9058623725c8c9a714ae134452a47e18fc20e4c1cc8c50970f13fc1c04b7f9e760436086810902052a4e4598b7f139213445494b7f89aa3dea48ac2b312292dc66d482b513cd1f3e4da8bcb11a513fe27f87ce96cf17340834b5f9df612ca5adc46f1001242615d8908967b00f459e41a1834235fa5abcf33084a041a2d1c5a315292d1e248848909dd2cf601a803917d11d962498764933b34141e044a18942267426a894a8ed335440eb471d87fa0fe422783dc8aff088438e405585f60152297cf1f1a310f5e222857e86bf14bc3b441bb86be3ee20a9c15307ad01a603481ba966f130c0834b299b52328a55fc2471a79086e2d28abe8237086c08d4b25801e349a410c01b104102a605280a908d91d6e3ad8a0696430ad44ee481583b22052369c6d30739183e1568f110c1d20ae41581e5055110ce21983df08612c461c0838309222c2e00b820a8f8b3c443e24b058fca0e6c1c98cd495f733cc6544aed80f22f423adc75b1419125e27084e5092d0f2602988508313007c0c483c8853f272c50689dd13d60a7c5054aeb93c6289c4e98a25053e27b2410c691104108ae115814f177205ba561c8d3136a26c465f89a2950732dc657802d1e820d3c4ccceaf17a1251e055838290ff019c10541318b96041a093c131024e00a2433c44f070121963b88daf1b35218e2aa869090c332dc1108bd090bb08741088bc08c7718ec42e485f83ae082242ecdf70d21059624884990b4e0592293c5290a4d216e634821b179d21660e580af0c1d215e21b8445128d2136221884c90ab3b2c0fa478984d61e22428ca1b087e2522426c44912911ed64e589c7139a274c4dc87b513a10856634821519590406080810b07f103f601e84b101f9207e1218247180d03f610a80fc8f77207c3dd47638ec61f22425c4a3005204040b648479066210e10e8ba29083091c3f2483d907a084c1238bf2907b091c5d2483b89520c7241bc23902b2182a41ac9d911da0b0c5164833848e090c5fe482f829e169a047c813097a20bc16c808e9063091c3fc44b7896e169a417c23b04721244792482d9d9a0ec2415c7d9055920a63ec8da4904f07440b64825815234d2355c89300ea27f213ac2d304ea126435548239afe10ca410c5090459207e02281708bff12942f285fe833f028c1d8415d8e2e067a091c15d0245207630385b88223044431e47f5820e05943fa45d18ba20b7a40dc60110351ece3d9860a90271414409481b8a121f62046c08d01420b8c11c46c5807e1b141c44819900e11ba293c5270fba3afa40bc889056a21a20acc01702b1205608c866a90270b6c11d481182823ab2407cc370b5630e2406c0b712e50d1600083449017019c10348098bce041a403c60105ae0ab23fcc7f917520d4461648058b3a3d3a401c44717b91d6e4a1875b13d520060eb820c8ff33074612834f174d1fd62e8822c8fe7111c4b647f19e862eaa3f7c4bd1a0d1f9e11f84910f711f966188baa8fc32fa41c58bea8fb3168c2d0822c8fa70924012823305b2128c0814187830e10c229ac249004a14d429887dd1db91f3e28181068f8f370469d47b98932169a0acc01f02b11ece16c8102881701a420547ad817a02ec43f47a7986e3c9c61047979ed230622dbc6010b6d1e260ac8102893704140144151976a09d40a8849a8f03128c0b644eb87ca103a24dc49b055e12dc27540bf806a02fa07cc7dd01f1029e05580a708d91dfe17b82768bb3090c1238c008a7b14f478e4429885217623bec5cb031d1dde1418289191106160c481850051102e2058e368eab0114062c167013e1d5406281a304d51dc60a6810286ab078403c83548ed7049c09880e08ed30dfc2e98fb707611d5e16987588eab006c04f8045024a03123a7c4511b151cd6070825a8d97093c5b6406780ce018c08146a38152040a34bc59d0b6d170e2e185e089b7136c52a8a4f0a1a2962331c28f17a9136e26d8abd0a262b0a032c3850706140c217400180020192330c0011c710e260008388897b000425e465580021fba061c0010185194e0008f988c5f0004770460d8002329a305c0011e5509ee000827a8c0b000459045ff80023df204fc001013d15660008f948a8f00046ea446f80023bf2236c0010c5d11ae0008b2886f7000459e43238002355a17bc0010ab1042e000810a850f00043ab426b800234ca102c0010ea9075e000873483ab00043a741d3800219820e7c0011a350596000832282430004331410180020402083c0010c19040e00081d681f31f442dc40d98002) (q (ReplayFast.packedGroup 6 0x301c046c4e10b7a178404680970a82275204bc511139502362f084e10b7a20743c28097011a01ec21a82890cba1e2c473810708de16242cd88d911c6051c16584e510d2078c377847711c21c4c38787110de21a842e4840508060c7c1e2835f11ca35cc20c88db05c62322165c8d911d2388c5e282e505de236c464826305951976270808d012e17845ca881d0f0a01d423788168bc313842de8097011a07ac2f085410bc72444288890c8bc301e42a0885d168e091c1218bab0d5e2f22270c097011a01ec21a815109c2274c46b81e10bc2221c03a847704ba1c544dc864719c5178646b874d110d138604680971932054403d843509c2239c7e385bb11b2166c471886903c611dc38986f114820c7c1f580f689c317a45e74097811a13847e3859d012e16e2270ca8517e20acc15f8912812f023403d855d094a025c3e489c911ba27e415a81e113b62d8c27088630bc61f8a04bc55d011a01ec21a8beb012e006c4858a851522218c0f085bf0bc6393c54b42039ba2276a04bc08d00f6006c2ae843505660afc489891b10de025c0f188630b7e178c7278920811b023460d808d04062f442f088d704cb01d4443420397a207ac7ce408d805a16a43b1808d13921f2c46e89f903c217842de8d59196e080c7e385bb096612c44ed87d10e4e13dc13245e1805a14f460c878505d332e43e6846f051e0bdc13b8105189d02365e881eb121601cc454407b80f602340f6c7cf184d023603d808d03da0ba42f08621075a097432e89b91166274c46b888706523f1232ec08d00f607b42f082e90c4218de1d6825d0c6e23ac473886911aa0ca446f46378d560a2413f8bbb179a1a140828bb505a625d21d6c55d075a22cc4e988d71526275430b81e11a763d4438985f91c010eb62ae86370cba0b0c5948b710b4a35e45a181110c7a0eb45da850f16ce20d231bc6370cbb23ac47388e9099e3e0c434463785862ca45128a170c32050c287883505de253408c86ab0f8d18865e18beb04ba072407b84a90a7e33942ac89750b0e17941728107041e0a9c30545e185d207b460d42e980f60ba413ac2751b52247c160890a85d3023403d8cb5180e0ba2183c8dd03c227f430b89c9005a157476886210eee0bbc57f42e9939227f4016855d060e27d44fc89c913fa17844ed8e3f022218f44fb8aff176a10ec17489408bc323743b989f8860f23740c089f8854334c435e840d081e130c5ed41ed863601ee2f08c1d00f6269c430808d183a01ec52987e90bc212940f684e111322f4c2b885790d2229640e784390b9e29420f6c08d094a307403d89a70bc213bc25d8f5a80f730742f085a9011a07b46ac8d7500f614e42dd801b08de00b44308cb70fa227243e588dd13b6137c27b8edb0e4e080c25882658ce209946448cdf0ca6313c171862080f707b460e85e10b5202345e88861196e23744fc89fb03c201ec101cc6b139235d46ac85bb08de166c4ed89f515620a845ad869d0032197479d877702c501ee01784b3009e12c4393872b19de18dc101830700f507b660e85e1011a150425284ef097627fc1bd8ba5048e090c10981ed0f06317a5d2cf57048e1e0c5d249ff93f615e428789fe983b30742f08c2791322f4260ec08d0bc2306460dc02d17a232dc1a88ca919ca20fa60cc4a50a7a2fee0e78a8f848e090c60a87831901178604685e117d6054442f8a8f11ea0afc51b485f978635d47e3825d10bd2a3e04685e102a22fac00d84a509c207ac48588a9150a01cc4318bdf0b9e1f5c547415197d6054444c821f123b15045f0415182a22f0c6ac8d7503ae11bc35e820901ee093c2548ce512e905462a08bea812f129478e80cb09de24740e784bb0a1e025c49085cd02a12fae42e821d043e2f84252856a8bc302342ae801b0bc2222c4d389c911ba27e40f182b513b63f1c2528b6309c2218c3eb87e38fc627fa431c4a5039e218c14047e38b7e173c3f18e4e96c7129478e80cb09de27ec0e784bb012e143c0a885cd13fd178604685e1134215e45fd474d96c627522f0c08d0bc235646ba8bbd1832239c2dd846f0b3623644718beb10d2078c309847d0e261bc4520831f01ee12a4672831d11be003422180bb0e9930662bc8bcf9f8e16ec40b859b05122f3a2f0c08d0bc2303644c8c0c8bc3023400d85e111ce21a40f184a50ae215e4476861308fa1c54323850f11d2138434880c312ea09740588e0f11a9178660685e100ea223a606c4a50a7a0a2413f81cf0ab22eec5e682d70a851786252801b0ae217843488f1c8bc315040e785bf0af215c415a85e1145622545b1c61916c5178625284ef097615742f0850f13ca252c04b82e302a1302e2bc89d897d715e4476408d811a2fac6018c07805a21846cf8f5a980732e45e88899048e30543428c4f051e22cc4e989c911ae37fc4434c0189e62ff610e8be097d702345f58da917fa22cc436890b09aa01dc18d8be097fb36a41608b95123e01dc43b4beb811a1f3c5f588b3110e274c4e488d70c2e2d8a5f5c08d0f9e2e54355886911d6239c64b87110b922f7441a85eb05de172c46488e5016e1332355c2c30d552e561458be28f9f1f3c6d488ff058223c213acb9513f902360468bd1196a00b440e87850bd6006c44c85b908de090c12387d11902305428382751bca1f345478f9d17f502363c2881d177a) (ReplayFast.packedGroup 6 0x32da08dc04b02221f3c08d813f10c226ca09fc11b009604443e7807b06922f4465b88610c5a26d44d089b10cee33fc09f8ea5030332bc1ab8afa827f18540a18e8b051e060208dc04b02221f3c03d8349035213244da89a1136207840168c9b1b2e12e46358caf0ee6080409f41118236178c02581111b5200b40cd8860835300b40cdcd971eb5058e2888a9a823707ac088c04b0236394c088816305de24f446b89d31166185c17281e5138d058e0b18e528223012c08d81ef03a601ec0f6816305de06a408882890335044677985a51af218f40888bb50b9a095c083419b919223ac471821b05ca17a413f88db1896066c1d788e4843723242ba83ef048209fc10d4241820a382210dcca1088a237a0d4c2ef03a606a4144827f05160b94652824118b907b608d804b03de058c177861903d906a631e8d310ab606a20f6c2c3129a0b944f781e59bba3f120b1c50f1069046e025807b02c6046c0f682ef127a272c05e80c91829046e08d88eb0c2e39dc17788c905ca236c6ee88de8237046c0f28a290c2e086c177894b0be636f421d8a1d1c7e3a3450a421b945207840168a2b1e1e15942fa894b197210d421c85870aa628720f2c11b005a079410d85a51de635e45a18257163e041a10dc2ef0c32086c13a855d056204640c08944856315740f08c4f1da20fbc4a28cb5088a280a13ac2ef19721f3414782e5189e09062a1861d05fa1d9417b83190b81086e30c8a17129a050c08c8e8a83cb079465c87cd051e313c2b4883e83cb18640168e2715fe20ac3bb813d1d15046e08d8a290ee6279208dc3490c3207941ff811b05de09d412082cb0aba07846448777189e3c6c1f783e907e224fc65a8cb3195211146b28ea0823718640f0802d0236086c2b28285051e27a44088aae83cb18640f081e505de090413a855d05621ddc165c2e51d4d0ac67688f1b13c109d665c87cd051e0b9472a8c4e848318644f38d0d1299079630c81e1005a046c0f2821b99722bfc3bb8f1b177d07962b28285051e27a472e8a1882c700b44e98a2511ce288c30a81e505de252408c81d905ca27b413a81631426086c31e81111d3a0ac4302416382ea076408c81431da2058c70b82850cae090479b4275989e274c4f1858f02823b3c2ae8e550f9908a6177894c83df289416188e683a7074c47582b711b1074e1618b70835318f40888e088237143c516404b80f60d242d481a91ab235d40258bbd196e2f4431686830cf232bc30f84b318d6013e7e386bc809706a42de804b009e272c2898c0a809f01ec0d481d31f1616742de804b009e15e45f482b513d2144c4ee404f9f1616742cc83491ab216f42d48539196e2f4426f825d03de1c9c39582090d7231ac39c804f023632a41f283f11966313c17f80fb0eee186c32982d3045232020e9c1a90b7a012c2bc817c8353012c03d84e903a606a44e989d50c3207b4177893d05ca271c6ee89ca835306a40e9807b009609d42bc807b0096074c274817c84eb13a43c2881d08de2f14172865304cb09fc1458ca48353074c03d84e900962f4401781a904ca16a465c81f50cfa1c840f685db0ad907b60f689d4835306a4132ca8f039e091c1218c1519020284101c2531e5d07960f28a2283db143c4ec41e58a1e289a0e9c07b009626844d888d303c2074c5e5859d0b7215e42ce85b90aba13a44d987bd09ce13244db81e5039e0a042aa8775133e164444241e58f7a138c27385bf0b9e3c4c4d741d3809601ec0e9857909d2047e08f89b283a726840d4c785103a0ba208fc9b70a1a26a2025c07b009635646ba886117862ef47e386bd06d2217c400811f04bd012e025807b03522174274825f049e08743b741a989c613a47ad81d31f2e1a345ed8063049e32041208c15035234e20e9c84917f6095c12f404b83a609940e9807b09c6139c5e88f5b03ca1af47cb868d011a00bc12b824f195e012c00c824919020bec0f685b3039e3cec2ac85cf0fba32241ee84ff196632c407f862683db1dfc3e688f100e6225a0e9c07b09c613a4273859d1e2209d42dc82cb03da15bc10181d283db139c274855d09920c1c480886b11fa078c2c888ef03da073c14083ad8aaa1dd2183c2bf17710b2e51e82bf11f509d62ce8f1109c613a41a48f5b1092097c124824f19021f7427f8cb10e1a1a2c35c8b3906c232a2132cbcb171623c2101c77504bd07b627488fd09c6139c2df85cf11f210e46aa8e8082a3194c0fd826318c5047e00b824f023e210a04bcaad0a262a72046c6bd17b63e0203dc07b03da01ec04689a1184e2f2c7e3859d181a16e2046c07b011a23c451b8aed02a20ae43c2881d08de28d2046c07b11322f445ca82bf02a223d203dc07b086a023410180971166274c4e488d70c2e078423c87150c8e0c1c46b89c909e62a4c1328be0812f0234101809700f610d413a8b950d5623ac47388690c2e39fc38a864717ba20d417788c9016e37640e087a884eb023410180971805080e04681eb1166301c13a84d504063e7448e4203916609d426a8c00812f023403d8435012e080c45989d31392235c0f082cb1ed60eb438a8647060f221c12e807519c626e2101c08d012e01ec1018637059700b460d8eff1b8a2e8c2784203886a09d44fe88dd13f2185c0f083071ed627d438987790405025e046809704ea2fac2a08620812f))))) (q (q (q (ReplayFast.packedGroup 6 0x7c612f8537078102b605680050baa05bc0a58f970a82358428541a982661edc1c082e702620bc20d0c813020d02b62a0800502e205bc0a5825f09e60d6c7df80ad0f1d062625c834482e720742528f1c82d70eb440e4161800a17540b7814b04623e5c0d4413f89c6139c07cc14b03a203e43c7853101fb08d412d40ad815a2672068c00502e204bc064408d85820acc524406f84ba081c5e1404783120bc2002c047000a135c0d08005027e09044d989b500de269c267889917c101be14782b1027e26c40d089b3110a3e2438986f111a6349438786d905462d0c4d68e4502d616340a180050e2a191c32d834903c21efc023827d01fa01bc1e0839f011a058407680f1179207c401a80fb01a2024433b408d9dee1b1c340862c80df26c44d98f890e2a1c9438987490c321efc5f0808d0b5a05cc037839f0a8a147428d8330856304fc46981a1008e0b844d889b3110a3e2438986f10e1e1b64151825f07820a9e29b8d0501ca3dda151c31f1c8a26444d6833713550a3e09f89b1034226cc4428f890e1e1b64389874911a62f440378005196e132c5a9834903c21864231804704fa07c433b8cff0dca0a3c1ab8caf06663bdc0a18cdd02d6196406a89d70c62151420e83d0851f04fc4d881a1136622147c487130de2234c0028369063e39141e08337135909060028230845f23f41628a7a8343011c00284d70341086e47a82c514ad07f60698d408343011c175825d000a04fc11889b111a6221476d89b5133e24e406988851aa626a438a80b91519046e79f81fd0732216a002c005193102364d889b3135607846eb4005808e023407e800509d204fc13381a0811b001427384e309d204fc13384c9008e06a44d888d3136607841ad8e3d0e2a1c940b985190a3e14844d5899f1a0a039412d811b0b2e3632002c08d0692132409f8047048203f42a0821b136a26c43df88d3135a26cc6a9861702d607840a1858d0e261c5471887490e4a16b40b985450a3e147428d85210ce60cc4344800500a208bc5e4421b811a09042a0828f099212ec64d8d97094a086a13aca65058a23da10dc13f0692011c10d82c514f229ec53888a303c638f40a180730e262f5c5f1865b0cc6058210dc8fd043623da120c13f0992011c0d489b111a607842a08fc113660d6c71e87150e4a0b840b985190a3e14844d5899f1a0a35fc3a5408d8482138c13a835b011909d6023859b027e099c27184e906b63e040e8811a8483132409f824103f212ec2a08c9b06b62d0c0cd8ac28483132409f81a91af226d44d888d31346185c0f08d25173a2f1a08dc25f0b720c0408d86d68437143417689008343160440e878509c6139c5ad80f908de006428483c106fe07920cdcba711fe0aec479413f8436011c26b813f094e086c0cd8047048225d42c0881d04ea2d1c2778db109720eec15181a1076109d61b0813e8483372409f41a990ba3d6a09fc047035203f44ba80470352086c2c0813e8353011c13a81a91786090412387a684eb011c0cd82a710ba09d2153c27d17a232a4158883f1eb60a9a158c02d06920d3427784b9195d0a9e76b839519f232d2147c4a71b2d088e05e80bb10f1085e10b82231781086e023821b0462066c13ac2ed02f90966123880e845315747c1421b833613cc1b0819b09e60d24023827d035225d410d822910ba09064ba827d05c235fc3b68ed7048e3082114cf0d19523d6c76b42198a6e08a20cdc0470336150426b42178432085c5f042238446085c63c419b808e066c07e81a912e908c6430821f17f9066e023819b035209f412e82eb048208c429f897510260b84083860b0816091c3f84231978614e44458941016e30dc5fb82311755090612e8f9b091625d2114c0e504b5066e0d4819b0a82011c13e824110ba0d2412e82eb076a25d4685822510260b84176875b0c1608a40e5843308c20f2458283f119b633645ef8c77096216ac2bf419b8a82011c13e824110ba0da40cd8975044a3adc3b682eb05c20bb43ad4241869214e45e88c6b1eb6150465b82318b3e12c476241e585da0792114c8e710d22324476884511c1086e1278231002e01ea107c369076a0d1a0f2c2e105d60792106c24f16e907be08384bd0b4d07960f281ed802e063c03341e5841a354440041af842208741238ba08353011c0cdc2eb0191060625284ec827f1e1440e82eb1a722d6a08dc5010a0a073a046cb43011904460d780c881fb093c1708813041e3c8412c8107054e1eca03dc2e10471013e03981df1071012e0278bc2808f012c08880470f9e01ec2a0886080f7012c02387cf17a2044429c807b069226d44d089b111a63b6c07e8cb70c5a19e430f8ed9030103f6264835b0ee608044d18b431359011e0888047023604fc43080fd05820974436890f121a0ca4481413f808e0444025807b11d6239c30b886903c60ed423e88df027e238207ec04b008e044403d88eb126a21dc1da892b125e02ec71686410e5e15045e1825d03f2241a023c111009601ec0238da91db60ed47e280fd0586274c44389cd1aa604fe05d8f6281fb28944498a11017638b4323871508ee11d422282291069011e08d81110a7201ec1a48cb7076a091c1218c15190233e46858047196a32c41b48ca9071e3ec407e8c6a82371504088c04b02221f3c08d88d311fe23f4268802d0336) (q (ReplayFast.packedGroup 6 0x96a025c005008e01bc0688d8b04be0ecc1b4808f00b216f46ba85bb0f260fbc3f78069009606b444288d3135204060b5893880b3001403783b3011e013c02c87cf05da03e44d9850d136d03e611780f7058a29fa07bc50d120101660478005008e01bc1d9804f01a20da4609836b01ee046c4d9888511a626ac4eb81df01aa1b8c325831700b103de6498dab01570f4c2038b8680df00140478047077202ac0b88d611ac61dc46c5816f02960edc2e38341036201bc0d989a7110a26a449c80b90ff102ae0478005008e0ee444c825d01a214fc5e880ab019716f46ba8581177902ae00283b9011e1f3c17580ab0196085c44289a9127202e43d340cb839203da055c21b134d011e02380050156098c00280ab008e15040b98d8b019605c41f7878502de052c5ad80f9011e11fc42e811e819703e402380050a8202ac047825f1b16113c18b854103de05cc0658b4704ce042c2dc87850202166c2ce8bbd0e3a07940ac825a821716cc3ee81cf097612e40d4825a81f3011c002854103de362c12f83bf01f205c409f81b3052d03e6023808f184d02ae18d804786c2011a02cc0ef017224e2023c08f04ce011c27484e309ce097c02c817102de325407c4059800a11fc023808f000a02ac2dc859d0b3620743c284e9076603446c585a9069213240ae81af17962ef40858291032e0fec0ff8bd50cd20162085c10b0ed906be04784c9000a011c27483b302ba02ac0688c13000a16e42ce859b0766362c0858197889e105c4a38383002e1832085c5b90b36165c6c5844f082e042a0b5c0b90fc902ae27483b301a2362c12f8267099217a40ae876d1b1617a42d983b309ce138c3438d0b16ae2e1c27f81cf0156114c3fe830102d61744178415d913623dc4d48a6314b6299c03981df0a3e03543088d86808f00141d983b90eca362c068815d1ac605c46b0816f0ee206cc0a58f9708fe011a0b0ca6513520aec52240479ac205c412f808f04ce058412d8603008d05866b08171052e00120aec0051f82023c027876d015b219c6c5404f913623dc53289a914c6013c52d408f800a023c0cb85bd041a02b4002808f02e2362c0cb884e815b05740b0808f000a065c2de8d8b0bd205f40cb80ad04bd05760b0808f000a065c2dd859b0b3205741db833f106216f46c5885f07de06ba131c4a70a821e945a387d10b7208361f58d8a82b32094081860d02b233f430e410b82160fe20f7c25f01ca1d1a085c10b0e3906be42088dc83530b6c0d08d7f1a0a1d1a0aec08f000a05742de8d8b01a20ee42f481ee82bb0574002808f09d2098a0aec005011e13a412f815d01a2211c068824f035d05761b083b301a213a44198d0b049e304c41e847f0351023e0b0897502c205740028d61051e358c3b8820d02e22f0c158808f1b1606cc151408f82e200146c581b3086a08941db825d011e0ba41f6883085d3250444589f313e226ec3fb82cb8d2618aa158c15d1ac200140b88d8b03660ee4151c25f052f11fc099428f82ba05c40028d8b036635846b187710b8e15043b284b704be094c404813282bb05844ba8197046200140ae826388fe05f20aec005076e342c1dc8197046205846c5825d011e098c1f683eb10820574475426381ee1db44f8425983ae21fa0f7c25f015a05f20d4ca0d0a1e28220cbc16112ea001423f8541032e097c1278161035e05f20cbc00508fe150412f8161049e20f40be4161800a034667c8d8a815b2f0c12788468093278c51282b713a500160028e070092097c05680d10b7a15e400280ad01a235646b08d630baa35d4235825b026605c2068c04902c200140b8811301a226c44da89b31272185c4d484450a1a1dec4db817505ca2692068c0d1019225d2068c00502de04f42e385d5009235840b081711ac603444d889b5134626b42c786171272044c12f8885192e1d9c38989af0de2100c1e2813305ca172c41140d1800a079c06885c70baa01240568d6102c205c4112811304be094c1e0813305da0b946bf8d0503520574512894d13ce224c45989ef03c602dc0ba82631c86065a0d4c5e50ab207ba0aec259107d04ce09a81330fa60bc2068c0a10f7501260028171025e012429580ad000a05c46b181a901a216f46ba846f19be0b7c14b857905e103460d480d102c200140b8811312ea26c44da8885127226a464b80b9088a05720d4c049000a06a42958d6104ba06840b78b6d046f102c1d841a9876a012602480ad000a16ec2cd85990b7a05c40b7814b03520ef2107c23705e106a61f8820e809300140b8812f01a2058400285d50b8e0a8c29f804912ea0a3a024c161015a034400285c702de05c400d81a906d20c2402487b706d625d44d88885135624e44d481e301aa02e422286d28353052c00d8069068e124409a81a88547097429f83bd000a05bc409810700d208940b880d1015a05840898d6306d20fc409a83e707da10bc6c882a300a60ac44db89b51272268455589ae8563091c61a413f9ac2097c29b816f193a096a056c13f0a8202b40028d610036097c2ea816f02963e5c36b825b103a12d43ee40c383ce030a151c9bf140e283c3ae8a1a827f15041e180050a8205bc056825f049e079c09f8170851f26c44d189ad110a269c37789aa848318042cb8820808f04d409780470f1d08d64da89a3056e2682056c541015a) (ReplayFast.packedGroup 6 0x38f438786a10e2a191c03c89550e261a6c0af846b05da0b944a989571ae62584098859b12be3cb4159893880f301e4465887b03c6057c0a68da704c23b0c23785bf100e255c17882cf052207040b4407986aa259403c846a874714344ad4355874621ec4b1807912d2184c0f0847d0e2a191c49c807304ba114a03cc3a312c6078449c848f12b201e443d835512ce185c1628d531c061c540e18de086ab0d540af879f0af2122c4af859b1f1a1f5c083448b8f3e057c1aa83a312c6123c49c857909362554249895903c2122c32b869905ca255c79682ed12a5126e23787d70d2d124e1aa893902be1e7c15f82b912a6255440287d708dd0d5649c848f12b20e8c4b181e112ca38f4389865b166225541aa8ec312cd0d561d1896303c224e42478e3d12b21c4c32d8b3112aa0d5418f84931686257a247c3a312c6123c4b3861703c211f438a864712720b1443d80731c9a380a249c939058a0e8c4b18617170601cc43d448f92720e8c4b1815f0f3e16d4237895502820ae40c684e912ca000430c806d1c050e8e0ad840307720e8c12f448b82863d9a1d1c15b074625741d98402874724e412e896510f6077c03980d501e2190436c89d712b60db44b0874f0745114e671895082bf057c29f8453077d057e3cf815f12ca122c29389668917057c4b28487877210fe21f896282bf057c23ac47512c5057e29c843f12ce2594229895d02be11d623f846b92b60e8e286896882bf21ec06a896312ca186428c846b08ea132429d815f0e761b841d1839112b511d629a825e88d724e44b1861910f6078c28c8d430bba18d4264853512a1114e295853704bd10fe4ad82a18542259443d81e30c2e114c23e42a190f6078c49c84d10a1a25a4176843f12a610d421b82c112c208042e5895f07a638fc3ef8e87085e10ac15089550c0e07346bf862904b6254221fc43f1271114e38a864710f6078c21d443f85da254c160861710f6078c23c87150e4a10fc4b284d10a7617e4702443f8c2e078c23c87150c8e10ee12e895101a610e6078843380da0002213c4270c323aea213ca230c2a2892101ce63040510761218be488330afc725441799960e5436d440b99d603b2201c08b000105f60088019010d039e02d80e6823f05f408f43ff8c2e0ffa199c33314710ffe30c8a7a87f717e4304431d894e0c721fcc38f1985067e0cf881a87bb0aa42d18da487af145c5a843819066087c40f43199b3637cc2ab886486130e0418c830887032a843f98a9a8097012c1c043c9842231d2025cb911ada012a1ddc427128d0eb61d68c25072a30ea1d6c39b073233421cfc4a30f1e05b21a3c34719750c264bb8445155109d613a830917b108fe7438d7f047e174c2154381936a35b44d34347842231ea184c309087e2a8a1a2c24318110d0612887d2867f184c23e40db9a1203c406d8a32866f0e645f7433394ca298447b877314890cc65308a5b1136123453240db81a6036c44e417b9352267c4d289ab02f626ba0f6ca9503da3a4a184c27512e103f64268309129d014e07e80531312266c21e89948413082425f8d51166d0c66221844912e10c262228a26815302a43c7422f83a21dac0b640fd87ae08ba06ec0dd01f9043e21a810e83d307a424d430783b637ea17fc2fb06610ba60ed848e8407080c08342b1817226a2155c0b714710a8e05d887c8053020403f8028852f0434139428f80e6380a117cf35045d09d65ec8437088a25ba133c05f0929024635e8d050121098e43e8445115d09060d2826a846b281450189dd13d613d44e5422f95ae10fc5734223945a2894223894c840f185c2d740918392081c25f80630761015e02b809081bf037c3f5421b821a09ea10bc85710a104fe380813e834f069c081420b8ed2082a0ffc0b901d907be10c86bd1a0903e607c851483cb08240eb85cd03c907b624384910926150c41441e58412081c40581d7002e00643be41d3834a35aa0d8c89311120adc44341af913e02e44b141ad917e02dc4c441a983c60aaa0cfc37f0fb1066e30b8b9d0c2e16b20cbc0a50d45023611a808d11660aec51a4173820a18120aec15d19a505ae0cd8d0282bb1eb463241598b0a17aa09fc3ab020504ce2cc82408237088c4a180b71119042e27f8624813b02740cf4101873200dc77340f99abe0c3a065c1d110b1011e0238399072a305a047cfc517322434160892a80d3131c3fa4005800a2454484404f84ea26a2023ccab07363042002c1d3121100060008047009e16f41068004809f013c034406f87da362a034c001008e00146c5820d07da05c4034808f136a023c44c8bd11e522f8a027c005077200046c583b3009e0fb40b8404f800a03446c58001011e013c034888511a6023c00283ed062e0402034c0470461016600c81ec80030164023800102e200144278d8a800301bc00280d100b235846b187710002011c047806902c208c44d389b51ada37e2034c05902e200146c581b301a20004023808f00d2269c44289a9127202e43cb406980b200146c58d611ac61dc4000806f008e2f0c23586bd0bce2a0c26d4059808e01bc000808f04be22641df8bd10a6e032c047800111322f440028d8b00de116c08f80f904e9012e2698a7a8003001402383b306d201bc12f8d8b0096171c6b181711ac205bc6d58001036601a479e88090266))) (q (ReplayFast.packedGroup 6 0x158c13e8b3b0eae2d0223ac5fd08ca06f40e385f108c6108c2438acf15720edc45e8ad11c4a28121c8cb97072611a41bc86cf0e0e112c1c88b690e523eb45b0848707261194235845b089e0edc56a8ae914bd11ae232846708c63454566439188d20de4368868107220fb406b8b2287230e4c23483790d9e1c1c22587291f5a2e2423483790da21a0406b83e7164d0cd623484670669024e049846908ca0e447d1846a88030e6c225432f88ea0d245cb846908ce122c246840106c20d8c5bb8b0100a20cbc361872906c23eb45c683df086e0e6c5cd440188022daa246c35706b62daa245c47506922d941ab836316de2be419686c70d02091c316447588ea0e6421bc46708c6121c1da83b3086e0f4c566448788d211942338ac7158911d61a48b97006e3ebc5c2446f86920cb420e8b8d06ce2bda04dcb3b01362d72235c46508c60e447d3445988ca34ac27e86ec88a711a4232846314d20edc539443f9ae20cb221ec6810e1510ee1a5832c88730d2c1968cff0d623a8a21bc46508c62b3c539851115c5107e01b8ef0883b11a42338051069a0cba1bac38b06e90fe61ca83f888233db41b38317193108ee1b383c2834f08ec0d0860b092212640a6882e824b020403f81250f01025e2978097147d042e31284910c4a1ee4085414b8fce080a006c01b001a005c0a581a70f010fde1fb80ee88130f1420f44058b2e16e2200c36700010fee0bb830680cf019c40043c9848e1072044c089050731741418ca481130a14044421587f61e42077c21501de0f221fdc211043e2fe21fbc3f707321e421fbc211043e0e645fc43cf910226344c1848d1311075e1b1800083a709fc1448c4d188e0d2c624417385123152081c28b18b9018e1e3859d00c605cc0818e8505e105ce0a68da70c0605cc71941039d7211bc0eb8257152a074c12c4063829a3ae46d382d5100e040c0eb806282e720640b943c7829a3a521d1c1e103b226221b8cf51099e0fea1b4c197109509c600882710c1d0d561c58ed30e190d4e1218eea835b06b45304343849e204c075825886770dec2dd4327852236ba04ac4230989013602680950c350c162228a6283433c840d041f78dda1b94340873f060a07da16dccd707260b6c61b430b85262ed2182c5131eb90b6e67c8cd7071e3362038c75500e109561b1808a813f053c04f8304827314fc1e1407186c6396c75e813901b10086010807081d70734075406380c609520f2c60703c9037629880dc85a3070460f42c7825e3be2158c0731c9a38a208dc11b00f20ac44424233844e0b420a8c2eb02a108b6208840f09820d0a10ec57d09ce16f2105c1271cb506fe31187da8357017c0434189867615ea0bcc25d041505560aa82a8828b0514719801b02da05c46ac85bd1aea0204251825f0b7607542cc80dd0fb9051600d814502da05c404084a309c638cc5ed84e704be15c4038414582e2209c27184e71c66372c00d807f0102212c2dc859700e2097a098c3630929047608e8a27087a281a08ec4370ccd015602a89c881df087c10a40eb83961eca067c27d0ea102ce2ce8f1905b60b4c1404071845a1dd406e4055843a272c44381e3046611dc09787130de2015477c812f139e102471989c480ab272c09783c500aa22cc1aa857908be0fda02ac9cb0466062405980fb0322056c08e864d0dca04bc02a83a3079d01564e588870466062405987c300e20152059c3c50322056c08e864d0dca221c0f189d11a560f4422c85491c9e2762038c145037e070c30b80fb0322056c08e864d03c611dc38a86470e1e1bdc389874900e20c2c30d80b306e203ac6f7835102623a42038c401027a11dc38986c906a601b46df40558b1a185c0c480fb078a06440ad811d1a421adc327869f0c9a272c44381e3046611dc38a86470e221b5438987490de21c6c23187c3080a0c9c1b4845913a2033c4d080bb19da0e74077807100a9033e18580c10c3616c40678179058e18ca0c4c9cb062e274c119812f18b206241f583df078d062618b812f03120d244e589d3046631645f681ab0541062662983490ec22eec6b58c5706a2062462d43c7825e272c1fb845f06a90e8e1e38ef9139d0da64e5835593b2144c4d0423388860bbc4ec421d862e274a0e8cd751ab22d6a0b4c25b0e6a07440b441f5803e003c11987348197032c40d82ae824708741448122805f00bc145821d03e90d1e02f867a84d7150412f40d980b6003406c826a867f0e9c1b442cf88ce119456542a1807e151a14dc6b51a9909b62db85ea846f225c51b8077134107960e8823682d301040b6415f9976087c1a3415185c2063a098c03b04d901e6098896700f2258c7a3896112b624e40a88965076e09742a0895d12a20db42c58fc712a9054603c8474826324e4098895909aa01e44b1847f1e8e25844ad8959127210cc0a883b704ba25744a8836d0dba162c19089551de6257a0a8c95b12d214344b24131826225a423f843e8263121c1d1896480f321ec0f1813112d20cfc38a864700f210ec4b2413180f2259443d81e302be1e7c098825d12a2034c0a88967192e1c54323843882a311bc2f2849a82630bb403c8965127225544a982b302be0974172895103ca05444ab407988d6176c03c896710f6078c3d0893909a23d547c182a105da146c28e829b0ac2254a03cc87b03c6) (q (ReplayFast.packedGroup 6 0xf845c7404596aa01c401b802f17260d441ca8ed70512011201bcaf9006e024e0018b6e80e300bc5b284a90006004c5b78b6506ae339201dc3111a8e0dd201bc013007e3e12019c6f304fa1a1400940038076000c017803700662e341f48b2a806710e4019404587d22c8a01bc033007600dc5c9403380662d9201dc003170a01140098367068e00bc1f0807100760e545c7403b805e0f8401d4071802600cc59783350d821b3404d8d68808b13240198b65008a000c049839500e20c343588cff086e11ba049c045000600bc04980d706261ac467f841d15ee0f8457e4093805e0fbc1f48b8880e3004c05885fd08d206f40e385f108c62aec55b83b7157a22e439e853a808b00cc5b2834d15f100ce017800307ca2e12001c013005e0f1400184a907e233945918eaf069206d457c400396ca000c3588cff0065000e232846701263e9403883cd00060c4c1a4834d002600bc5918af9168a011409082950eaa03640f440938dce1afc019c41d066a10ec0098af9166a2e4c1b3834680272c24009809300662c8c7d287290d6e0be2019c02f00660f845c240339b1602540198b0908c606b204ac0950066030458440958066118c4418b0908c600cc4c480bb035d00ce049846508c602540198723159d0256232846308ae2b3c23184651612231405d8a72812702fc0558093005e119c23183ef07d20254215842d0c02072c7328acc817f02ac049802f08ca118c1f78095159d02ae74b802e812b004c584838d072e2e02049c095006600bc232846307d2024c6c580ab074e10342078601039610bc56740ab812a00cc6c5846908c62b22049cd8b08ce118c566403380260e64584401380262d940198b09005e12a41a483eb1d520fc45918af9171e2e4c049834f16fa03d45b74013805e2d94019834908ce118c05f83e5063a003c00981950b6615c42bc84ff0fba1f041c28189015608340174195888200ca05fcb651d3600bc254803306920fc4584846508c60fac2a0856b017e2c7457a8b8116660e6c0ca8213089a2d4205fc39308d20de4680872d0da21a0431f85fd037a071c2f8824716a202fc7128d6681ff02ec03c40c188c602f40d740ab959a2b842868ade80672d9407f846508c603040198435034602ac3918ac0815710d4596802f06ae02aa0d1c317018102ae275843508ca119c231872315b500ce07f802f07d603040c88b09164e00cc05581a307262e020d1c02f09523abc57e80f516e60f940da40ab848e00bc2548eaf15fa068c5c080f516e602ac36386810c5a2e6c1b08a4e83470ddc68e8eb2818300bc2548b091d5e068c1ab836107ca07145778af315ee3b0406041c596462dbc0dac0ab0d863ea45c241a3805e0fac0d18b23032a2e3a0d1c46508c626047a3897e8257010404340ff805e0fc45b240c1865a02ac580409587de00ba038c54d01fe3b9201dcd8b08d500de1a5843f018100be01b8b0900762e5c03883df012a2e3c0958b7d005e3ed457c402f807603d45b7802f16462e5c2348ef709fa1b1a04ac03b1b922e4a038c03b1b9201c45c9802f172e2c8c22c8b8480e300ec57c83630cdd00be01d80711b922e5c04a8af903463eb43768681005e2d620d1c03b00e2025457c8b970a8a119423381a319222dba0d1c03b172e03d41f68b7d02562e3a055c46908ce3e8204acb8507ce00ee01d8b9703ee00c40da80ab03ee00ec01881c50346011404a8fb3170107de5cb80ab16d204ac5ae80371606356c0d1c0ab07f900ee0558037172e00ec5818b6915e204ac7da8b5c82570e3c381403b83ee006c055829b15fa00ec593803d012a2e0405185d7034604ac143403b815600ec04a8fb517010a6e5cb803d036907de055803d038b2e5c01b8b0d036b0e5414d844a815706d406480aa8137028c050809a836b06d405540d7806200ec57740ab806e2c2204ac3751a8e387201bcb97012a00dc1cc8fab170a02545cb80ab01ae0f8c59140d7806e0e646a686b70e0e100435d86810d6233ec6b7827d050a2d243ac875705923bd459f40ab972e025401b83991a9a07dc35d4095815602545cb83df07ce035c59385df08021c2c38387090d021cc43a18d6f06b2158c13e8b0f0eae2c4a06bc09501560f7c5c78b97080210f406b40ab812a0e445cb80ab16f23eb437686e90d021c142008b8107da035c58e40ab812a0cbc5cb846708c603d40e28f47059e2b341cd8b8f08ce118c22b80aa859f2e14207840d082a072c300842f07da2c8a0e2c46908ca119c23181c5059e2b6c56c83b715ba144453641c581ea0714229846501ea07140588d8b07da103c78381cb124a21cc6e980b9119d114e5c285451f5a362c1f68415006a1bac58b44159f5a1bb40fbc68101ad071620a846508c62b04559857b15ca3c1c49885fb16de0714363868116a1071615e81bd038a17c423383350e8a39cc7528e5e8157264c05c88c2812b0e445ae832f172e11d41cd8b6903ee2d8404a84231676121c33b8cfb1dea0b242298b411d56152c5a183a70155114e5cb832f07222d7423a81f716c20e6c5b484870cfa1c84211824708ca118c2b1850d08a62b8c18b89970172231a229c42308a5121e06b83e3163107de01a8fad090e07da23ac47516c23eb437686811ade121e1458b4a88eb11d45b485df08961c2c38387090d021cc43a18d6f06b2) (ReplayFast.packedGroup 6 0x32640458f470a822d1c0358387077e006c40e85b9024620b2007c1950056006c007803d076e0ecc06f881d0b7a009c0dd83171c92362c091846d07622d1c38040df807a3a5c0ca403d807a1bec0ca8129007b00f42de8367080a037c2a08b4681bf006c3e083c2807b00ac00781950036037c093846d034a15e41f7857107d215f41f887b1193e00f409d81cf03760b741d88503085104ee00d857d0ae21ec47c283b10242017c0a087dd06fe014a093c13b0482020a007c01b032a16042de8367027a003c093805f041504f62c085bd06ce006c24e802b0279049e2c085bd06ce006c0ca800f041601740938507092e04fc6c583c2824f160400d83ab093a096c13585bc814f029c093403d807a00d461140398072313a0cacb3d173e0d8c59e802b032a2cf474d8b9e832b20ec2de41078a5a14a42958b0b1e65001e13280068187041c6ba80c30b710626296852b1dd9061e6cc8206830b29dc53d86a7147d05a675885bc8283356424f413d810e005e03080168247038c4134121814e1e3a07fce33104e2dfa07cc07f01020612079c0b901fd031e75a8000805b00bc1518078803b10cc5e8812100be04c40638ca908662f44090803d00be097c124824f19020074016803f0cf63ecc1a48355196100b6016843317a20484063825f049e007464082490aee32dc654803d182a048c3a0868b19f61ae433b872d061e07cc2698352818f10cc5e8812100be031c2a08cb703a203cc01f883f024603e408eca4f09aa299207cc3b507720472079c12108662f4402f854103a214e4654803d1f0a021c54183b5077204740798fb3003a31fc658838b01f10476219883f02460cc2063c43317a204f401f8141023a34dc063414188662f441a38120827b14e40908c1502462afc27d84f919021b2c6584121824200b4219899882430504016843317a204f47b78ca90f0e19fc35c812105f23052090c141005a10cc5e8813d1ede32a43c3867f0d7200f401f8fb3024105062198bd11a6e35a441f413d80360d9c2a08bb7063614f45a3817d00d6097c3e8820302d1048e2198bd1005a3abc78641219c3a32c208ec34915f504260a78e14815702e404580aa8207129c1b08ea90001021608e8a05010a288207ac10705ae1812078c3b1077903662de823b0001035e40581830411031606980f11b9e3882060c267048902fe12b8f6480eb05d4113824a80e309745b6403183b20b0c744402f818a02fc4a1802f0b5200c426a897d00e2250c1108031910202fc4c481e3005e01d40188201130902fe0628881128600bc0188985077225f426a807704ba25ac05f898306421b7205fc3b7018901d605f807512f102fe01782bb128501d60178075119a250c16083c712d901d606b802e806322040178031017e0362018c03112fa00bc05f88cd00ea030407a898a818300c44be802f017e250c04584d5123901c61da83ce806300c405f88cc806300c44c48881005e01cc4a1403188fe04244c7402f9102040c090898b005e23340188979028218644a182b9051d00c6017898d0b3a01e40008b251a5a080c4ba402f820604844c5888103c618644c687af024603044c280711306035428f8063000225e4036808100fe0bd40a385951a12199432084350db200c401789d70b7e106c1b58187130d01c6091898d02421ebc12f80e50a6e018c000808100fe212c2388601100207d41ae80708247040c090847307850486081898d1102078c4a184330242233412e806312d625e406981fb19c61904323872f0e2a09342f7847c824304844c183b502b6100a090c4331102040c0f1898d1a1219043978943024225e409180631199048e4c688810206078c68486410e5e250c09089790b3a191432d80d504ba01e44b58525049a18ac0fc8227055e25ec09e82e1083225b2090c8810e6e1a3a081c98d1312040c2a08881077225f41db89830242233403a81df1a121904397825d1f8e25ac4bc87371285040e081898882430484081c98b020611fc4c741218d1e0edc4c183b912fa250c4408f87130a018c33689790dc61a5439b410982060ee44c541038a1e01e207ac0f501a220fc03c40f593120e8c1b840d9919a035e1628942818b262c4a18079018a07ac4b640c580f20bb4287898e817f250c0a7807902da07ac05f40c1829e34441158792817f04d44b640b18082031434240ab81922eba050c40b192d02162218a1a80b7150402d85330cf6000202dc5bd00b602846b4800080b715f47c581331f6a000200bc05b0761003e0078017014e021204dc2890205025644b8a3d145e024e0f181fd192d01f62a8854f064500de01b8605003e00ec08640738c2e01cc1628e29038637f2038c2a704bd01962aa829305ca09e40848d2902da155414982e504f200446d780458cc2000201dc251047100de1298f208067059c00040038006387a018c0030c6100be00186748027179408340098bd22cb2003ccbd050a322a001c09300060d6c25c802f094a13bc2a0800380062dbc01b802f00e201145c98b55170a048c591800707de2e3a003cb8516aa048c591806d002610d400380a3074e00cc6b18064800f08841a8803108d21194233803b0e721bcc35886bb0d66340437286390c3e0f341e58009000e120c240807d06fa13741618b4e807700ec5bc4045805e00dc0368231008a)))) (q (q (ReplayFast.packedGroup 6 0x85205ec0bd147e0bb453e88a114ee28fc17580e900f103f6046801c817b0074013c0bd1365008e01388fd004603f4097807907aa0f9c1f68129026a0fc46988277147e362c53b8305000d03f60138ef911f9008e0118a771e8e29d401388fd08fe29f418b80791f0e29ec77c80f59142076c08981350cd628fa011c0f505de009c47e80f5114201e4011845514ea298c051817701fa166c1ff8f0b1636044c38a864703fe01b40b840fd80f2009c47e88a101ea008c2398a6308aa29d407e81e3029e104c18f81af14d639041e1402380f203d40118a7502ee009c47e84731142053c53183c3078234441ff8c1e804701e401388fd1142053c00d810900460f4c04c81cd03160fcc1fa82050f1e0ce403080a30bfe1e9c52a40fd81ea0bbc182807881eb03d403c88a114fa071453140f5804e0b1c47e4027914203d453d802714ee07846a987150c8e26cc16282b081eb056c3c98bb70001009e18b807901fa28fc08c810f14fa054c17880f5148e0ad46278f471b1629d41f78815004e29ea07ac5a502ae35e431e81a9100e03d416a825704b103f60a9810f14fa01e40bc8a4701fa1aa43568f471a62102453a417982f21eac53d4179857a00720a9c10f14fa29dc03c81530f5629ec3af870f0d421c4c3a4869b0cb6184c07e8a471ce6163c7638fc9136503f607e863c82a729dc03c810f14fa056c51f81191e7229ec0a98137189e15cc000410f821e04ee1768a3e821f11fc0878078826f0afc4d9410f94ee046413e810f14ea1d9c1ff859b1d09043e0ad813b07a634c40c240fd84c209bc7418a4c81d31ffc51f8e1105c22932069c479153e307a05ec2c105660afc53d8a4700c623f2051c0f3016e298a044ca3908be00bc016845b1536115454c825d150208cc1728a88805b00b405e810a80ef0224145828280df1f442dd40458a820114000806d04ba0ee41db80d11b16022c0378435062e046c0518bad00ee26ec44589f31282089432482ca8147148c5bd833d0d4a053c203822c80ef14e45d689a71376222c4a088330bb2207c06984af02ba03a2022cd8b0a820114170800104ba0ee4045817d0a7e091402cce93033a0692022c45b089e117417880010a8201140e583b91d2a022a022c45d008a0bc4000825d07720a84037808b042a0fdc09a8e3300ed011602c81788027004c1778031886a362c0188443008902161618074808b144c4d84031886a362c44a8013010a289c018829d136e047c02d825d00ea0ca44e14031886a004c042818300620e240004031830606dc09b80448027004c6ed80fc802710d400980a31bb6085c0c3888f017200c447380c913620bb417280a50f1a0f941f4810f1c6635fc0248832830f223c05c803111ce0bb42e587d51b5a3c0c743842f039602944d880c9047e1e341d78583106601241568121033e0ef2018c2ed13a6056c01880a500ea0b0c6d689b1019208fc419403185da274c1ec83db006215e40648e09026100c647383d31426050c03a81870dea197c0184187878a0f4c73c8a128147004c6ed8948802710d422288570b96028c464801312960566288807880273f2c03a879b0bd6056431d855d002624f42c482c3030e354a051c43510ae111443c81c700ea028c12e8079065224ea051c43508e6215c2228879038e01d40f185cb03be25040e783d3128a17ac2c6855d07ca066c20b83f90992028c18a833f0781077e222894b086a215c43c81c700ea172c25082290bd5073e3cd8f030b9610bc0e5812182de05b403f8120838f172c7e541c3838611544428079136226dc4d481c58c260b4473641c3910a01e44d789b1086a046c0e28619136605dc18380d3038507164d889a9135e05dc60f41c384ba267a0dfc21904bd06f601584f28377090c1238c04836b395c6f940df81be0aba0d7c36d02ee06bc37c84210bde1bf436f83a0835f17b42fb8e59163500ae1b3802a835b166419d40a58af21e3201dc0a5007506a600f8270834b05341ee40a983ce02a20d1c26f055106763bf82a501e90656627821f042230fa0aec21f1d8a2b4a098c2650339036e00d80f901020d0416f4077805e097c1dc815d076e01dc05b88a5116e230416688ba80ef226c5228a3114b601dc0ed87371bce036a085c2ab115502f601680f3017a225a04fcc37013e042a03ac075144a04c423f8a2c826304c40d18a28826326d4098894d1126076c50580bd00ea289412e89c11c1e190436c872f076e28442898b4d1c423d4c0ca8a2c834714345054195943e0dac4f784511bd501d64da813108e601d41118a2d129a224c0a0c1a91cc20704134871080eb26d4098894d00ea1114505407580ea28a4098894d154e224a09fce7b0e2e1fea09ec0f91ac501d64498a0b136a04c44a684450fee1a4c354825d1382034c03a82e513dd04c650589b505de144c5164127824e24a4098892d0a1e23da09dc59b0fbd04c6176890d026223da093c8f7024e2434098c1eb11bd049e20183b9124e0ed4491887101aa0bac47b802f04ba02dc0d489051a1e24b411382e5122d01be1dc813101160174037816c8207040c12e800113520d8c757806b0cde122411e897482070004060c10306c60302091cb211395037e6cd85a10a8500f60df871e8057022c64c8541168e01ac00d8f47077e0e1c015857d1e3a384c09183b08057) (q (ReplayFast.packedGroup 6 0xd8c02d83f70af20974018812f053a1ed40bd87e11a1625d2004c2e3006e04bc175800904ba0144399816c801309741778003006e0bac022806d082200240a68d9b036a05f408683b51dd90026018807515d606c430b8ced0119000e01b82eb003a015403d800304ba0bbc171805108220a7a001c037007601fc00d808102fe0074097804509d20ed41718f8b03a2209c0b685bd0b12016c317800904ba10d42088a01111a28344de8a0713d60e940f18e0d0a4a000c387407b85c6019a02ac037025e38ca01dc00d003a003c01d803705d6023412e81a480770b8c0be803705d609cc13c814d0b260bda01bc01d05d61504177853904ba0b8c59286c50472007c0518fc701ae104200fc9750f9d00362a0800d006e022c2a0801f02fa01ac337801b04ba207c0758287104e01ea00fc0450116007c01d809300d6015401b8082812701047ba854701d60b6415383bc8107209c429807b84ba069c11e812d02c900ee02a801d0a8219bc01d85ab070201d201dc03b0cde012a02ac03b176501260cb80e70f6500ee007866f12ea00ec035825d00f500ee035808b04ba00ec0d3823d05ca389a01dc037003a09743378541008a01b41c0804900ea06c40508093017626f201bc08b029a007c6f98055034600dc02286070b8a00ec6bf80f080c709740d34055803e022c6cd8025006f19bc4ba402585a600da00fc05f0cf6099c00f805f049e01ac780401f803a150402f8539103e2ffc04380410792097454a81c9095a17641a5815c801f1504006c169003e003c045804500b604e41de801b0a7216ec3c985bd1aea06b42ce8ecd109e209c1d8802505c600346bf821b03a2135c3ee845709ee01541c080ef0202085202ac9f100aa074c11a401f803e01042dd85970b3a011402d808b037235d40d685bd001e04e41de801b03aa021c00b85790afa1f746c6837f007b014c0dd815f1351007e022808b1aea06b42de8793077a006c429817d0afa00f2007c045077a04e40458f8701060e9c063825d00c63a4c02d800f003d020e00b812b0105007e02d83f70b7a0ef42d4807107c200940d98975003e269a063c05b082d020e02d85a90a720b6c609800f0fc2087c42a84ad096212bc0638d05152a03a41cc8bf4804b00942118d75035a16f400d802506be1f72012c18d08c1007e5d6853907ee07cc33b86790c3e0e6407a8cc118ea33246428c5505f6007a00ac041010e01d40418d5903a2059c00a8251004903d626c80e9895e12c463940e5820a067202bc8b1101a002a00fc0fb00ad006600d801f00320e7a06ec0430cc103660938119005d03565f9839918d1034e00d80e506d20862061c17d0a8e01ac0c7407d824e048c15f82b9150d009e0008bb700fa009c000407d8186034c00d84a500fa000401985e500fe04842ba837b015220840c0407d894a04d46dc807d0b0d030e27184e90b66097c00a82530185034e1b38170817b04744d44095916608dc04a40b9868625d2059c3670379028e055801b00b602cc12e8541080608742dd8795076a00040998b250df6039c67080a30ca902ce171825d034202cc2cd883680cf019c32940ab8156047a056c447028102ae056857901560362056c2ef129602ac21388911446078c50480130172034a055c47f023d00ae2c0802b0001028e5ab83bb0b3a1e22033c27303120a5a010c16d1c6605c402280670042006c04087b704be093c1b380451b16116c122811e80430efc0f2802080cf011441381711c66097c03383b31a162ea40564067808a097c0b888531b16209c71983bf00d60ea4212806704b63d1c262402184be01ac10181ee802b000404080a3000201fc04080630036372c00a881d01550056271800100c6006c00a822f17520c0200ac4e9013e139c271800100c6372c00d80bd003e03740108f3b002a154406d82f0817b000403f8081016b006c1cf40a38002018c03f80a300363564055c735003e0e7a051cdcb03a1027e0978144805700ac2de4025849200941b4825a80a30694749404d8082020c120861c8097091c1a240278a8206f2011c21f00e9002e04f88fd0016008c04f8403004e064445080a314c6027c47e804b14ee0ecc6c58a6b086a113c06a83fb14e9012e0c880c903b211cc2228c3508ee036438a83ef0c8e30c40ff402381d229ea005c00b08fe009c0c888a1014603240118a6f013e23f40268a6314fa11240a18b07186a113c53a82e914d60ecc18d804b113202aa026c04d0b0228fc013809f11fa04646c583ef189d013604f8001176e16f2005c09f11fa009c0ec8a63004629bc0a187ff14ee111407a810914fa398430988030e261c3c08b81150cb61a846fa800b017a0bcc2e18e8319ee05d43a98e99009a1cfa005c1d91cc21c4c32d8df50e221b5438786f70e921bc44018115022e184c222858d0326157c73c8e451f1e01441a784af021e0f44376872900161adc24280b506260dcc1ce410f9be219441b782fe821304ec07aca77004e298c222802314de027c47e81430232370a013c01d00f20bac0138a3e81d30b144d940bd949a02f41708a3e817b027c47e81371e2d027e0748a7b114202f418b807908fe29f40118a6f1e8e298c0518a7501ea38cc52382f5028e0ba453583b3009613cc04f82da81d3228405e831700f2018c06480a3136600040158d7503aa) (ReplayFast.packedGroup 6 0x5c00f8017001600440168039005e003c0f180bb05ca00ec0ba84331aed00be00b8513001500b600b800b08fe144c0074017802e143428888fb08fe240200bc51101ee0bbc00880f30192005c2868511120201e447c844508aa30d200bc1590022159c38885c901e61332008c86b008614440934005800a11fc02440099aea009c3c24005802200cc44b800511e200f40248011001201e40198897002e00dc68f87110b92029451d802d099900260088191005e0122002c0490012015400888b30066225c00b80370c3201e44d084d1005a03240498c370226001201bc037032200cc008802f1486110c51c403d916601cc4d04037802200cc03c8445002228e2017c2ef00f1005e0058011806600bc0c880110a1e005c45a8309154d005e00b88ab05ca005c4538011005e06440198263027d005e00b8033005e029445980b7000201b4050401785ca00cc0088619005e064400b8275154d005e45388ad16361c442e484cd1cf6042a008c02f0322014c01b803303ba000403680ad01da005c32182e50b9200f46ef8033088a0042017c02f007e0bbc00b8513002100be017805585de0122017c511005d00ce51e81630065008602a80d10042100a011c01d00460d241b1809b00ce087c2d58ec9199d019e04d80668047007404d85bd06920d8c0118067999a2f5476482431eda0d0c64340638c2a2c5202dc7411a8a107a02bc2490019001600280ce80a7001402b404f800a02aa005c005001501260028096808b001408f4043800a21d201fc00512e500f60028a8a8077001448c4039800a24ca01bc005116100ce0028aa4803f00144684017800a2ab2009c005078500460028a9c801f001449b400d800a097a004c005031a02cc000400787820016000825d006e003c009801d000a2c94047804f05c208e44ba4005802609740028007076a0d9c1b18009008a003401b80111026069c02480eb05c200cc0a781490606007c06680a28023001c040800f0a7e0974002835d06ce0d8c0048045001a00dc01d816d00720b840088059002e12ac1f483ef1d0e00f201cc13505e1005e040825d006e0224170805900c6016c3bf87988027003c00e8007043a001c1b385bb001a04cc0378fc7000a002426b807d010201fc10780b4801f001c1b1800d006e1db2006c00f076a0032007c00d03ae000400683b90a82003c004803f003a004c021800f001a005c1dc80370a8200fc004803900fe01ec00983f7065638cc0ea4043806e087c1d64013806e004c0e1811b186900fe004806d005e00341dc800f06d6226c52d80cb018a09745184017801a15040078001008a002403c80cb007e0004022800f001201e40658b25070a1244036854106d600dc12e8a9507ee005a01cc00d003a000403683b90a8200e4007836b00f2001412e80cb002e3db40838a951622130c17382f0802f22144d580c5133d003e038803712e900360008007803a005c02283bd0a56003c0068009000e010c020817d00da00dc12e80c3011a3a4c170827b0532009c1fb8052802f003c00680170186058200bc017001200bc007800d008a29840ee8a65017a080452e40178012001c0208ef90115001e2a0808700be01b401b853900ce01141de852b002e0034007825d000a030c2a38079000e0b8402983f70fda0352029c0750236221405089b0800f01ac0be8db7012a1dfc1c3805308c2389c00340178a56005a033c08700be0914007883b006e01d408d809e807f00fc09340478af2011a01fc3b5001200bc022806d1136298452d8d090c8e1c546a98e6114ca0634533403180620324000803f1f0a03441e083c30d8a019c0f8809c81bb00a400040d7817e067206aca6114ce226c23d8a4a8187030c71984028187030c201405580aa100a061c5d5008201ac043854703561f140aa8557064d015602a803302dd0156061846d008a01541df40c3808a0efc6c580410356011418b844f01860b640df40478bd6011c13640cf816605c200cc14d036900460088018819b033c03b40cb83ba076c44f40c7964a054433040a784ae0672051c02d1166027e4078c14812706640e0879c8007027c097800302e100a62a080b28037006c014406f803601ba044c01b0279020e00d812080f7006c0534069803603e2033c01b0249018e00d80ca80b7006c03440558036038a023c01b019900ee00d87b6806b006c143401f9ce210c2002c25d006a00dc17682e500ca17940028281000206945928239003e0072002c001006a15e412e82e505da17a40228037007600142018b2506c608e40238975066500ee01a857904ba0b941768037034e25d407e40358a8200ec17782ed04ba0b9401b80010b7a018c02a804112ea00d43c680c2806b0004020801b03da00cc2de80370bb614e400c8121036a023460a8cb118fe00d4192839307ae040c0774055807616f4172806305de0bb401b8e3300ce01dc0168c1512ea023201dc2ed007601541fe82e5006e000420186fb164a0ed402d80770f1a02241c1876c80b714fc30240558f1a0b9417780010df62c940c780dc80770bb400082ef1b8d00e60048000806f0004018c0c90013002400e4003806e01fc1a48009000604bc2d484e9076a07441b1805b00720fdc60980d51e7e342c4198b5e8013000c01b82eb008a0024171800f00fe13a41da81d10b7a))) (q (ReplayFast.packedGroup 4 0x66006824900260d0c0608031003a087c014802f1849004e0608031002600a410a83f7048e1bfa009c0c10031003e12a800f0df62c9401880131b2a01046c9805d00c20a4400e802b02aa084417080c702d602640a587a28027003c04583490062007400d8013043e09f40138bb117a9006e00e821f001e09f4018801b004e03bc6128343190a015c38c401b8116004e0148022801f0014007801304aa006c04d801c8037365400cc02901dd004e0458363009a009c0078005003a087c0b9400f809a0014018800f0052007410f8289066d003e00286fb001e004c00e821f04fe026c01382e306163132009c00505120072007c00501b2001437d801d043e09fc04d8027032a035c626400b808a11fc177811b00260064176800b001e007200cc47f0af2011c0e1800105ca0bb400c801b00461d641b2401985da001408880410262009472a82fd000a001c6cd814d0032037c0328ee3005900de06f8e5480670d2400f402f8e323212016c04b07920a344194021848e2f9a00fc0210025001e1a1800712e90046121827f05123102003c011022203440008ab51c660244003401b853201dc002401780be01046c9801b010d00460008fb50171003e0028da90109002e0938017005e003c016803900161114177801e8017005c017800f05de) (q (ReplayFast.packedGroup 3 0x8470c80108007007c00785a901ba000c005807f002a0032001c01f01ba16f40c680090026002c001800d05e203fc06d4013801e0bb4022400b8016003e007821f0039003e00c817d00d6004c13e800f004600d400b81cd06323cc400e82110035008e00e801902fa004c13e800f042209fc144809b004e30fc62680bf014e016200cc01304fa003c00e821f04fe0a2400c809b004e03fc62640198062003c060801304fa007410f821104fe01fc0b38019003600dc0548367059203bc5fc8d4b18c1006e13f8265004e319a00cc34904fa02fc1a1802901ca014463e8c8f181e092402d40138032004c003803317a9) (ReplayFast.packedGroup 2 0x1003e0d8c0098005003e01b400e827f0692003c00180090082002c03f8167001a00441328e97002a001c6798c8c802b001403a82b7009e034c6cd89df0362018c4f1401182ce01fc0588041020a029c01b81e9004a020c0708069015d00260018013000a0074144827f0136002c71980ff011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22912 : (runProg 6 (evenMask 217) (s22912,get4 s22912 0) p22912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h18 h44 h54 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have u118 := (R u54 Z2753 54)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4304 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R (R Z5277 u84 84) u102 102),Z936,Z936⟩,⟨Z2204,Z6937,Z2204,Z2204⟩,(R u127 Z3253 127)⟩,⟨⟨Z182,(R (R Z4759 u72 72) u102 102),Z182,Z182⟩,⟨Z1291,(R Z5422 u102 102),Z1291,Z1291⟩,⟨(R u49 Z2515 49),(R (R (R Z7429 u44 44) u92 92) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3496⟩,⟨⟨(R u65 Z434 65),(R Z4951 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6019,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2739 113),Z3741⟩,⟨⟨(R u79 Z646 79),Z5153,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1918 u102 102),Z6615,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u106 Z3007 106),(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4374,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z986 18),(R Z5306 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2319,(R (R Z6996 u44 44) u108 108),Z2319,Z2319⟩,Z3321⟩,⟨⟨(R u65 Z226 65),(R (R Z4796 u72 72) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1366,(R Z5558 u102 102),Z1366,Z1366⟩,⟨(R u113 Z2538 113),(R (R Z7623 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩,⟨⟨(R Z484 u42 42),Z5020,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1770,Z6148,Z1770,Z1770⟩,(R u63 Z2815 63),Z3771⟩,⟨⟨(R Z697 u30 30),(R (R Z5194 u84 84) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1998 u40 40),Z6715,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 Z3057 127),(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4608 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1082 18),(R Z5338 u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2358,Z7069,Z2358,Z2358⟩,Z3392⟩,⟨⟨Z272,(R (R Z4875 u72 72) u102 102),Z272,Z272⟩,⟨Z1409,Z5779,Z1409,Z1409⟩,⟨(R u113 Z2634 113),Z7738,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3645⟩,⟨⟨(R u15 Z518 15),(R Z5063 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1813,Z6411,Z1813,Z1813⟩,(R u104 (R u88 Z2904 88) 104),Z3847⟩,⟨⟨(R u15 Z732 15),(R Z5220 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),(R (R Z6774 u44 44) u108 108),(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,(R u63 Z3127 63),(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4714,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R (R Z5386 u86 86) u102 102),Z1235,Z1235⟩,⟨(R Z2398 u102 102),Z7304,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3445⟩,⟨⟨(R u79 Z343 79),(R Z4929 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z5859,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,Z2678,Z3686⟩,⟨⟨(R Z587 u44 44),(R Z5083 u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u104 Z1856 104),Z6547,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2969,Z3885⟩,⟨⟨(R u15 Z765 15),(R Z5241 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2168 106),(R (R Z6875 u44 44) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R Z3200 u30 30),(R Z4258 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4312 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),(R (R Z5282 u84 84) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2230,Z6945,Z2230,Z2230⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z191 u84 84),(R (R Z4771 u72 72) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u18 Z1302 18),(R Z5523 u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u113 Z2526 113),(R (R (R Z7573 u44 44) u92 92) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3521⟩,⟨⟨(R u65 Z446 65),Z4966,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,(R (R Z6083 u44 44) u108 108),Z1712,Z1712⟩,(R Z2750 u118 118),Z3747⟩,⟨⟨(R u79 Z658 79),(R Z5161 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1923,Z6659,Z1923,Z1923⟩,Z3018,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,(R Z5310 u84 84),Z1026,Z1026⟩,⟨Z2341,(R (R Z7004 u44 44) u108 108),Z2341,Z2341⟩,Z3326⟩,⟨⟨(R u65 Z237 65),(R Z4816 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5583,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2575 113),(R (R (R Z7647 u44 44) u92 92) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨(R u106 Z489 106),(R Z5026 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1783,Z6156,Z1783,Z1783⟩,(R u127 Z2837 127),Z3794⟩,⟨⟨(R u94 Z705 94),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 Z2006 104),Z6722,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3071,Z4136⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4620 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,(R Z5350 u86 86),Z1129,Z1129⟩,⟨Z2368,Z7098,Z2368,Z2368⟩,Z3397⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4904 u84 84),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1447,(R Z5792 u102 102),Z1447,Z1447⟩,⟨Z2647,Z7756,Z2647,Z2647⟩,Z3654⟩,⟨⟨(R u79 Z539 79),(R Z5069 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1818,Z6435,Z1818,Z1818⟩,(R u49 Z2929 49),Z3860⟩,⟨⟨(R u15 Z741 15),(R Z5225 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2096,(R (R Z6788 u44 44) u108 108),Z2096,Z2096⟩,(R u127 Z3152 127),(R Z4214 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4734 u72 72) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1248,(R Z5392 u86 86),Z1248,Z1248⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7333 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3456⟩,⟨⟨(R Z374 u24 24),(R Z4934 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1536 94),Z5872,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2690,Z3701⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5087 u86 86),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1868 u108 108),Z6555,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2989 u42 42) u50 50),(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5246 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2172 106),Z6891,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u94 Z3222 94),(R Z4274 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4334 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z972 18),(R Z5290 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2238 u108 108),(R Z6972 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z200 1),(R (R Z4781 u72 72) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 Z1320 94),Z5547,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2530 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3540⟩,⟨⟨(R u65 Z452 65),Z4976,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1735 u50 50),Z6112,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u54 Z2769 54),Z3759⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨Z1933,(R (R Z6676 u44 44) u108 108),Z1933,Z1933⟩,(R u63 Z3035 63),(R Z4060 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1048 u17 17),(R (R Z5318 u86 86) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2345,Z7012,Z2345,Z2345⟩,Z3342⟩,⟨⟨Z247,(R Z4823 u72 72),Z247,Z247⟩,⟨(R Z1393 u95 95),Z5611,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2598 49),(R (R (R Z7662 u44 44) u92 92) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3632⟩,⟨⟨Z499,Z5047,Z499,Z499⟩,⟨Z1788,Z6256,Z1788,Z1788⟩,(R u127 Z2847 127),Z3814⟩,⟨⟨Z715,(R (R Z5204 u84 84) u86 86),Z715,Z715⟩,⟨Z2029,Z6733,Z2029,Z2029⟩,(R Z3096 u44 44),Z4170⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4646,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1158 88),(R Z5377 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2377,Z7129,Z2377,Z2377⟩,Z3417⟩,⟨⟨(R u15 Z305 15),Z4918,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1471 u30 30),(R Z5808 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2665,Z7763,Z2665,Z2665⟩,Z3670⟩,⟨⟨(R u79 Z550 79),(R Z5073 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1834,(R Z6464 u92 92),Z1834,Z1834⟩,(R u113 Z2943 113),Z3868⟩,⟨⟨(R u79 Z751 79),(R Z5230 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2108 u42 42),(R (R (R Z6824 u44 44) u92 92) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3163 127),(R (R Z4220 u84 84) u102 102)⟩⟩,⟨⟨⟨Z154,(R (R Z4742 u72 72) u102 102),Z154,Z154⟩,⟨Z1273,(R Z5406 u86 86),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7342 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3464⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4938 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5991,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,(R Z2697 u84 84),Z3719⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5111,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1880,(R (R Z6584 u44 44) u108 108),Z1880,Z1880⟩,(R u106 Z2994 106),(R Z3994 u72 72)⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u50 50),(R (R Z5268 u84 84) u102 102),(R (R u18 (R Z886 u17 17) 18) u50 50),(R (R u18 (R Z886 u17 17) 18) u50 50)⟩,⟨(R u106 Z2182 106),Z6917,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3235 63),(R Z4282 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,(R Z5302 u84 84),Z979,Z979⟩,⟨Z2300,(R Z6979 u92 92),Z2300,Z2300⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z212 1),(R (R Z4789 u72 72) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5554 u102 102),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u113 Z2534 113),Z7608,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨Z471,Z4999,Z471,Z471⟩,⟨(R u106 Z1753 106),Z6131,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2806,Z3763⟩,⟨⟨Z693,Z5186,Z693,Z693⟩,⟨(R u54 Z1943 54),(R (R Z6688 u44 44) u108 108),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u127 Z3049 127),Z4116⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4512,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1070 u86 86),(R (R Z5331 u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2351,(R (R Z7030 u44 44) u108 108),Z2351,Z2351⟩,Z3359⟩,⟨⟨Z262,(R (R Z4859 u72 72) u102 102),Z262,Z262⟩,⟨Z1402,(R Z5756 u102 102),Z1402,Z1402⟩,⟨(R u113 Z2623 113),(R (R (R Z7681 u44 44) u92 92) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3639⟩,⟨⟨(R u106 Z504 106),(R (R Z5057 u84 84) u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1800,Z6280,Z1800,Z1800⟩,Z2859,Z3830⟩,⟨⟨(R u15 Z726 15),(R Z5208 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2073 104),Z6740,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R (R Z3120 u92 92) u108 108) u128 128),Z4186⟩⟩,⟨⟨⟨Z113,Z4696,Z113,Z113⟩,⟨Z1167,(R Z5381 u86 86),Z1167,Z1167⟩,⟨Z2384,(R (R Z7163 u44 44) u108 108),Z2384,Z2384⟩,Z3433⟩,⟨⟨(R u15 Z318 15),(R Z4924 u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1481 94),Z5823,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2669 u50 50),(R (R Z7843 u44 44) u108 108),(R Z2669 u50 50),(R Z2669 u50 50)⟩,Z3680⟩,⟨⟨Z562,(R Z5078 u86 86),Z562,Z562⟩,⟨Z1848,(R Z6483 u92 92),Z1848,Z1848⟩,(R u113 Z2956 113),Z3880⟩,⟨⟨(R u15 Z759 15),(R Z5234 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z2115 106),Z6848,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3175,(R Z4250 u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z4751 u72 72) u84 84),Z161,Z161⟩,⟨Z1286,(R Z5413 u86 86),Z1286,Z1286⟩,⟨(R Z2477 u44 44),(R (R Z7389 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3489⟩,⟨⟨(R u1 Z414 1),(R Z4947 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6011 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u54 (R u49 Z2706 49) 54),Z3735⟩,⟨⟨(R u15 Z633 15),(R Z5118 u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1894,Z6607,Z1894,Z1894⟩,(R u106 Z3003 106),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z917,(R Z5273 u84 84),Z917,Z917⟩,⟨(R (R u106 Z2186 106) u108 108),Z6929,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u63 Z3241 63),(R Z4298 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4306 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u17 17),(R (R Z5279 u84 84) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2212 u44 44),(R (R Z6941 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4764 u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u18 Z1296 18),Z5429,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u49 Z2518 49),(R Z7433 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3498⟩,⟨⟨(R u65 Z437 65),Z4952,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6063,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2743 113),Z3742⟩,⟨⟨(R u79 Z648 79),(R Z5157 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1919 u102 102),Z6628,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u106 Z3008 106),(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z990,(R Z5307 u84 84),Z990,Z990⟩,⟨Z2326,Z6997,Z2326,Z2326⟩,Z3322⟩,⟨⟨(R u65 Z227 65),(R (R Z4797 u72 72) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z5577,Z1381,Z1381⟩,⟨(R u113 Z2540 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3591⟩,⟨⟨(R Z485 u42 42),(R Z5021 u102 102),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1771,(R (R Z6151 u44 44) u108 108),Z1771,Z1771⟩,(R u63 Z2824 63),Z3773⟩,⟨⟨Z702,(R (R Z5195 u84 84) u86 86),Z702,Z702⟩,⟨(R Z2001 u40 40),Z6716,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3062 127),(R Z4128 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4610 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u54 (R u18 Z1083 18) 54),(R Z5339 u86 86),(R u54 (R u18 Z1083 18) 54),(R u54 (R u18 Z1083 18) 54)⟩,⟨Z2362,(R Z7070 u92 92),Z2362,Z2362⟩,Z3393⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4890 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1410,Z5787,Z1410,Z1410⟩,⟨(R u113 Z2635 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3647⟩,⟨⟨(R u15 Z519 15),(R (R Z5064 u84 84) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1814,Z6412,Z1814,Z1814⟩,Z2912,Z3848⟩,⟨⟨(R u15 Z735 15),(R Z5221 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R (R Z2082 u72 72) u102 102) 104),Z6776,(R u104 (R (R Z2082 u72 72) u102 102) 104),(R u104 (R (R Z2082 u72 72) u102 102) 104)⟩,(R u63 Z3128 63),(R Z4199 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z5387 u86 86) u102 102),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7320 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3451⟩,⟨⟨(R u79 Z344 79),(R Z4931 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5863,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,Z2681,Z3688⟩,⟨⟨(R Z588 u44 44),(R Z5084 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 Z1857 104),Z6548,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2972,Z3915⟩,⟨⟨(R u15 Z767 15),(R Z5243 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2169 106),(R (R Z6877 u44 44) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3209,(R Z4260 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4314,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z966 u84 84),(R (R Z5283 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2235,(R Z6959 u92 92),Z2235,Z2235⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4774 u72 72) u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u18 Z1303 18),Z5529,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u113 Z2527 113),(R Z7574 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3524⟩,⟨⟨(R u65 Z447 65),Z4969,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1725,(R (R Z6084 u44 44) u108 108),Z1725,Z1725⟩,(R u54 Z2761 54),Z3749⟩,⟨⟨(R u79 Z659 79),(R Z5162 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u54 Z1930 54),Z6660,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u63 Z3023 63),(R Z4054 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4478 u102 102),Z35,Z35⟩,⟨Z1031,(R Z5311 u84 84),Z1031,Z1031⟩,⟨Z2342,Z7005,Z2342,Z2342⟩,Z3327⟩,⟨⟨(R u65 Z238 65),(R (R Z4817 u72 72) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5584,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7648 u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3596⟩,⟨⟨(R u106 Z492 106),(R Z5027 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1785,Z6159,Z1785,Z1785⟩,(R u127 Z2840 127),Z3799⟩,⟨⟨Z706,(R (R Z5200 u84 84) u86 86),Z706,Z706⟩,⟨(R u104 Z2007 104),(R (R Z6726 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3086,Z4138⟩⟩,⟨⟨⟨Z88,Z4634,Z88,Z88⟩,⟨(R Z1153 u24 24),(R (R Z5354 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2369 u42 42),(R (R Z7102 u44 44) u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3399⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4905 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1468 u30 30),(R Z5802 u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2652,(R (R Z7759 u44 44) u108 108),Z2652,Z2652⟩,Z3661⟩,⟨⟨(R u79 Z543 79),(R Z5070 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1821,(R Z6455 u92 92),Z1821,Z1821⟩,(R u49 Z2930 49),Z3861⟩,⟨⟨(R u79 Z747 79),(R (R Z5226 u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2104 u42 42),Z6810,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3153 127),(R Z4215 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4735 u72 72) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1259 u17 17),(R Z5394 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7338 u44 44) u92 92) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3458⟩,⟨⟨(R Z375 u40 40),(R Z4935 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R (R Z5934 u44 44) u108 108),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,Z2694,Z3703⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5093 u102 102),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1871,Z6559,Z1871,Z1871⟩,(R (R Z2990 u42 42) u50 50),(R (R Z3986 u72 72) u86 86)⟩,⟨⟨(R u18 Z875 18),(R (R Z5249 u84 84) u102 102),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R u106 Z2179 106),Z6893,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R (R Z3224 u118 118) u128 128),(R (R Z4278 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4336 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z973 18),(R Z5299 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2240 u108 108),(R Z6974 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z4782 u72 72) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1321 94),Z5548,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2531 113),Z7601,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3542⟩,⟨⟨Z459,Z4981,Z459,Z459⟩,⟨(R (R Z1736 u42 42) u50 50),Z6119,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u54 Z2773 54),Z3760⟩,⟨⟨Z682,Z5179,Z682,Z682⟩,⟨(R u54 Z1934 54),(R (R Z6679 u44 44) u108 108),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u63 Z3036 63),Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4504,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,(R Z5319 u86 86),Z1063,Z1063⟩,⟨Z2347,Z7015,Z2347,Z2347⟩,Z3345⟩,⟨⟨Z251,(R Z4824 u72 72),Z251,Z251⟩,⟨Z1396,Z5643,Z1396,Z1396⟩,⟨(R u49 Z2610 49),(R (R (R Z7673 u44 44) u92 92) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3633⟩,⟨⟨(R u106 Z500 106),Z5051,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1789,Z6263,Z1789,Z1789⟩,(R u127 Z2849 127),Z3823⟩,⟨⟨(R u94 Z716 94),(R (R Z5205 u84 84) u86 86),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z2061 104),Z6735,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3099,Z4174⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4648,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1159 88),(R Z5378 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2378,(R (R Z7132 u44 44) u108 108),Z2378,Z2378⟩,Z3418⟩,⟨⟨(R u15 Z308 15),(R (R Z4921 u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1478 94),(R Z5809 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2666,(R (R Z7788 u44 44) u108 108),Z2666,Z2666⟩,Z3671⟩,⟨⟨(R u79 Z551 79),(R Z5074 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R (R Z6473 u44 44) u92 92) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,(R u113 Z2946 113),Z3874⟩,⟨⟨(R u79 Z753 79),(R Z5231 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z2110 106),(R Z6825 u92 92),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3164 127),(R Z4222 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4746 u72 72),Z158,Z158⟩,⟨Z1282,(R Z5408 u86 86),Z1282,Z1282⟩,⟨Z2454,Z7353,Z2454,Z2454⟩,Z3465⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4939 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5995,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2698 u84 84),Z3721⟩,⟨⟨Z618,Z5112,Z618,Z618⟩,⟨Z1881,Z6587,Z1881,Z1881⟩,Z2995,(R Z3996 u72 72)⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u50 50),(R Z5269 u84 84),(R (R u18 (R Z887 u17 17) 18) u50 50),(R (R u18 (R Z887 u17 17) 18) u50 50)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6920 u92 92),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u63 Z3236 63),(R Z4290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5303 u84 84),Z980,Z980⟩,⟨Z2305,(R Z6981 u92 92),Z2305,Z2305⟩,Z3317⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R Z5555 u102 102),Z1341,Z1341⟩,⟨(R u113 Z2535 113),Z7611,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨Z473,Z5017,Z473,Z473⟩,⟨(R u106 Z1758 106),Z6132,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u63 Z2808 63),Z3764⟩,⟨⟨(R Z694 u30 30),Z5189,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u54 Z1944 54),Z6691,(R u54 Z1944 54),(R u54 Z1944 54)⟩,(R u127 Z3050 127),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4554 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R Z5335 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2352,Z7031,Z2352,Z2352⟩,Z3372⟩,⟨⟨Z263,(R (R Z4868 u72 72) u102 102),Z263,Z263⟩,⟨Z1403,(R Z5757 u102 102),Z1403,Z1403⟩,⟨(R u113 Z2624 113),(R Z7682 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3641⟩,⟨⟨Z506,(R Z5058 u84 84),Z506,Z506⟩,⟨Z1808,Z6311,Z1808,Z1808⟩,(R (R Z2884 u24 24) u40 40),Z3831⟩,⟨⟨(R u15 Z728 15),(R Z5212 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6743 u44 44) u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,(R (R (R Z3122 u92 92) u108 108) u128 128),Z4188⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4700,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1181 u95 95),(R (R Z5382 u86 86) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2386 106),(R (R Z7164 u44 44) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3434⟩,⟨⟨(R u15 Z320 15),(R Z4925 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 Z1482 94),Z5853,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2670 u50 50),(R (R Z7845 u44 44) u108 108),(R Z2670 u50 50),(R Z2670 u50 50)⟩,Z3682⟩,⟨⟨Z565,(R (R Z5079 u86 86) u102 102),Z565,Z565⟩,⟨(R u104 Z1850 104),Z6536,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u113 Z2958 113),Z3881⟩,⟨⟨(R u15 Z760 15),(R Z5237 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z2116 106),(R (R Z6851 u44 44) u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3177,(R Z4252 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4752 u72 72) u86 86),Z164,Z164⟩,⟨Z1287,(R Z5415 u86 86),Z1287,Z1287⟩,⟨(R Z2478 u40 40),Z7392,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3491⟩,⟨⟨(R u1 Z415 1),(R Z4948 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6012 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u54 (R u49 Z2707 49) 54),Z3737⟩,⟨⟨(R u15 Z634 15),(R Z5129 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1896,Z6608,Z1896,Z1896⟩,Z3004,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z922,(R Z5274 u84 84),Z922,Z922⟩,⟨(R u106 Z2187 106),Z6931,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u63 Z3242 63),(R Z4300 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4308 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u17 17),(R (R Z5280 u84 84) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z2214 u44 44),Z6942,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4768 u72 72) u84 84) u86 86),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u18 Z1297 18),Z5511,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u49 (R Z2524 u17 17) 49) u50 50),Z7450,(R (R u49 (R Z2524 u17 17) 49) u50 50),(R (R u49 (R Z2524 u17 17) 49) u50 50)⟩,Z3505⟩,⟨⟨(R u65 Z440 65),(R Z4957 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6072,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2744 113),Z3745⟩,⟨⟨(R u79 Z656 79),(R Z5159 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1920 u102 102),(R (R Z6655 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u106 Z3010 106),(R Z4040 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4420,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z5308 u84 84),Z1023,Z1023⟩,⟨Z2329,Z6998,Z2329,Z2329⟩,Z3324⟩,⟨⟨(R u65 Z232 65),(R (R Z4804 u72 72) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z5581,Z1382,Z1382⟩,⟨(R u113 Z2569 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3593⟩,⟨⟨Z486,(R Z5024 u102 102),Z486,Z486⟩,⟨Z1773,(R (R Z6152 u44 44) u108 108),Z1773,Z1773⟩,(R u63 Z2826 63),Z3774⟩,⟨⟨(R u94 Z703 94),(R (R Z5196 u84 84) u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2002 u40 40),(R Z6719 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3063 127),Z4130⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4612 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u54 Z1086 54),(R (R Z5343 u86 86) u102 102),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2363,(R Z7095 u92 92),Z2363,Z2363⟩,Z3394⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4894 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1414,(R Z5790 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2636 113),Z7744,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3649⟩,⟨⟨(R u15 Z530 15),(R Z5067 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1815,(R (R Z6431 u44 44) u108 108),Z1815,Z1815⟩,(R u49 Z2920 49),Z3854⟩,⟨⟨(R u15 Z737 15),(R Z5222 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2083,(R Z6781 u92 92),Z2083,Z2083⟩,(R u63 Z3140 63),(R Z4200 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1239,(R (R Z5388 u86 86) u102 102),Z1239,Z1239⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7327 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z346 79),(R Z4932 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5864,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2684,Z3697⟩,⟨⟨(R Z590 u44 44),(R Z5085 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1860,(R (R Z6551 u44 44) u108 108),Z1860,Z1860⟩,Z2978,Z3959⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5244 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2170 106),Z6886,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u94 Z3210 94),(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R Z5284 u84 84) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2236 u108 108),Z6961,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R (R Z4775 u72 72) u84 84) u102 102),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1304,Z5530,Z1304,Z1304⟩,⟨(R u113 Z2528 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3536⟩,⟨⟨(R u65 Z449 65),(R Z4970 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1733 u42 42) u50 50),Z6087,(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,(R u54 Z2767 54),Z3756⟩,⟨⟨(R u79 Z660 79),(R Z5163 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,Z6663,Z1931,Z1931⟩,(R u63 Z3024 63),(R Z4056 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4482,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z5312 u84 84),Z1032,Z1032⟩,⟨Z2343,Z7006,Z2343,Z2343⟩,Z3331⟩,⟨⟨(R u65 Z239 65),(R Z4821 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5585,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2594,(R Z7649 u92 92),Z2594,Z2594⟩,Z3613⟩,⟨⟨Z496,(R Z5028 u102 102),Z496,Z496⟩,⟨Z1786,(R Z6248 u92 92),Z1786,Z1786⟩,(R u127 Z2841 127),Z3810⟩,⟨⟨(R u94 Z707 94),(R (R Z5202 u84 84) u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 Z2009 104),Z6727,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R Z3092 u44 44),Z4142⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4636,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1154 u24 24),(R Z5360 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2370 u42 42),Z7104,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3412⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4912 u102 102),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1469 u30 30),(R Z5803 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2654,(R (R Z7760 u44 44) u108 108),Z2654,Z2654⟩,Z3665⟩,⟨⟨(R u79 Z544 79),(R Z5071 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1822,(R Z6456 u92 92),Z1822,Z1822⟩,(R u49 Z2932 49),Z3863⟩,⟨⟨(R u79 Z748 79),(R Z5227 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2105 u42 42),(R (R Z6813 u44 44) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3154 127),(R Z4216 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4737 u72 72),Z141,Z141⟩,⟨(R Z1260 u17 17),(R Z5403 u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7339 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3460⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4936 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5957,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,(R Z2695 u84 84),Z3706⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5106 u102 102),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1873,Z6568,Z1873,Z1873⟩,(R (R Z2991 u42 42) u50 50),(R (R Z3988 u72 72) u86 86)⟩,⟨⟨(R u18 Z876 18),(R Z5254 u84 84),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u106 Z2180 106),(R (R Z6896 u44 44) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u63 Z3232 63),(R (R Z4279 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4346,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u18 Z974 18),(R Z5300 u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2241,(R (R (R Z6977 u44 44) u92 92) u108 108),Z2241,Z2241⟩,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z206 1),(R (R Z4783 u72 72) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1324,Z5549,Z1324,Z1324⟩,⟨(R u113 Z2532 113),Z7604,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3543⟩,⟨⟨Z460,Z4989,Z460,Z460⟩,⟨(R (R Z1737 u42 42) u50 50),Z6120,(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,(R u54 (R Z2776 u50 50) 54),Z3761⟩,⟨⟨Z689,Z5183,Z689,Z689⟩,⟨(R u54 Z1941 54),(R (R Z6680 u44 44) u108 108),(R u54 Z1941 54),(R u54 Z1941 54)⟩,(R u63 Z3037 63),Z4068⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4508,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1065,(R Z5327 u86 86),Z1065,Z1065⟩,⟨Z2348,(R (R Z7027 u44 44) u108 108),Z2348,Z2348⟩,Z3352⟩,⟨⟨Z256,(R Z4825 u72 72),Z256,Z256⟩,⟨Z1397,(R Z5663 u102 102),Z1397,Z1397⟩,⟨(R u113 Z2621 113),(R (R (R Z7678 u44 44) u92 92) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3635⟩,⟨⟨(R u106 Z501 106),Z5052,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1791,(R (R Z6275 u44 44) u108 108),Z1791,Z1791⟩,(R u127 Z2850 127),Z3826⟩,⟨⟨(R u94 Z717 94),(R (R Z5206 u84 84) u86 86),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u104 Z2062 104),(R Z6736 u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R (R Z3118 u108 108) u128 128),Z4180⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4678,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1161 88),(R Z5379 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2380 106),Z7134,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3420⟩,⟨⟨(R u15 Z309 15),(R Z4922 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 Z1479 94),(R Z5810 u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2667,(R (R Z7808 u44 44) u108 108),Z2667,Z2667⟩,Z3672⟩,⟨⟨(R u79 Z555 79),(R Z5075 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z6475 u44 44) u92 92) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R u113 Z2947 113),Z3875⟩,⟨⟨(R u79 Z755 79),(R Z5232 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 Z2112 106),(R Z6826 u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3165 127),(R Z4238 u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4748 u72 72),Z159,Z159⟩,⟨Z1283,(R Z5409 u86 86),Z1283,Z1283⟩,⟨(R (R Z2475 u40 40) u44 44),Z7359,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3467⟩,⟨⟨Z406,(R Z4942 u86 86),Z406,Z406⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5999,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2699 u84 84),Z3724⟩,⟨⟨(R u15 Z621 15),Z5113,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1892,Z6588,Z1892,Z1892⟩,(R u106 Z2997 106),(R Z3998 u72 72)⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u50 50),(R Z5271 u84 84),(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R u18 (R Z888 u17 17) 18) u50 50)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6923,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u63 Z3237 63),(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u18 Z984 18),(R Z5304 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2313,Z6992,Z2313,Z2313⟩,Z3318⟩,⟨⟨(R u65 Z221 65),(R (R Z4791 u72 72) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R Z5556 u102 102),Z1343,Z1343⟩,⟨(R u113 Z2536 113),(R (R Z7618 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩,⟨⟨(R Z482 u42 42),Z5018,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1761 u102 102),Z6139,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u63 Z2811 63),Z3765⟩,⟨⟨(R Z695 u30 30),Z5190,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1946 u40 40),Z6700,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u127 Z3051 127),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4590 u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1072 u86 86),(R Z5336 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2356,(R Z7056 u92 92),Z2356,Z2356⟩,Z3375⟩,⟨⟨Z267,(R (R Z4871 u72 72) u102 102),Z267,Z267⟩,⟨Z1404,(R Z5758 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2632 113),(R Z7684 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3642⟩,⟨⟨Z512,(R Z5059 u84 84),Z512,Z512⟩,⟨Z1811,(R (R Z6332 u44 44) u108 108),Z1811,Z1811⟩,(R u88 Z2892 88),Z3832⟩,⟨⟨(R u15 Z730 15),(R (R Z5213 u84 84) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z6764,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4704,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5384 u86 86) u102 102),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2387 106),(R (R Z7166 u44 44) u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3437⟩,⟨⟨(R u79 Z340 79),(R Z4927 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1483 94),Z5854,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2671 u50 50),Z3683⟩,⟨⟨Z579,(R Z5080 u86 86),Z579,Z579⟩,⟨(R u104 Z1851 104),Z6539,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2965,Z3882⟩,⟨⟨(R u15 Z762 15),(R (R Z5238 u84 84) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R (R Z6858 u44 44) u108 108),Z2135,Z2135⟩,(R u54 Z3188 54),(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z165,(R Z4754 u72 72),Z165,Z165⟩,⟨Z1288,(R Z5416 u86 86),Z1288,Z1288⟩,⟨(R (R Z2479 u40 40) u44 44),Z7420,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3493⟩,⟨⟨(R u1 Z424 1),(R Z4949 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6015,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2719 49),Z3738⟩,⟨⟨Z643,(R Z5148 u102 102),Z643,Z643⟩,⟨Z1897,(R (R Z6611 u44 44) u108 108),Z1897,Z1897⟩,(R u106 Z3005 106),(R Z4018 u72 72)⟩,⟨⟨Z925,(R Z5275 u84 84),Z925,Z925⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6934 u92 92),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u63 Z3244 63),(R Z4302 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4310 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R (R Z5281 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2229,Z6943,Z2229,Z2229⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4770 u72 72) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1298,(R Z5512 u102 102),Z1298,Z1298⟩,⟨(R u113 Z2525 113),(R (R Z7480 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R u65 Z441 65),Z4964,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6081 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2745 113),Z3746⟩,⟨⟨(R u79 Z657 79),(R Z5160 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1922 u102 102),(R (R Z6656 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3013,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z5309 u84 84),Z1025,Z1025⟩,⟨Z2330,Z7000,Z2330,Z2330⟩,Z3325⟩,⟨⟨(R u65 Z233 65),(R Z4814 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1387,Z5582,Z1387,Z1387⟩,⟨(R u113 Z2570 113),(R Z7644 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3594⟩,⟨⟨Z488,(R Z5025 u102 102),Z488,Z488⟩,⟨Z1774,Z6155,Z1774,Z1774⟩,(R u127 Z2834 127),Z3793⟩,⟨⟨Z704,(R (R Z5198 u84 84) u86 86),Z704,Z704⟩,⟨(R u104 Z2004 104),Z6721,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3068,Z4134⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4618 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u54 (R u18 Z1095 18) 54),(R Z5349 u86 86),(R u54 (R u18 Z1095 18) 54),(R u54 (R u18 Z1095 18) 54)⟩,⟨Z2364,Z7097,Z2364,Z2364⟩,Z3395⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4895 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1415 u32 32),(R Z5791 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2645,Z7747,Z2645,Z2645⟩,Z3651⟩,⟨⟨(R u15 Z531 15),(R Z5068 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1817,(R (R Z6432 u44 44) u108 108),Z1817,Z1817⟩,(R u49 Z2921 49),Z3858⟩,⟨⟨(R u15 Z739 15),(R Z5223 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2095,Z6785,Z2095,Z2095⟩,(R u127 Z3151 127),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4726,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1247,(R (R Z5389 u86 86) u102 102),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7329,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3455⟩,⟨⟨(R Z349 u72 72),(R Z4933 u84 84),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u94 Z1533 94),Z5865,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2687,Z3699⟩,⟨⟨Z593,(R Z5086 u86 86),Z593,Z593⟩,⟨(R u104 Z1863 104),(R (R Z6552 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R (R Z2986 u42 42) u50 50),(R Z3978 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5245 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2171 106),Z6888,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u94 Z3213 94),(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5288 u84 84),Z969,Z969⟩,⟨(R Z2237 u108 108),Z6968,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨Z194,(R (R Z4780 u72 72) u84 84),Z194,Z194⟩,⟨(R u18 Z1308 18),Z5546,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u113 Z2529 113),Z7594,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3538⟩,⟨⟨(R u65 Z450 65),Z4975,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1734 u42 42),Z6111,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u54 Z2768 54),Z3758⟩,⟨⟨Z669,(R Z5164 u102 102),Z669,Z669⟩,⟨(R u54 Z1932 54),(R (R Z6675 u44 44) u108 108),(R u54 Z1932 54),(R u54 Z1932 54)⟩,(R u63 Z3025 63),(R Z4058 u86 86)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4494,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1046 u17 17),(R Z5313 u86 86),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2344,(R (R Z7011 u44 44) u108 108),Z2344,Z2344⟩,Z3341⟩,⟨⟨Z244,(R Z4822 u72 72),Z244,Z244⟩,⟨(R (R Z1392 u92 92) u95 95),Z5586,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u49 Z2597 49),(R (R (R Z7655 u44 44) u92 92) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3620⟩,⟨⟨(R u106 Z498 106),Z5034,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1787,Z6255,Z1787,Z1787⟩,(R u127 Z2846 127),Z3813⟩,⟨⟨(R u94 Z714 94),(R (R Z5203 u84 84) u86 86),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 Z2010 104),Z6728,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R Z3094 u44 44),(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4640,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1156 88),(R (R Z5373 u86 86) u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2375 106),(R (R (R Z7113 u44 44) u92 92) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3413⟩,⟨⟨(R u15 Z302 15),Z4916,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1470 u30 30),(R Z5807 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2664,(R (R Z7762 u44 44) u108 108),Z2664,Z2664⟩,Z3666⟩,⟨⟨(R u79 Z545 79),(R Z5072 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1828,(R Z6463 u92 92),Z1828,Z1828⟩,(R u113 Z2940 113),Z3866⟩,⟨⟨(R u79 Z750 79),(R Z5229 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2107 u42 42),(R Z6819 u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3162 127),(R (R Z4218 u84 84) u102 102)⟩⟩,⟨⟨⟨Z146,(R Z4741 u72 72),Z146,Z146⟩,⟨Z1262,(R Z5405 u86 86),Z1262,Z1262⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7340 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3462⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4937 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5959,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R Z2696 u84 84),Z3716⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5110,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1879,(R (R Z6583 u44 44) u108 108),Z1879,Z1879⟩,Z2992,(R Z3990 u72 72)⟩,⟨⟨(R u18 Z881 18),(R Z5256 u84 84),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u106 Z2181 106),Z6898,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u63 Z3234 63),(R (R Z4280 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4354,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R Z5301 u84 84),Z978,Z978⟩,⟨Z2295,(R Z6978 u92 92),Z2295,Z2295⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z207 1),(R (R Z4785 u72 72) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1333 94),Z5550,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u113 Z2533 113),(R (R Z7607 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3553⟩,⟨⟨Z470,(R Z4993 u102 102),Z470,Z470⟩,⟨(R u106 Z1752 106),(R Z6123 u92 92),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u54 (R Z2778 u50 50) 54),Z3762⟩,⟨⟨(R Z692 u30 30),Z5184,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1942,(R (R Z6687 u44 44) u108 108),Z1942,Z1942⟩,(R u127 Z3045 127),Z4106⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4510,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1069,(R Z5330 u86 86),Z1069,Z1069⟩,⟨Z2350,(R (R Z7028 u44 44) u108 108),Z2350,Z2350⟩,Z3357⟩,⟨⟨Z261,(R (R Z4840 u72 72) u102 102),Z261,Z261⟩,⟨Z1398,(R Z5753 u102 102),Z1398,Z1398⟩,⟨(R u113 Z2622 113),(R (R (R Z7679 u44 44) u92 92) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3637⟩,⟨⟨(R u106 Z503 106),Z5055,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1796,(R (R Z6276 u44 44) u108 108),Z1796,Z1796⟩,(R u127 Z2852 127),Z3829⟩,⟨⟨(R Z719 u80 80),(R (R Z5207 u84 84) u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u104 Z2064 104),Z6739,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R Z3119 u92 92) u128 128),Z4184⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4694,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),(R Z5380 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2381 106),(R (R Z7140 u44 44) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3432⟩,⟨⟨(R u15 Z317 15),(R Z4923 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1480 94),(R Z5813 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2668 u50 50),(R (R Z7809 u44 44) u108 108),(R Z2668 u50 50),(R Z2668 u50 50)⟩,Z3675⟩,⟨⟨(R u79 Z557 79),(R Z5076 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 Z1845 104),(R (R (R Z6476 u44 44) u92 92) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2953 113),Z3879⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5233 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u106 Z2113 106),(R (R Z6843 u44 44) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3166 127),(R Z4248 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4749 u72 72),Z160,Z160⟩,⟨Z1285,(R Z5412 u86 86),Z1285,Z1285⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7388 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3488⟩,⟨⟨(R u1 Z411 1),(R (R Z4943 u86 86) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6007,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2700,Z3733⟩,⟨⟨(R u15 Z622 15),Z5114,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1893,Z6591,Z1893,Z1893⟩,Z3002,(R Z4002 u72 72)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u50 50),(R Z5272 u84 84),(R (R u18 (R Z889 u17 17) 18) u50 50),(R (R u18 (R Z889 u17 17) 18) u50 50)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6927 u44 44) u108 108),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u63 Z3238 63),(R Z4296 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4370,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z985 18),(R Z5305 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2318,Z6993,Z2318,Z2318⟩,Z3320⟩,⟨⟨(R u65 Z225 65),(R (R Z4795 u72 72) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1364,(R Z5557 u102 102),Z1364,Z1364⟩,⟨(R u113 Z2537 113),Z7620,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3582⟩,⟨⟨(R Z483 u42 42),Z5019,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,(R u63 Z2814 63),Z3769⟩,⟨⟨(R Z696 u30 30),(R (R Z5193 u84 84) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,(R u127 Z3056 127),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4592 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),(R Z5337 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2357,Z7065,Z2357,Z2357⟩,Z3380⟩,⟨⟨Z270,(R (R Z4872 u72 72) u102 102),Z270,Z270⟩,⟨Z1408,(R Z5760 u102 102),Z1408,Z1408⟩,⟨(R u113 Z2633 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3644⟩,⟨⟨(R u15 Z517 15),(R Z5060 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1812,Z6335,Z1812,Z1812⟩,(R u104 (R u88 Z2895 88) 104),Z3842⟩,⟨⟨(R u15 Z731 15),(R Z5218 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),(R Z6767 u92 92),(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,Z3124,(R (R Z4191 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4706,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z5385 u86 86) u102 102),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R u106 Z2393 106),(R Z7295 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3439⟩,⟨⟨(R u79 Z341 79),(R (R Z4928 u84 84) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1499 u95 95),Z5857,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R Z2673 u50 50),Z3684⟩,⟨⟨Z586,(R Z5082 u86 86),Z586,Z586⟩,⟨Z1854,Z6540,Z1854,Z1854⟩,Z2966,Z3884⟩,⟨⟨(R u15 Z763 15),(R Z5239 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2167 106),(R (R Z6874 u44 44) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u54 Z3194 54),(R Z4256 u86 86)⟩⟩,⟨⟨⟨Z176,(R Z4758 u72 72),Z176,Z176⟩,⟨(R u18 Z1290 18),(R Z5417 u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z7426 u92 92),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3495⟩,⟨⟨(R u1 Z426 1),(R Z4950 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2738 113),Z3739⟩,⟨⟨(R u79 Z645 79),Z5152,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1911,(R (R Z6612 u44 44) u108 108),Z1911,Z1911⟩,Z3006,(R Z4030 u72 72)⟩,⟨⟨Z926,(R Z5276 u84 84),Z926,Z926⟩,⟨Z2189,Z6936,Z2189,Z2189⟩,(R u63 Z3247 63),(R Z4303 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22912 ok22912)
