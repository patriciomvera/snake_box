import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s36728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 7969732107153134878732) (lf 57349)) (node (lf 319523) (lf 16644333688) (lf 1098999268511744092) (lf 319523)) (node (lf 1035945575865442498) (lf 117659287601196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315693605) (lf 891787499385962504) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3260747) (lf 882808890990231572) (lf 1138699)) (node (lf 7315234859) (lf 963883583041880142) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412361) (lf 95663149350958) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 860290894061338662) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 1098986072224727076) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 1135001672419213328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 135804250415303) (lf 136354072559706) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 972888576562495562) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 7969840217733447778360) (lf 51131384569869)) (node (lf 68723839311917) (lf 1080987063388209168) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441811996) (lf 1135026961187029064) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335431) (lf 3227943) (lf 828739304498331660) (lf 1335431)) (node (lf 1368103) (lf 1080963977066709046) (lf 9002947967751213940810) (lf 1368103)) (node (lf 12175256455500754599946) (lf 9150449846254446313516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1892519) (lf 107764958461964) (lf 1892519) (lf 1892519))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 8117477200926966628372) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 131952334995540) (lf 59927477723149) (lf 59927477723149)) (node (lf 132506252353743) (lf 102266795671606) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255332403) (lf 936846585403932722) (lf 8255332403) (lf 8255332403))) (node (node (lf 14429642899) (lf 117658683621443) (lf 990882085223497764) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 14362001424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 8265123229802647207990) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114361) (lf 990907373118521426) (lf 16712114361) (lf 16712114361))) (node (node (lf 121506840682637) (lf 107213927120940) (lf 8117540271112959230008) (lf 121506840682637)) (node (lf 864795044787617948) (lf 102265050841116) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1843423) (lf 9298140911126400680014) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 882808890184925192) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 9002920912068589207564) (lf 10000343173)) (node (lf 1515687) (lf 1080966176089964602) (lf 9003002018643323879512) (lf 1515687)) (node (lf 14832722061) (lf 8265123224305089069100) (lf 14832722061) (lf 14832722061)) (node (lf 8255283307) (lf 1004403881905946644) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3293533) (lf 6789167521225479897124) (lf 1171471)) (node (lf 131403384971431) (lf 1135026963804553306) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 113262583201856) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 111063829307466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416458889) (lf 113260637044752) (lf 990883184735125542) (lf 12416458889)) (node (lf 1581241) (lf 927847081589604368) (lf 1581241) (lf 1581241)) (node (lf 67626072694859) (lf 9150512907644345892928) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 6051162634893771505672) (lf 16846250203) (lf 16846250203))) (node (node (lf 778267) (lf 878307492130979886) (lf 9002902924058358759484) (lf 778267)) (node (lf 4362575929) (lf 8043645193033766928412) (lf 4362575929) (lf 4362575929)) (node (lf 141302345441489) (lf 8265123247394833252438) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249018097) (lf 8117477194329896861704) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 7674584206371291693076) (lf 13355786375)) (node (lf 102815948431499) (lf 113262784528456) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644899552838074382) (lf 138550143057966) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590572) (lf 107764958658596) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2214731785) (lf 3244397) (lf 9002839860469435924516) (lf 2214731785)) (node (lf 7583670289) (lf 927827290380009488) (lf 7583670289) (lf 7583670289)) (node (lf 51133264076821) (lf 117661569302606) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 122610312052828) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 878297595318222876) (lf 9002920928561263624234) (lf 10537361555)) (node (lf 138001394393259) (lf 981897974504865808) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 981897974504865864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 7453151213295266594824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826959) (lf 589859) (lf 990902981850005578) (lf 1826959)) (node (lf 1728707) (lf 9298167905236374257692) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 105014769737770) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1098953083654602760) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548869) (lf 3359007) (lf 7453232280287582666764) (lf 548869)) (node (lf 1368227) (lf 16913031292) (lf 7748569368537659473990) (lf 1368227)) (node (lf 8486466157489704943750) (lf 136350985551916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876133) (lf 1004418174752014344) (lf 1876133) (lf 1876133))) (node (node (lf 2885804043) (lf 3440975) (lf 8117414150532183326740) (lf 2885804043)) (node (lf 33538124898317) (lf 1008919579315667022) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 9150512897748741242926) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 990896932522786854) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678052057092) (lf 3375485) (lf 7674755351953225105444) (lf 1243039678052057092)) (node (lf 1499191) (lf 95663149137936) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515480) (lf 1098989367538212938) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 85837127663780156267462668) (lf 1134996726765027356) (lf 936856486981271608) (lf 85837127663780156267462668)) (node (lf 11658900734477227884572) (lf 1135039055815114768) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 14832853149) (lf 963883575726997582) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 6789203534629336137736) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3162411) (lf 8117414146134136815628) (lf 1597579)) (node (lf 10847144907794593103878) (lf 864793393975787578) (lf 990902975944425546) (lf 10847144907794593103878)) (node (lf 14698537163) (lf 963864884029227052) (lf 14698537163) (lf 14698537163)) (node (lf 16577781927) (lf 909804096918732812) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3473751) (lf 7969930269934786052116) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 981902379597906006) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033618231379) (lf 123157516910646) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 122608701341752) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659209) (lf 107213926793232) (lf 882806693174902822) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 16643981328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 8265069188806141919290) (lf 66526963769417) (lf 66526963769417)) (node (lf 16711884985) (lf 1004423677678944344) (lf 16711884985) (lf 16711884985))) (node (node (lf 121508719730837) (lf 981891932693938220) (lf 9003002001051137835064) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 10469670940) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1843297) (lf 981902372551442516) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 8117414143935113560072) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 936825695555420172) (lf 13221601413)) (node (lf 1351817) (lf 107215269199936) (lf 1351817) (lf 1351817)) (node (lf 14832672909) (lf 9298167914032467279916) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 909808494965243924) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222795) (lf 3408225) (lf 7969759141945038684196) (lf 11745222795)) (node (lf 1071961176664260774) (lf 1117015865977405536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089990970954113218) (lf 123158187999296) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681428) (lf 114362364190800) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 828750302433935496) (lf 117658683621392) (lf 828755797172748330) (lf 828750302433935496)) (node (lf 1531963) (lf 1008911876090232848) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 1135012667535818816) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 7305541231908302716936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 963877534318641198) (lf 7969939299124273365052) (lf 1319063)) (node (lf 869299194305118368) (lf 85767544700956) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9445746397716005191840) (lf 8855446079352376918102) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248952513) (lf 7969930263337716285448) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 9002749779680795328532) (lf 13355901063)) (node (lf 129205167055019) (lf 117660831105096) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 819750795330633774) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 909817291058266148) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 3244399) (lf 7674692301558441803812) (lf 3422724115)) (node (lf 1369155862459154448) (lf 1008892084880637968) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 1761367) (lf 138552290541646) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 134153573490804) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 837759151358033948) (lf 972870985248866346) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 1135020364117164048) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 117653516222536) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 666607518889443336) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 4362346525) (lf 688195) (lf 972891881875374160) (lf 4362346525)) (node (lf 47834058006599) (lf 7084333445201925619756) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 115461539487826) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 882786900220477452) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 882798994848563212) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 107214598111286) (lf 8117513257211776352326) (lf 1315075282931302404)) (node (lf 48933703852041) (lf 7600878308063751618604) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1004423672310235144) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3211601) (lf 945863683820109844) (lf 10403029131)) (node (lf 3020201997) (lf 1135020368882270286) (lf 3020201997) (lf 3020201997)) (node (lf 62127843385361) (lf 8855401021365870575662) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577380161132323242064) (lf 107764958707754) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 85771907383428) (lf 3506557) (lf 8117504231320823922724) (lf 85771907383428)) (node (lf 65424767508503) (lf 1116988373152940048) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 7084387493895012302902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710125068344) (lf 1004421478118785104) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121506572230805) (lf 878301994438541356) (lf 107764488437816) (lf 121506572230805)) (node (lf 139101174472891) (lf 774704903452196892) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 1117005965339295822) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056439) (lf 7305739390291907379208) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3309867) (lf 945863683283238924) (lf 1089541)) (node (lf 15503581351) (lf 927848738104918074) (lf 9002956978249003581520) (lf 15503581351)) (node (lf 15772246155) (lf 1135001672419442732) (lf 15772246155) (lf 15772246155)) (node (lf 2040039) (lf 990868890211549196) (lf 2040039) (lf 2040039))) (node (node (lf 95118293049483) (lf 3359067) (lf 8117540251321749930004) (lf 95118293049483)) (node (lf 103365704237196) (lf 1117010368419266646) (lf 103365704237196) (lf 103365704237196)) (node (lf 63227623530515) (lf 105565599039546) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315731) (lf 107764756766780) (lf 16846315731) (lf 16846315731))) (node (node (lf 14563860617) (lf 100066497314832) (lf 846767996659007526) (lf 14563860617)) (node (lf 171531867463734) (lf 100060390408208) (lf 171531867463734) (lf 171531867463734)) (node (lf 15101272279) (lf 927847081589669952) (lf 15101272279) (lf 15101272279)) (node (lf 8389615675) (lf 1098997064119607384) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939732) (lf 1080971124496269356) (lf 945863686504464444) (lf 8117414157133615939732)) (node (lf 516155) (lf 131951865233436) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 1080983764853276756) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 909834885995773960) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 972854492574449676) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 963877535526600768) (lf 32438747504683) (lf 32438747504683)) (node (lf 120959836651660) (lf 105564793733166) (lf 120959836651660) (lf 120959836651660)) (node (lf 15772246187) (lf 1004421474092253204) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892968591) (lf 3514795) (lf 6936804524210208047140) (lf 13892968591)) (node (lf 4362461229) (lf 1117024662070427760) (lf 4362461229) (lf 4362461229)) (node (lf 8929206034056095482002) (lf 13825065032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 115461875032146) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 972878685320429704) (lf 123156241842192) (lf 891820489767960618) (lf 972878685320429704)) (node (lf 94902964506261946789871642) (lf 113254932742160) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733373595) (lf 9150566950839874437184) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 8117197971152999383048) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 1080971124630487086) (lf 945864786552963142) (lf 1269911)) (node (lf 1153027620231119008) (lf 981870486714220572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 9150593986731289870426) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 7969939270536971042824) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338247) (lf 3293511) (lf 9002758786880050085908) (lf 40133315338247)) (node (lf 8633913991695816810658) (lf 123158389325896) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 864786790799114286) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 1004421475165995044) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3178869) (lf 9002857874867945439268) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 819749693805658128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 48934106488855) (lf 16107044948) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 936857580520210502) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 107212853280796) (lf 7674692309255023198258) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 136347495596048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 136347495596104) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054572732) (lf 6936714436824497684488) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6510092321) (lf 14631329882) (lf 972892981387001938) (lf 6510092321)) (node (lf 47833655336967) (lf 9150368781461153497132) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 1004379691844468744) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 9002677717688710758412) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7674647252368028483596) (lf 1335429)) (node (lf 10773348923200854310916) (lf 107214598209590) (lf 9003002008747719229510) (lf 10773348923200854310916)) (node (lf 1663051) (lf 7600923344060025405484) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1099000913752653832) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624270987) (lf 3195219) (lf 1098986071150985236) (lf 13624270987)) (node (lf 7315234829) (lf 119859854393428) (lf 7315234829) (lf 7315234829)) (node (lf 12396716465226540187664) (lf 9150593962542034059310) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1990771) (lf 1098983323848310826) (lf 1990771) (lf 1990771))) (node (node (lf 1237127) (lf 3408255) (lf 9002956954059747770404) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 12885426192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 8265069186607118663734) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130745) (lf 114356457824336) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223348365) (lf 107213927022636) (lf 7969903268128231079992) (lf 88521223348365)) (node (lf 106115557073053) (lf 95667980976156) (lf 106115557073053) (lf 106115557073053)) (node (lf 794719) (lf 9150548944137946316878) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 7969822176946659196936) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1098986070614114316) (lf 1409392645)) (node (lf 12416508069) (lf 963877535123947578) (lf 9003002014245277368400) (lf 12416508069)) (node (lf 14832771275) (lf 1116987273641623596) (lf 14832771275) (lf 14832771275)) (node (lf 2040049) (lf 1098983321835044876) (lf 2040049) (lf 2040049))) (node (node (lf 10537246853) (lf 3178845) (lf 9003001981259928535060) (lf 10537246853)) (node (lf 7449468971) (lf 1008926176385433690) (lf 7449468971) (lf 7449468971)) (node (lf 102157552558725185994768402) (lf 131953878499386) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 1098983325056270396) (lf 2007157) (lf 2007157))) (node (node (lf 14563942549) (lf 105564055535632) (lf 1098986072358944806) (lf 14563942549)) (node (lf 136902151184567) (lf 1008906378532012048) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 1080969471201968192) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1098999263142862940) (lf 16980599003) (lf 16980599003))) (node (node (lf 270363) (lf 11677491246) (lf 1098986073835339836) (lf 270363)) (node (lf 1564859) (lf 837755298235498524) (lf 1564859) (lf 1564859)) (node (lf 141302345474265) (lf 1135030259721961556) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249050873) (lf 990899679288590344) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4765048839) (lf 3277117) (lf 1098955282677858316) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 1080969474624847936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806795) (lf 117659421818926) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788193594314408036) (lf 1098983322371915796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140957193) (lf 3260771) (lf 7674674287159932289060) (lf 1140957193)) (node (lf 7583834159) (lf 10469212176) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045651) (lf 15033172040) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105330) (lf 122610043617368) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3959660571) (lf 136352529055760) (lf 972885283060777002) (lf 3959660571)) (node (lf 103916399648939) (lf 131948912115728) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 9150666030031676768320) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 6789068426640514777096) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 13087719478) (lf 1098987173883838534) (lf 1237135)) (node (lf 680003) (lf 1134992876326518812) (lf 680003) (lf 680003)) (node (lf 942183) (lf 9150666047623862812768) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 972852293551194120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989885118226438) (lf 3490121) (lf 7674674278363839266836) (lf 1188989885118226438)) (node (lf 1417261) (lf 138551552344136) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8855301942174068244526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 1098968476817285156) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 3252619) (lf 945863684893851684) (lf 14161207443)) (node (lf 133603213631667) (lf 927836086473162768) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 131955757547606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 1004423676470984774) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129505521677) (lf 107212853379100) (lf 945863685833375794) (lf 51129505521677)) (node (lf 68723839311931) (lf 1080981565829988368) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1117010363385823304) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 7674584199774221926408) (lf 1056879) (lf 1056879))) (node (node (lf 1581217) (lf 16107462768) (lf 990910678431400024) (lf 1581217)) (node (lf 98531217785703672605851654) (lf 105564659515436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 860278797419986952) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 882795696313630732) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 8117306059743079727116) (lf 90117)) (node (lf 352291) (lf 16643981379) (lf 134153572876396) (lf 352291)) (node (lf 963883583311200390) (lf 119858310889516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852564517) (lf 1004411577682149384) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3293515) (lf 7453331363877431509012) (lf 1006739467)) (node (lf 33538124898341) (lf 981897979403911246) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 1008901980485648430) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 107764958674982) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 3539321) (lf 8117459195324550135844) (lf 1220629)) (node (lf 1089971177395601554) (lf 11677319184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 119311441649815) (lf 138553095848026) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 990902975072010314) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 1008913529384468508) (lf 846777892263657528) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 1117015860944044048) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305051) (lf 1080987063388209224) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 6936723444023752441864) (lf 974943) (lf 974943)))) (node (node (node (lf 1597575) (lf 3260711) (lf 882808890453360652) (lf 1597575)) (node (lf 56628540203047) (lf 1080971125167358006) (lf 8117513259410799607882) (lf 56628540203047)) (node (lf 12175328513094792527882) (lf 9298023798844391161900) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 107761535541260) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3359063) (lf 909808495837659156) (lf 1155085)) (node (lf 103915460059301) (lf 131954482479188) (lf 103915460059301) (lf 103915460059301)) (node (lf 16175079633) (lf 105565330604086) (lf 16175079633) (lf 16175079633)) (node (lf 7718199347) (lf 1004423675128807474) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 119857706909763) (lf 9003001990056021557284) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 14630469648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 864793388674187322) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641107641) (lf 1004423677276291154) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121508719763613) (lf 963864889196724268) (lf 972878681830260792) (lf 121508719763613)) (node (lf 1135012671898730668) (lf 105563585773596) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1827035) (lf 8855446074954330406990) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 7453331357280361742344) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 7748569336651822268428) (lf 13221568645)) (node (lf 1368201) (lf 1080971125435793466) (lf 1098997064119713880) (lf 1368201)) (node (lf 14832771269) (lf 9298140892434703007788) (lf 14832771269) (lf 14832771269)) (node (lf 7315742795) (lf 107764958527508) (lf 7315742795) (lf 7315742795))) (node (node (lf 3154255887) (lf 3342685) (lf 6936741473815424745508) (lf 3154255887)) (node (lf 131403384971407) (lf 1135026965952036954) (lf 131403384971407) (lf 131403384971407)) (node (lf 120410953375891) (lf 12885590080) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329300565) (lf 111063828521034) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14563942537) (lf 113262784528400) (lf 1098969576329019430) (lf 14563942537)) (node (lf 16711688377) (lf 105558753935376) (lf 16711688377) (lf 16711688377)) (node (lf 104575551798932480008470554) (lf 1008911876090396736) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 6789032397843495747592) (lf 16846250171) (lf 16846250171))) (node (node (lf 778263) (lf 107214061240366) (lf 7969930291925018607676) (lf 778263)) (node (lf 4362543137) (lf 8265006121918684200988) (lf 4362543137) (lf 4362543137)) (node (lf 123709622460577) (lf 8855419057754612645974) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249018081) (lf 909801898767892488) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 7748371182666264117268) (lf 11208351879)) (node (lf 129205167038635) (lf 5637734435) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 6863008546213539004462) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314358828) (lf 107763146154020) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5435957257) (lf 3260781) (lf 882808892063973412) (lf 5435957257)) (node (lf 7583834129) (lf 85767544340496) (lf 7583834129) (lf 7583834129)) (node (lf 64327403610133) (lf 123159127523406) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147507) (lf 13154902124) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361547) (lf 13087506460) (lf 7969930282029413957674) (lf 10537361547)) (node (lf 138001394393243) (lf 1008919572671741968) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 1008919572671742024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719037) (lf 7674512142180183867400) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 1335368) (lf 111063828627530) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 9150666010240467468316) (lf 15369543813) (lf 15369543813)) (node (lf 1990885) (lf 105015306608690) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 90119) (lf 3408159) (lf 7674593209172499939340) (lf 90119)) (node (lf 1400995) (lf 837769597188259894) (lf 8117504250012521594950) (lf 1400995)) (node (lf 48933703852103) (lf 138550008840236) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 972852292678778888) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885902347) (lf 3457359) (lf 846758101054357524) (lf 2885902347)) (node (lf 59927477723179) (lf 1080977171206242382) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 1008901980485746734) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211053) (lf 1004423674323501094) (lf 7584211053) (lf 7584211053))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 8117477209723059650596) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 963865983540641808) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 136355548954736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950812216) (lf 945870277333106768) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 1135014318951071772) (lf 945863686236028984) (lf 85837127663781805736230924)) (node (lf 11658900736126696652828) (lf 1135043453861691408) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 139103053766813) (lf 981897974504915022) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 882803392626704392) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3195179) (lf 846753703007846412) (lf 1335443)) (node (lf 10847144912192639614982) (lf 102265520717882) (lf 9003002010946742485066) (lf 10847144912192639614982)) (node (lf 15772278987) (lf 1008900880974020652) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 936825694683004940) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997286160605194) (lf 3490135) (lf 8117504222524730900500) (lf 9887652997286160605194)) (node (lf 846771849111306380) (lf 1008923977362178134) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 63227757764691) (lf 131953610063926) (lf 63227757764691) (lf 63227757764691)) (node (lf 16443662515) (lf 105015709368376) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416376981) (lf 107214061027344) (lf 7674674288259443916838) (lf 12416376981)) (node (lf 1515577) (lf 16912449552) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 1135009369000935482) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9445854497302812229816) (lf 118754504335448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730829) (lf 1008900885470511148) (lf 891820490975920188) (lf 121508719730829)) (node (lf 1135012671898615964) (lf 117658213859356) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 53332555800657) (lf 1008923970718318676) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658067521) (lf 846751503984590856) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 9002947933666353479692) (lf 11074183301)) (node (lf 1515657) (lf 927848738507571264) (lf 1515657) (lf 1515657)) (node (lf 120960239354052) (lf 9150666019036560490540) (lf 120960239354052) (lf 120960239354052)) (node (lf 16040943787) (lf 936830092729516052) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3440993) (lf 765702103854563364) (lf 13892706443)) (node (lf 1071961176664260750) (lf 1135030262339436640) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 981902380672499858) (lf 131954281152576) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724918087124272316500) (lf 114362363404368) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 972865490509791368) (lf 117660831105040) (lf 882808892466626602) (lf 972865490509791368)) (node (lf 33539064487979) (lf 1080969471201902608) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 8855401031261475225664) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558125) (lf 7453115184498247565320) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319055) (lf 981891932828155950) (lf 8117540273311982485564) (lf 1319055)) (node (lf 1153027620231151800) (lf 981870486714122268) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9445746397716005126304) (lf 9150593984532266614870) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17248821441) (lf 8117504215927661133832) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 882796796362145812) (lf 13356032135)) (node (lf 129204361715851) (lf 119857706909768) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858267791) (lf 8264961095818015064110) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 936838888822538276) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570207763) (lf 3285391) (lf 7969840206738331500580) (lf 5570207763)) (node (lf 1369155863667114000) (lf 1134992876326060048) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 48934106587207) (lf 14362001492) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 134153572876383) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 878304192388087836) (lf 990885383758381098) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 119852807913488) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 119852807913544) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 9002677715489687502856) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509830173) (lf 1597524) (lf 990906280384888912) (lf 6509830173)) (node (lf 56630151028807) (lf 783720897994670124) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990887) (lf 118760074371160) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 7674512144379207122956) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 7674611223571009454092) (lf 1106053)) (node (lf 1315106069726666786) (lf 927841589735833654) (lf 9002956972751445442630) (lf 1315106069726666786)) (node (lf 1477229061658452038) (lf 819749695819005996) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 7449927719) (lf 74774039224328) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3293521) (lf 972885281584381972) (lf 11476770955)) (node (lf 7315234853) (lf 117658683621460) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192721) (lf 9150548926545760272430) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194321) (lf 107763548807210) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 3539325) (lf 936838889694953508) (lf 1237015)) (node (lf 30239992635415) (lf 1135002771930857488) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 9150449851752004452406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 990906273405468735) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186381) (lf 878304193461829676) (lf 1098986073566904376) (lf 103914386186381)) (node (lf 103916399599773) (lf 8043555121041219354652) (lf 103916399599773) (lf 103916399599773)) (node (lf 16980353181) (lf 1135020364117213262) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 7453313342881852227592) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3326251) (lf 972885281047511052) (lf 872488965)) (node (lf 12282290311) (lf 102265520816186) (lf 8117540284307098763344) (lf 12282290311)) (node (lf 129207314800843) (lf 8265069181109560524844) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712081637) (lf 1004423672578670604) (lf 16712081637) (lf 16712081637))) (node (node (lf 10537246859) (lf 3391835) (lf 972858890620960788) (lf 10537246859)) (node (lf 103365704188044) (lf 1135024764781297750) (lf 103365704188044) (lf 103365704188044)) (node (lf 63228026216531) (lf 12482838586) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 122608701374524) (lf 16846315699) (lf 16846315699))) (node (node (lf 14564139159) (lf 107214597963792) (lf 936856485773312038) (lf 14564139159)) (node (lf 171531867521081) (lf 100061195714576) (lf 171531867521081) (lf 171531867521081)) (node (lf 16711885015) (lf 105558754000960) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 120953527591004) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 1135001675037114412) (lf 972885284268736572) (lf 8117414157133615939724)) (node (lf 516151) (lf 136349911810076) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 1135026961187029076) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 936856483760046088) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3440955) (lf 9002983962463372509196) (lf 1105927)) (node (lf 58827831861259) (lf 981891934036115520) (lf 58827831861259) (lf 58827831861259)) (node (lf 120960239304844) (lf 11677532206) (lf 120960239304844) (lf 120960239304844)) (node (lf 1126030764498567338) (lf 990873288258060308) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 927837190347636870) (lf 3539297) (lf 882806693040685092) (lf 927837190347636870)) (node (lf 3154485265) (lf 1135039058432458864) (lf 3154485265) (lf 3154485265)) (node (lf 51133264076883) (lf 688200) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028069) (lf 122609640964178) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 972878685320413320) (lf 123158389325840) (lf 909834888277475370) (lf 972878685320413320)) (node (lf 94905178124558541550665770) (lf 5637734416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003407855819) (lf 8855446067257749012544) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 630578721870413832) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 1116999921649516590) (lf 972886384317235270) (lf 1269903)) (node (lf 1597507) (lf 1008892084881096732) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 9298167939321234718810) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 8117513223126915891208) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188959098322862084) (lf 3342663) (lf 882803393432010772) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 131952334995528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532684431) (lf 864786791604420654) (lf 131405532684431) (lf 131405532684431)) (node (lf 110620845065368920025317422) (lf 990882084351082532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 3277173) (lf 891820489365307428) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 837764092583575568) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 65426781003799) (lf 16643981396) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130775) (lf 1004417079401119814) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 927831143905607708) (lf 7969840214434912895026) (lf 8043618171440365453450)) (node (lf 1548349) (lf 138546787287056) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 138546787287112) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609204125884) (lf 882795696045195272) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319069) (lf 15033720928) (lf 990907379896516690) (lf 1319069)) (node (lf 56630687948871) (lf 9297942734051098345516) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925315) (lf 666607518017028104) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 6272631652368769122316) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 882806691430072332) (lf 1597573)) (node (lf 11611185285) (lf 981884785264377910) (lf 1098987168515063878) (lf 11611185285)) (node (lf 58829979639883) (lf 864785692092792876) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958119) (lf 666609717040283660) (lf 1958119) (lf 1958119))) (node (node (lf 11476885643) (lf 3227987) (lf 7674737328758622568468) (lf 11476885643)) (node (lf 33538124849165) (lf 123156241842260) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078771728) (lf 9150666020136072118318) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 107764958773298) (lf 7852679251) (lf 7852679251))) (node (node (lf 1499287) (lf 3441023) (lf 8117540260117842952228) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 589840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 1080963973643927606) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018101) (lf 1098992666072973375) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914654638229) (lf 927836092177694764) (lf 7969930289725995352120) (lf 103914654638229)) (node (lf 139101174472877) (lf 8264925057125391384604) (lf 139101174472877) (lf 139101174472877)) (node (lf 778331) (lf 9298122896727891165262) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 8117396129536604045320) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 7674737324360576057356) (lf 2483134469)) (node (lf 11208532105) (lf 981886984287633466) (lf 1098992666073202768) (lf 11208532105)) (node (lf 14027415693) (lf 1135001672419541036) (lf 14027415693) (lf 14027415693)) (node (lf 136355549855972) (lf 1098955282677751820) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11610988677) (lf 3195229) (lf 1098959680724369428) (lf 11610988677)) (node (lf 25841409253391) (lf 1080983768276009050) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 136351925076026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 108864806051910) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416360585) (lf 107215269134352) (lf 8117477210822571278374) (lf 12416360585)) (node (lf 1515703) (lf 864793387331960848) (lf 1515703) (lf 1515703)) (node (lf 51133398278219) (lf 1116998268757803072) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1099000919389798492) (lf 16980598971) (lf 16980598971))) (node (node (lf 270359) (lf 13087653934) (lf 7748524327043827548220) (lf 270359)) (node (lf 1564855) (lf 8264979100320919928860) (lf 1564855) (lf 1564855)) (node (lf 123709890961569) (lf 1117024657037197396) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050865) (lf 107761267212296) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 6789140490831622602772) (lf 9597689991)) (node (lf 102816082665643) (lf 1080971125838446656) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197556295) (lf 123156980039726) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630956) (lf 1098959680724262932) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 44531361882121) (lf 3342691) (lf 7969822192339821985828) (lf 44531361882121)) (node (lf 7583686673) (lf 819740897712504848) (lf 7583686673) (lf 7583686673)) (node (lf 51132995624981) (lf 16107044936) (lf 51132995624981) (lf 51132995624981)) (node (lf 136355885498596) (lf 120959433146431) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 6107144219) (lf 138549404860432) (lf 990899681570291754) (lf 6107144219)) (node (lf 103916399648923) (lf 136347495497744) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 9298239982621621616704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 6936642379230459625480) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564823) (lf 13087752250) (lf 936859786321461322) (lf 1564823)) (node (lf 1614019) (lf 8265123215508996046876) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 9298240000213807661152) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 9002983960264349253640) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188989885118226436) (lf 3162443) (lf 8117396136133673811988) (lf 1188989885118226436)) (node (lf 3020251173) (lf 113260637093966) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 9150449847353957941294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 860280998456541222) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 3375481) (lf 972885282658123812) (lf 12013756563)) (node (lf 133602945163411) (lf 1008900880973791248) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441748167) (lf 138552827412566) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 1098987168514957382) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 963859940924637212) (lf 972885283597647922) (lf 33537050976269)) (node (lf 68723570860077) (lf 1008926169741606928) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861204) (lf 1135024762163740744) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 8117306057544056471560) (lf 1056863) (lf 1056863))) (node (node (lf 1843361) (lf 16107044931) (lf 118760410021976) (lf 1843361)) (node (lf 98531217821735768159698950) (lf 11543314476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8929278100447367282850) (lf 107764958429192) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 7305649320498383061004) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 738667311950757900) (lf 155653)) (node (lf 417827) (lf 16644595832) (lf 7674755370644922777670) (lf 417827)) (node (lf 1035941177349128326) (lf 123156845821996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 909801897895477256) (lf 2007269) (lf 2007269))) (node (node (lf 2885787659) (lf 3342667) (lf 7674692292762348781588) (lf 2885787659)) (node (lf 24741897609229) (lf 981897981551394894) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 1080959575597318190) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040714415) (lf 107763280371750) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243008891726479364) (lf 3187075) (lf 891802893421166628) (lf 1243008891726479364)) (node (lf 1089973376418857106) (lf 864786790262095888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135804116164807) (lf 131956428636256) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 1004423676739420234) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127663781805736280084) (lf 1080971123422527516) (lf 891820490707484728) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 1135030259721961488) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 1117015860944044104) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138689183988937637950) (lf 6789167505832317108232) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7674692288364302270476) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1135007172595253302) (lf 9002956974950468698186) (lf 10846928735012479320070)) (node (lf 12175328519691862294538) (lf 927836086473392172) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 122608700981260) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559941) (lf 3408215) (lf 9002920916466635718676) (lf 15944059559941)) (node (lf 95119232770189) (lf 136352529055828) (lf 95119232770189) (lf 95119232770189)) (node (lf 131956429430990) (lf 12214403126) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577896691) (lf 107764958822456) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 107212852920336) (lf 1098968476817391652) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 15033171984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 8265006138411358617658) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018073) (lf 1098993765584724050) (lf 17249018073) (lf 17249018073))) (node (node (lf 103914386137229) (lf 963877534184423468) (lf 9002983986652628320312) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 10469572636) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827031) (lf 9150593980134220103758) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 7674692286165279014920) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 7969930265536739541004) (lf 10000375941)) (node (lf 12416491657) (lf 1135009371618508858) (lf 1098999263142969436) (lf 12416491657)) (node (lf 14027366541) (lf 8855446056262632734764) (lf 14027366541) (lf 14027366541)) (node (lf 7315742763) (lf 107762072412180) (lf 7315742763) (lf 7315742763))) (node (node (lf 5301739535) (lf 3318163) (lf 882798996459175972) (lf 5301739535)) (node (lf 131403384938639) (lf 1080987066810892384) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605092909203) (lf 117660629778496) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676557187077582389332) (lf 122609104093258) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14564139169) (lf 10939432976) (lf 882806693443338282) (lf 14564139169)) (node (lf 16711688377) (lf 963875879145439248) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 1080969471202066496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 6936606350433440595976) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614215221262) (lf 927848737299611694) (lf 8117504244514963456060) (lf 86441664369572614215221262)) (node (lf 8657575993) (lf 9150449837458353291292) (lf 8657575993) (lf 8657575993)) (node (lf 9445746397716005191888) (lf 9150566962934502342742) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249018049) (lf 9002920909869565952008) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 7969732111551181389844) (lf 13355835527)) (node (lf 129204227498123) (lf 10939433032) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967755) (lf 7084369475098456277038) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 122608701177892) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 3309933) (lf 7305757420083579682852) (lf 82209907356971112272592904)) (node (lf 1369129474180087824) (lf 963856087935844368) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 64327672045589) (lf 131955220676686) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 13154222175) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550643867) (lf 819744752848519196) (lf 936842188229836842) (lf 12550643867)) (node (lf 102816351084699) (lf 1080977167783411728) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1080977167783411784) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 7748299118475156291592) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 1597512) (lf 1098989372907094090) (lf 1318945)) (node (lf 125357547602052) (lf 95669054717996) (lf 125357547602052) (lf 125357547602052)) (node (lf 1876163) (lf 105015709261880) (lf 1876163) (lf 1876163)) (node (lf 3260681) (lf 6789068428839538032652) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 747674511205515276) (lf 155655)) (node (lf 1466531) (lf 878307492667850806) (lf 936857581392625734) (lf 1466531)) (node (lf 44535120453641) (lf 7084369473998944649260) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1004421473286946824) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033517067) (lf 3490127) (lf 891820488291565588) (lf 5033517067)) (node (lf 59926403964941) (lf 1080977173353726030) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192777) (lf 1080959575597416494) (lf 62128917192777) (lf 62128917192777)) (node (lf 8657969261) (lf 105014501408806) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537312403) (lf 3416479) (lf 7748569349845961801764) (lf 10537312403)) (node (lf 31339772796951) (lf 1008901980485435408) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 138554572243056) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 1004418179583852624) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86322065875085) (lf 13087637548) (lf 972885284000301112) (lf 86322065875085)) (node (lf 106115557187757) (lf 94568469331996) (lf 106115557187757) (lf 106115557187757)) (node (lf 16980386013) (lf 1008919572671791182) (lf 16980386013) (lf 16980386013)) (node (lf 2105567) (lf 9002812823478508863496) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3244331) (lf 891820487754694668) (lf 1597587)) (node (lf 12282355879) (lf 107214866546746) (lf 1098989367538319434) (lf 12282355879)) (node (lf 13893197963) (lf 1080958476085690412) (lf 13893197963) (lf 13893197963)) (node (lf 16712081639) (lf 972854491702034444) (lf 16712081639) (lf 16712081639))) (node (node (lf 9887652997285959254020) (lf 3211609) (lf 936830093601931284) (lf 9887652997285959254020)) (node (lf 103365704237220) (lf 1080981569252753494) (lf 103365704237220) (lf 103365704237220)) (node (lf 63228026200147) (lf 136351656640566) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880275) (lf 1098983324787834936) (lf 16577880275) (lf 16577880275))) (node (node (lf 14563860629) (lf 1335312) (lf 7674692302657953431590) (lf 14563860629)) (node (lf 66524816023607) (lf 837769590141796368) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987498068) (lf 9150566947541339553850) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2056315) (lf 122610042896472) (lf 2056315) (lf 2056315))) (node (node (lf 6936696433977169445004) (lf 1008913530458210348) (lf 909834889485434940) (lf 6936696433977169445004)) (node (lf 1564735) (lf 119857237147676) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 1117010363385823316) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658034801) (lf 9002857859474782650376) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 945832894810177548) (lf 13221666949)) (node (lf 101166211170440) (lf 107215269298240) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362766885004) (lf 100067235512366) (lf 114362766885004) (lf 114362766885004)) (node (lf 16846250187) (lf 1004418175557320724) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222791) (lf 3473761) (lf 882803394505752612) (lf 11745222791)) (node (lf 1071961176664227982) (lf 1135030264486920288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 136352327729216) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 122609506746448) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 972878685320429716) (lf 119857706909712) (lf 7674692304856976687146) (lf 972878685320429716)) (node (lf 32439015923739) (lf 1116998268757737488) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 9150548936441364922432) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 7674476113383164837896) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 1008901984982138926) (lf 909835989533933638) (lf 1564833)) (node (lf 9445602264933595545760) (lf 1008892084880998428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397715736690848) (lf 9298167937122211463254) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162371) (lf 936823496532164616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7453232284685629177876) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 119859854393416) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967695) (lf 9150404811357684154414) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 945846088077295652) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570453523) (lf 3457393) (lf 8117414159328276348964) (lf 5570453523)) (node (lf 1466419) (lf 783720896249823248) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 14630469716) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986667575) (lf 134155385471092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 864780749122306076) (lf 882806693980209202) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 123151745450000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 123151745450056) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 6125057697579801018376) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346513) (lf 14362632278) (lf 114362363510864) (lf 4362346513)) (node (lf 43435608825863) (lf 8264925065921484406828) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892547) (lf 120959097626716) (lf 1892547) (lf 1892547)) (node (lf 3195149) (lf 7969660049559096819724) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 765688909715030028) (lf 1138821)) (node (lf 10773348923200854310916) (lf 927848737836482614) (lf 9002983994349209714758) (lf 10773348923200854310916)) (node (lf 12101460473106039095304) (lf 8264961094718503436332) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7986798663) (lf 122604674187272) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3342673) (lf 990899680093896724) (lf 13624254603)) (node (lf 4094009357) (lf 117660831105108) (lf 4094009357) (lf 4094009357)) (node (lf 12396716473473078771784) (lf 8265123225404600696878) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17248952529) (lf 1004423674591936554) (lf 17248952529) (lf 17248952529))) (node (node (lf 5838921751) (lf 3359103) (lf 9002947946860493013028) (lf 5838921751)) (node (lf 65424633258023) (lf 12214255632) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 927841584031531062) (lf 1777753) (lf 1777753)) (node (lf 136905775554777) (lf 990906273606893648) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572230797) (lf 864785697394393132) (lf 7969885253729721565240) (lf 121506572230797)) (node (lf 139100906021037) (lf 8264916049926136627228) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520860) (lf 8043744299713359953998) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 7674674271766769500168) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 990899679557025804) (lf 1409359877)) (node (lf 15503646887) (lf 107214866645050) (lf 9002983999846767853648) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 9150512896649229615148) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974501) (lf 105012756578316) (lf 1974501) (lf 1974501))) (node (node (lf 11610988683) (lf 3490139) (lf 9002983966861419020308) (lf 11610988683)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 12482936890) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 990896933999181884) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805747849) (lf 102265520603152) (lf 945863685028069414) (lf 10805747849)) (node (lf 12953526455) (lf 963870381587218448) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 981890277923422272) (lf 16711950553) (lf 16711950553)) (node (lf 16980599027) (lf 122610311331932) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117414155484147122316) (lf 1135014320024813612) (lf 990899682778251324) (lf 8117414155484147122316)) (node (lf 516143) (lf 138548935098396) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 1080987063388209236) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8657969217) (lf 945863683014803464) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 990868891083964428) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 1008911880586788928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 113261375242286) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 1004423673115541524) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1140973581) (lf 3162467) (lf 7305739405685070168100) (lf 1140973581)) (node (lf 7583686701) (lf 1135039060579942512) (lf 7583686701) (lf 7583686701)) (node (lf 64327403610195) (lf 14362001480) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135043461982863588) (lf 118760410701912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 131952334995472) (lf 936856486041747498) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 119852807815184) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 9150593972437638709312) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 9002641686692668473352) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564827) (lf 1135014320159031342) (lf 990900782826750022) (lf 1564827)) (node (lf 581699) (lf 1080949679992766492) (lf 581699) (lf 581699)) (node (lf 827427) (lf 9150666044325327929434) (lf 827427) (lf 827427)) (node (lf 3285391) (lf 9002956938666584981512) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 3424585) (lf 882806691966943252) (lf 9740205138888510980100)) (node (lf 8633913990596238000266) (lf 131954482479176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 7896071250339426730030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 1004423674189283364) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3309941) (lf 909834887874822180) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 864785690750451728) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 65426780905495) (lf 16912449620) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 972886377539240006) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 927848736091652124) (lf 891820490304831538) (lf 1286173)) (node (lf 35738222026797) (lf 981902372551442448) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555767837) (lf 981902372551442504) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 7305649318299359805448) (lf 1056891) (lf 1056891))) (node (node (lf 12953329821) (lf 15033983072) (lf 115461875138642) (lf 12953329821)) (node (lf 56630687883271) (lf 100067101294636) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925283) (lf 738665112055087112) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 6789140486433576091660) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 7674674273965792755724) (lf 1138823)) (node (lf 15369347237) (lf 981891933365026870) (lf 7969930299621600002122) (lf 15369347237)) (node (lf 58829979607051) (lf 8265006130714777223212) (lf 58829979607051) (lf 58829979607051)) (node (lf 2023655) (lf 738667311078342668) (lf 2023655) (lf 2023655))) (node (node (lf 13624369291) (lf 3277139) (lf 891794097328144404) (lf 13624369291)) (node (lf 59927477723173) (lf 123158389325908) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101206735) (lf 9298239972726016966702) (lf 15101206735) (lf 15101206735)) (node (lf 7852679219) (lf 107764085678130) (lf 7852679219) (lf 7852679219))) (node (node (lf 1761431) (lf 3506559) (lf 972867686713983012) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 13825064976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348809) (lf 8855401025763917086774) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303956283609) (lf 1098992666073096272) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506840682645) (lf 927848737165393964) (lf 9002947957855609290808) (lf 121506840682645)) (node (lf 139101174472861) (lf 9150368772665060474908) (lf 139101174472861) (lf 139101174472861)) (node (lf 778327) (lf 8265123242996786741326) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 828737105475076104) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 891789699281633292) (lf 2483200005)) (node (lf 1368229) (lf 981891933633462330) (lf 990907373990936658) (lf 1368229)) (node (lf 14832722117) (lf 8265105209906579554348) (lf 14832722117) (lf 14832722117)) (node (lf 1925227) (lf 738671709124853780) (lf 1925227) (lf 1925227))) (node (node (lf 11611119757) (lf 3244381) (lf 6936723459416915230756) (lf 11611119757)) (node (lf 61026049810471) (lf 1080983770423492698) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 138550948364346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329415253) (lf 108864805265478) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563844233) (lf 10939334672) (lf 7969930279830390702118) (lf 14563844233)) (node (lf 16711622839) (lf 1116994970222805008) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978123) (lf 1135012667535720512) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 134148204101727) (lf 16846315739) (lf 16846315739))) (node (node (lf 778273) (lf 878301994572759086) (lf 7969885255928744820796) (lf 778273)) (node (lf 1564847) (lf 864776895194464284) (lf 1564847) (lf 1564847)) (node (lf 123709890896033) (lf 1135039055815114836) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249050849) (lf 1098986070345678856) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 6936714443421567451156) (lf 10134560903)) (node (lf 96218878664843) (lf 1116999922857476160) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 131953073193006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144620) (lf 860278799299035172) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2214731789) (lf 3178861) (lf 8117396144929766834212) (lf 2214731789)) (node (lf 4362444817) (lf 864776894657298448) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158293) (lf 16643981384) (lf 64327135158293) (lf 64327135158293)) (node (lf 138554908754148) (lf 120959433957468) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3959644171) (lf 138551552344080) (lf 107763548913706) (lf 3959644171)) (node (lf 138001394393267) (lf 138546787188752) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 9298276011418640646208) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 882786899952041992) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1826967) (lf 12886237248) (lf 945866985576218698) (lf 1826967)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 9298276037806919712880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 990866692060708872) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3195211) (lf 828743702544842772) (lf 1122439)) (node (lf 4094009387) (lf 113262784577614) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 9298023799943902789678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 860285396503117862) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 3424633) (lf 990899681167638564) (lf 14161240211)) (node (lf 133603213598867) (lf 1080958476085461008) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415315) (lf 123159932829786) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 936859779543466058) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 972875383295377458) (lf 51129237020685)) (node (lf 68723570860061) (lf 1117012562409111568) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406669852) (lf 1008926169741606984) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 738665112927502344) (lf 1007735) (lf 1007735))) (node (node (lf 15101075617) (lf 16107724912) (lf 1098997069488488536) (lf 15101075617)) (node (lf 127008023109831) (lf 113261241024556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 107761267105800) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7674584201973245181964) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 9002749775282748817420) (lf 286725)) (node (lf 1351843) (lf 16912769148) (lf 909835983628353606) (lf 1351843)) (node (lf 1035945575395639430) (lf 131952938975276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 1004417075240370184) (lf 1876165) (lf 1876165))) (node (node (lf 5033271307) (lf 3359055) (lf 7969840197942238478356) (lf 5033271307)) (node (lf 59926403964965) (lf 1008919577168183374) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 1116988373153153070) (lf 62128917192783) (lf 62128917192783)) (node (lf 8855513644349823500462) (lf 936839988334166054) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 9002902910864219226148) (lf 10182981046450943836164)) (node (lf 8929061901273685835922) (lf 95662343831568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211661586583) (lf 136354475212896) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 111057922941002) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 1116999920441557020) (lf 909834889216999480) (lf 85837127663781805736280076)) (node (lf 11658900736126696767532) (lf 1117024657037197328) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16980353243) (lf 1135030259721961544) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 9002776794681489833992) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3326247) (lf 7969840193544191967244) (lf 1335435)) (node (lf 10847144912193109418018) (lf 1135014320695902262) (lf 9002983996548232970314) (lf 10847144912193109418018)) (node (lf 99740291233317385788735498) (lf 94563637723180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 891789698409218060) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 3424599) (lf 7748569341049868779540) (lf 24740957921293)) (node (lf 103915460059277) (lf 138551552344148) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 12214501430) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 107764488331320) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 94568939094032) (lf 6936741474914936373286) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 16107044880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 9150449853951027707962) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018041) (lf 990910671653404760) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572181645) (lf 981879287706239020) (lf 990893080339775544) (lf 121506572181645)) (node (lf 9298023808194401632412) (lf 113260167282716) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 7969840191345168711688) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 8117504218126684389388) (lf 11074117765)) (node (lf 1515685) (lf 1135014320964337722) (lf 1515685) (lf 1515685)) (node (lf 14832771213) (lf 9150593961442522431532) (lf 14832771213) (lf 14832771213)) (node (lf 7181262891) (lf 122608701046804) (lf 7181262891) (lf 7181262891))) (node (node (lf 5301985295) (lf 3375457) (lf 7674611236765148987428) (lf 5301985295)) (node (lf 855780147877691534) (lf 1080987068958376032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361344659) (lf 119859653066816) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 114362363281471) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14564139145) (lf 13086916624) (lf 7969822195638356869162) (lf 14564139145)) (node (lf 2039993) (lf 981890277923356688) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357895706) (lf 1116998268757901376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 882782501905465352) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 107214061338670) (lf 936852083834486844) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 927827290380369948) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8302034753247350751392) (lf 9298140915524447191126) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17248952545) (lf 7748569334452799012872) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8117306064141126238228) (lf 11208417415)) (node (lf 102816082649227) (lf 13086916680) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300559) (lf 819750794525327406) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 891802892548751396) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3342701) (lf 7453331372673524531236) (lf 1204243)) (node (lf 1369155863667130412) (lf 981870486713761808) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 102762974726248130400632852) (lf 136353267253326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147479) (lf 14966882412) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698127515) (lf 878301993364799516) (lf 8117540263416377835562) (lf 14698127515)) (node (lf 138001260109979) (lf 1117005965339246608) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1117005965339246664) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664395965) (lf 8117233999950018412552) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830097) (lf 13826023502) (lf 945870284111102032) (lf 2214830097)) (node (lf 1630279) (lf 6715398563727063498796) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 13154902111) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 6936642381429482881036) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 6936741460621285212172) (lf 155659)) (node (lf 1351717) (lf 100066497462326) (lf 9002947965552190685254) (lf 1351717)) (node (lf 48933166964745) (lf 819749695013699628) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 990866691188293640) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3178833) (lf 936856484565352468) (lf 9597722763)) (node (lf 4094009381) (lf 1135020366734786638) (lf 4094009381) (lf 4094009381)) (node (lf 53331750363153) (lf 1116988373153251374) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194641) (lf 1098983323579875366) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537312389) (lf 3441021) (lf 7969930278730879074340) (lf 10537312389)) (node (lf 65424767508531) (lf 1080959575597105168) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 138555109113976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259286072) (lf 972891875097378896) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 103914386186389) (lf 819749701120606252) (lf 990899682509815864) (lf 103914386186389)) (node (lf 106115557187741) (lf 774704902646890524) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101304989) (lf 1080977167783460942) (lf 15101304989) (lf 15101304989)) (node (lf 2105535) (lf 882806691161636872) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 936856484028481548) (lf 7158066364012550996100)) (node (lf 11745419399) (lf 927843788759089210) (lf 8117513262709334491216) (lf 11745419399)) (node (lf 15772377291) (lf 1116987273641525292) (lf 15772377291) (lf 15772377291)) (node (lf 1974503) (lf 1004421473555382284) (lf 1974503) (lf 1974503))) (node (node (lf 9887652997286160605188) (lf 3277145) (lf 9002947938064399990804) (lf 9887652997286160605188)) (node (lf 95119165653132) (lf 1080981571400237142) (lf 95119165653132) (lf 95119165653132)) (node (lf 50033483997203) (lf 138550679928886) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880243) (lf 107764958855228) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 1597456) (lf 7969840207837843128358) (lf 12416376969)) (node (lf 171528109367350) (lf 864791188308672528) (lf 171528109367350) (lf 171528109367350)) (node (lf 136904298930391) (lf 9298167921729048674362) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615707) (lf 1098997064119550015) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117288054694580748428) (lf 1080958479508570156) (lf 936856487249707068) (lf 8117288054694580748428)) (node (lf 532543) (lf 123155772080156) (lf 532543) (lf 532543)) (node (lf 106389051217826615441096736) (lf 1008926169741606996) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 8658034785) (lf 891820487486259208) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 8117540246923703418892) (lf 13221798021)) (node (lf 1400875) (lf 963875884313002048) (lf 1400875) (lf 1400875)) (node (lf 120960239353996) (lf 102266258800686) (lf 120960239353996) (lf 120960239353996)) (node (lf 16846250155) (lf 972858889748545556) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3490145) (lf 7969795170742057713700) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 1117024659922944112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 138551351017536) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250566740) (lf 115461875818578) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 972878684649324680) (lf 119859854393360) (lf 846770195682263082) (lf 972878684649324680)) (node (lf 67623924949035) (lf 1135012667535654928) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 8265123235300205346880) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 7969624018563054534664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 1008913530592428078) (lf 936857587298205766) (lf 1826977)) (node (lf 1153027620231151776) (lf 8265069172313467502620) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 843877) (lf 8855446081551400173658) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 9002947931467330224136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3260743) (lf 747678909252026388) (lf 1122313)) (node (lf 6862972516324592599178) (lf 123156241842248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532717255) (lf 9297978763947629002798) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 972867685841567780) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 3482023) (lf 846766897147379748) (lf 10134659219)) (node (lf 63225878470707) (lf 11543085072) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 15033172052) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 909835982755938374) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 89620667236380) (lf 7969822200036403380274) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 131948912214032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 131948912214088) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 6789140484234552836104) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6509830161) (lf 14362894422) (lf 1098992671441977424) (lf 6509830161)) (node (lf 56630687899719) (lf 8855220876281263800364) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892515) (lf 630578720997998600) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 8117234002149041668108) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 882803392895139852) (lf 1204357)) (node (lf 1315106069256880132) (lf 100066497560630) (lf 990900776921169990) (lf 1315106069256880132)) (node (lf 1477229061658451976) (lf 864785691287486508) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 7986798631) (lf 1098953083654496264) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3162451) (lf 107762072518676) (lf 11476787339)) (node (lf 7315365933) (lf 119857706909780) (lf 7315365933) (lf 7315365933)) (node (lf 12396644407632502259728) (lf 8855446057362144362542) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753663541456) (lf 105014769844266) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237139) (lf 3383707) (lf 8117513238520078680100) (lf 1237139)) (node (lf 65424633258007) (lf 12482723856) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 1008906378532159542) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130777) (lf 1004423677142073424) (lf 16712130777) (lf 16712130777))) (node (node (lf 121508719730843) (lf 94568939323436) (lf 891813888537444408) (lf 121508719730843)) (node (lf 139100906021021) (lf 9297933718055750565916) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 8265105228598277226574) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 7748461248061741924360) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 107761535647756) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 963872585778118714) (lf 990906274479308880) (lf 8486322024707295297670)) (node (lf 14027415749) (lf 1008900880974118956) (lf 14027415749) (lf 14027415749)) (node (lf 2040037) (lf 76973062479884) (lf 2040037) (lf 2040037))) (node (node (lf 95118293049477) (lf 3539291) (lf 990873289130475540) (lf 95118293049477)) (node (lf 3154468903) (lf 1008926174237950042) (lf 3154468903) (lf 3154468903)) (node (lf 102158438020456222141603906) (lf 123157785346106) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 105015977803836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416458901) (lf 107214866432016) (lf 972885282792341542) (lf 12416458901)) (node (lf 12953526455) (lf 981884780365135888) (lf 12953526455) (lf 12953526455)) (node (lf 136354476007638) (lf 1008911876090298432) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 1098999263142838335) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615890572) (lf 11678277678) (lf 107764756873276) (lf 8117414157133615890572)) (node (lf 1581247) (lf 7084369465202851627036) (lf 1581247) (lf 1581247)) (node (lf 123709890961617) (lf 1117015860944044116) (lf 123709890961617) (lf 123709890961617)) (node (lf 8657838145) (lf 972885280779075592) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 9003001976861882023948) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 1008913531800387648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 11677630510) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 81371108990996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973577) (lf 3228003) (lf 7453313358275015016484) (lf 1140973577)) (node (lf 4362461201) (lf 1135043458626453624) (lf 4362461201) (lf 4362461201)) (node (lf 48933972369429) (lf 14630469704) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 118760409915480) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946378251) (lf 131954482479120) (lf 945863685296504874) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 123151745351696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 9298167925027583557696) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 6051198663690790535176) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 12214362166) (lf 108864805371974) (lf 1826971)) (node (lf 614467) (lf 1116978477548601372) (lf 614467) (lf 614467)) (node (lf 876647) (lf 9298239996915272777818) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8117540244724680163336) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989884648439812) (lf 3457353) (lf 7453313349478921994260) (lf 1188989884648439812)) (node (lf 8633913991695749628042) (lf 136352529055816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 8265006131814288850990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 105014367191076) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 3342709) (lf 936856485639094308) (lf 12013723795)) (node (lf 102816619585683) (lf 94562832187408) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 123159664394326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 1004421477447696454) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537319477269) (lf 89620667334684) (lf 936856486578618418) (lf 33537319477269)) (node (lf 35738222026781) (lf 1008923970718318608) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 1008923970718318664) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 7453223270889304653832) (lf 1056887) (lf 1056887))) (node (node (lf 15100813469) (lf 16107044899) (lf 1098993770953605202) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 102266124582956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 1004392885984198664) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 6936714439023520940044) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 7969822179145682452492) (lf 1204359)) (node (lf 1026915284114751620) (lf 1008913531129298998) (lf 8117504252211544850506) (lf 1026915284114751620)) (node (lf 12175328519692063694914) (lf 8855301941074556616748) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1892551) (lf 860278797688422412) (lf 1892551) (lf 1892551))) (node (node (lf 13624500363) (lf 3342675) (lf 9002902902068126203924) (lf 13624500363)) (node (lf 59926403915789) (lf 131948912214051) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948559) (lf 9298276001523035996206) (lf 16174948559) (lf 16174948559)) (node (lf 7986896947) (lf 122608701292594) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 3539327) (lf 9002983975657512042532) (lf 12282159251)) (node (lf 135802102669491) (lf 688144) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 9298122883533751631926) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114393) (lf 1004421478253002834) (lf 16712114393) (lf 16712114393))) (node (node (lf 103914654638221) (lf 94568939421740) (lf 8117513249515194957880) (lf 103914654638221)) (node (lf 139100905906333) (lf 100066027552796) (lf 139100905906333) (lf 139100905906333)) (node (lf 778319) (lf 9150566958536455831630) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 9002839845076273135624) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 7674755338759085572108) (lf 9463472261)) (node (lf 12416508041) (lf 1008913531397734458) (lf 990910672525819992) (lf 12416508041)) (node (lf 13624713357) (lf 9150548925446248644652) (lf 13624713357) (lf 13624713357)) (node (lf 7449976939) (lf 1004392886789505044) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3277149) (lf 882796797435887652) (lf 774704907278172292)) (node (lf 96218744414351) (lf 1117012567442522202) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 12885491776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 122608835657798) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14564139157) (lf 13086818320) (lf 945847188461338662) (lf 14564139157)) (node (lf 16711622839) (lf 105557948629008) (lf 16711622839) (lf 16711622839)) (node (lf 51133398212635) (lf 8265069192104676802624) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707))) (node (node (lf 221207) (lf 878304193596047406) (lf 891816087560699964) (lf 221207)) (node (lf 1581121) (lf 864776895999770652) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 1135043453861691476) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050817) (lf 7674755336560062316552) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 882795696850501652) (lf 11208302727)) (node (lf 129204361732267) (lf 1135012670153392192) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929432590) (lf 136351119769646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314407980) (lf 860290893927120932) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5435957261) (lf 3195245) (lf 828752498637864996) (lf 5435957261)) (node (lf 7583834157) (lf 85766739034128) (lf 7583834157) (lf 7583834157)) (node (lf 64327672078421) (lf 16912449608) (lf 64327672078421) (lf 64327672078421)) (node (lf 138555110105316) (lf 120959433171036) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 6107389979) (lf 878296495806578716) (lf 1098986072627380266) (lf 6107389979)) (node (lf 103916399583387) (lf 113255335444496) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 113255335444552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067049149) (lf 7305577260705321746440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564815) (lf 13087801408) (lf 972888583340490826) (lf 1564815)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 105013293342740) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 9003001974662858768392) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122437) (lf 3244363) (lf 9002839851673342902292) (lf 1122437)) (node (lf 3020251149) (lf 963883580894396494) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 927837185985019950) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 860288695038050342) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 3449251) (lf 107763146260516) (lf 14161436819)) (node (lf 837769598262853778) (lf 1116987273641295888) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 119311441748119) (lf 131956025983066) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 945866978798223434) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 981874339434151964) (lf 882808893406150712) (lf 51131384569877)) (node (lf 35738221912093) (lf 1135026961187029008) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861148) (lf 1117012562409111624) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007727) (lf 9002749773083725561864) (lf 1007727) (lf 1007727))) (node (node (lf 303139) (lf 16643981347) (lf 120959433277532) (lf 303139)) (node (lf 118211393151111) (lf 11543412780) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 122608700948488) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 7748371178268217606156) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p36728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d499052af8b4a4aba974c20d25d14ade1dd92b6a75f181436b53ad84ba00ba405c80b03891ff646287fd02114eae2f586d691572344455484991fe21229d4c25b06d144e60b281aca0d741ac89c53a783f20f3a9d2d32b11e90b163d082c503c54e8e035862b08114e8606680c9005d4e7e1dd86f502360c929cec5990f6e16c289ad13509aa138c8485135a3e2137484944cd87c21332835d13509ba41aa9cdc15903094e6626e91f2a72f1ebc2ce9391095222c44598917121a231c4529327037613da9cac7af0a4a15d49be939383d6234c0c2880790ce201a9c8c15f0e6612a42a2538f8e760daa9c6d0f920be136c87e45b58b3216d21f2c04307c94e2e2d285a10a6d4e2633b86750bf54e1e1dd811b06414e160f58575270716643d7932727031c249bfc8cb11fb23fc47e537d8b3207ac2ba85b0a6f742648fe84d723ed4de63c487910ed1133635a84cca6ef058c05881aca6eb1eec3b544cd81fe13329b9c7bb25da18a42fd537187be19442fd436d87720db29b7c1c703a205229b6c645010a177412b88db1067216c419536b839e07740a45369a6ba4d9e0f981d103614d9607a84cea6c71e2c3b753618b46169426446298c5218943d0535f84b60daa179c20505e54d760f98148a6b70b6c63d535987c203d426653578e760db2976c7bb25d94d561f084cc8fcf23143f3535382360c9a9a8c3dd0c3e10129a7d1d923ca115c8f7436f87720dba9a6c3b90e760dba9a5c16503654d26328809f04e90b361de82cca68f0edc0fa83c8843f081c306821ea3c7191432391e2a68b0b249a1c6830cfe17ea9a0c203010a096298dd31b23110f463e583d088cb10d42328452a637191410180852636096494487eaa67f037c0718f42a67b1e9c3ab533b823a143a99cc1c703a2052a99bc203011a096299ac20705524ca2999c1c703a20542998c60d0dad4cbe075803d09ba4ac4996d2a902114cae46287fca653011c10f4fd58ece1b627e9cfd309ca136c7ea4fd39fa613747ef53278a4a16c2992c7bf0edd4c8e3e581fd079d4c861ce87bf079d4c7e3d583c6a63b16643d984930b654c6e04292cca50f17fc9435319a512204298bc60921fd4c5641e87f88e4f4bfc3dc87a08b9b1f2c2e647198e321c9c3d05313811a095a41ec905107917362d081fd0b994c4698886030c02480a988d0ff0bfe44020a9d1ed0bfe47ba0a7c14f0392054a987c0ff09a10c6e1d9831aa61b00cc817530b87ba0194068840885f700bc08f82fb06494c262d2926d260f00bc0b081e2a60b2324400c90d10014c0e0fc9301823a054297fc7370e6a17ea97ec3b70f8a0ce41e852fb876e0f4223cc5a701a211e297cc863119f234446752f787361daa97ac04501de00ba979c11b03f20cdc0a852f18e66057c1aa52ef87721d0c976c6750f414bae0fe83d0a5d31ad407f8302836f1a942fd86f10db506d60da81c7036d4b1e2ee92c70cc14b9e10a92e580ea4b8e40987e1920e1f82970c67b0d2d4b7e303918ca5bb069408852db80ae01da96cc73b0f414b5e3dd8768a5ab085432f92d391c22052968c7390ed14b3e3a68660a59b00cc06d80a8a5971974964c5dd258f237448288d4a58b1d3427286cc843307fc01d8218a587190c32e52c18e9e197a95fc1f902994af60f9814ca57702fc0c6819903c5238647c88e0a5731d3c36647d58faa23cc3664219853e086295bc6ff024e0c9243dc87b120a204295ac1350252078a959c4dd01d6042a958c60304314abe37f81270a1d4ab60f581c50b62202448b88c6a557042c954c8170ff723ac3fd52a790f624143f552a58e261c6c3d052a382fa02ba950c49f253f19e434b529d839607241668799064d4a6e33d82cca533211448b88faa52f4a5c14982911ea54a5e7a082991ef94a5604980bea52716842e646638e2e1c943d0465f8cc6174432f5291826e4a3e09581e2a51b190c33052838bf61a1c35387a081df03c407781e2a4f720f448288f088f31a1423c42cb877a0b2a3b9c5a70d0a11f23b8c7710f0e1dca92dc20d24b5002600480032505209e2d384788fbb1f744134871918a21c2414d27b105121a6482887a8f9f1f3c434528b888a444a944c9051051001e00380030c8a095a943c74f0cc1454e08e81e2913b1914321915290d71f5444e48438faa210a3e8c7d110d54a163079272a507190c211528190fe23e444d481f903e241c41f47d98fb220c293fc66124fb21ec93dc90511b9220e483881e858f0ef416347d98fb2220a93cc81f120e20aa93bc6090c0e3fe240ec905103949d61ed83e490832104416c8f9105949ce103821ea4e303d4088526f919a1fde47787f6a4db0484092802e823f048c08f802ea4d7046408b802e879f0edc1e752698e72059c2af52678b46127c2148478a4cb213c48b8908a4c703cc18146df8f1e1e2c12e82ca8db31b7c2f186d8a4c30a4c148827b2029400688e82992001497e8928299200d49768c684d32315496e07986ab060549660e481d10365495e0f9811b02a149560e581d3036508560ff8214a4a71e3c3c3816506d9296e9288a5b12760b6c4e05251a4a2274416b8956a4a30b64171892aa49f1e3c3c6924d80c6019c0f1524b85b20b8c5885249808a04427f1d249249600cc01b8fe2a49749247ab803b1e7d492601a8039007a3d02923c1f1078d) (ReplayFast.packedGroup 6 0x2ca41c68cbb062e1cc40ac83b1077e15dc3d481eb0b320dcc50189ff09264c7446388c9272e213c40088f3043608741ab8355030a1d6499e92ed0c8a1a7407494130682212c199927523110c5e3988159076215dc3d481eb0b320dcc23f85b3118e2324427880111e60d540c3875905da2ca41a080d50d161f6c46b8113062e1b841928caca82b046c1925413907a203c17986eb0cce235a45ad4131a16128c3e3869725c21e7c62f88b5199a0b5c5945413a81e504666682e316514f0e33493c2a81f1f2c0fe9400a81b1cfc0b482fd06e1502e12d82caa8134ba41b85407890a3372a02c8b10ffd22d61a088b4a80710d4226540186824bea9ffc75927fb201c48953fb82be1ccc1ab53f98b0e3404679873309ae15129fbc57519e54fd60af8546a7e709dc15753f1849e0aba9f7c1cb03b2052a9f6c5650e621ea42c48d0119e6057c1ab8855109e233c43c89090b62151426a8756a7d72ca49f4c48f19b94dee9bd85b2a7cf128c2c693e583f6172a9f1c58d0b954f860fb936ca7bf059c2b053dd8cd211729edc72f0a8d4f6643c8910a7af10a42b053d58c024f4e14f821927a34b4c33053cf892233729e4c1eb27914f362468cdca79710a423c53c9a63a4f1e98281869007122424988031a154f1697c85b2a787031422e53c18e7215829dfc66907d2117a9dec3e908294eee0ad872f095215129dcc67b05954ede34282caa75316cc23f848d0902342c94f8ce6a72f232440088c7109e0dcc1c68cbb02b21cc41ab8187049e028c1574803a542339a3fbc7f710054e461c68304a70b1cbc2a2538383b205429bdc75926e723cc46443d1876e0f429b6c58f0b9520ce419880ca6bf235c463405d80b601740f1535383f24bea9a2c1c511b54cbe3d485770b614c9e33d82c8a63f215c469531b81fe1ad418253138026007c08852ed8eae17fc3ac52eb851a4c6a973c20926e50b161de82c4a577011495d52cf84064db2232c3df08c90bee1dd82faa55b166495652c58dce4e5a958c52527054a8e1dd9352a53b0ef49a25247806e4b9a48fc5252709247689a937a92371ebc993491980724a8a48bc5ff258924562ff92ce921b0ee49d4490b8b364e42483c73725d924161de935e91ff0ebc98f48f983fe4cba477c647262523463e48696918b073494e48b58f8e4baa178c03d2561081610282f0842307fc10842558406095212cc20304b1095e1018256884f0f5c21345b38b3216ca18ec3b3063908ae100822a844f08041134229840208a2112c2010449108e1eb842286330ecc18c435387620d4a10bc1ff042d084e0ff821285eb081417a4867875e491a1e3c3af078d12ee1ec84ba87ef0f541fb43f987aa0fe21fdc3d507f512de1ec84b6897f0f6425f44b987b212e22a1c59b0a85151e2cd854688bb167c22e480990ce2022432c86710c9215e4338856838b23440e2480591a22012446c8d1111921e646888b490b7234443c401190b6004241dc85b1075206e42d881a8feb216c3fa47e990b61fa23ebc8c50fad230646288c09127231444947f3918a1fca476c8ef11d9222e477888a90ef23bc43b48a191fe2282453c8ff114d21d647f887491e7243448548b3921a22ca428c90d10a1235e48b88d68fb7245c3ed48b1922e22c2451c9171145221e48b8886909f245c4274845922e2112475c8eb11e522fe47588be915f23ac457485991d62162426c8eb109919ce47c8672917b23e445e487f91f221fa41bc8f9106d1fbe47c87ee915b241c4564891920e224241ac9071069203e482880e8f9b24143e64897920a225a3c2c91f0f0923a648c878491b724743c248d992361e1246bc9150f0919ce47486728bbb23642ee48d591ae1772407c8d50bb9203646d85dc838b20340e24809901e07123edc809038900463ed80108faf1f5c00847d38fa600423e6c7cd00214ed621a846308a50d461d8835086ab0ec41aa435787620d5a2a2c59b0a8913de2ce84f689f3167427c44618b3e118222fc59f08bd10861eb8420884b0f5c212441f87ae107a25ec3d9097916c62cc85b08b5b16642d645af8b3216ba9cec1f127394e3e1dc938e87cb0f6c1f243d183fa0f429d9c79326c54cee2d2933aa6e3082c9b8535787724d5a9b2c3e126c94c5e3039316a653081c994531d83de4c7299bc647266d4c3e35a930e8433180410c52f187624bc294dc3bd25354ec63039274a4d3162c93442c9877a0b22167c3bd059d11f62d3847c84df082c1374273841609ca138c20b04e1156e2d1855a886b0f7c21a5263841a498a23bc5a708ed11d62d3847488f7169c23d432387760c8a193c3bb064d0ca61dd832889930f84264437187720dc21b5c3b906d50da61dc8368846f082411b4275841609d217fc20d05fd0c0e106830289a30f8426844cb87c2132a203c3dd080d144e2d285128a231694288450f8b4a143a190c3bb06410c961dd83248dbf032436f4307841a0c1a180c20d06010c16106830484ef082c13b440987ba1022202c3dd080910061ee840088070f7420144cf87c2133a285c5a50a1514362d2850c87970edc1e543cd876e0f321e4c3b7079117262d085c8a4cf19e493345638b46158a2afc5a30abd15762d1855c8ac3168c2b045c78b42171a2e2c5a10b89172e2d085caa7470f749d1539f867e4e7a9b0c3e126c14d261059348a643)) (q (ReplayFast.packedGroup 6 0x4ffc0c353e9808a02fa9ebd405030d4f3e12e82caa76f074c2b05153845a0b24163879922a54db611682cd22a707641934d0ba65620c2683c62b00d6101a673c22d0645317e1c6936c9813096c594c0d1276d0c5e5948c091a160c5c23f915319ce19e462f8d07272f1f1c34b5153a80e0c5a687c1f722a534061dc943c80bb010402e802e999b189c2034cbb8e724f5a62fd3e9062d30269e783169767046c0a64a058bc217c436d4a0384c2510a500c609265127fe45388ca921b22cc464431796523404666831705ba302218bcd01199a2ca44ff80bd14060b8c68582d718be4d8c6878317140a28044868cbb06f2409406c8fa504920aca4ffcd01199a2ca45d982e305ae342c62f8a0326c6343c4ff8d070f8e4b829b1c7bb25c134066808317288934069cb8b2927f22ecc9b180a3062e4c8c6839421062e0b6c62f936d19764c8c683944d1a0147163c9940a9a034c744638a03062e47149e4941902aa056c0ac941f1a014d8e18b93231a0e508418b82db18be4d8c65d944d28594d8e9b1944b03960f3aa26c31706fa4e9c687544ba6c6096c1e582ab04720b1aa16c3172646341c98e88c705b6317c5019025238a03647d29419055650b412281cb07915066427824f04b632ec0ac941906ae343c39985871a0150862bb8d0f0f7e5082a24c8a3288f231c2da544385ee00baa0fd41f197550b6163823b05554fae0ac93eaa83b05840b1802ea7d70df49f553ed82ce06ca9a6c165269949563c487910edd33763fa88e694072ca418b8cdd165250b450183171a0e511ca1c8ccd05ba0b5c604925518bd2436a0e81cb1219495618b8a05140202f415882b3049e096c10e92551a1e1eec2c994430edd495665d8317287233341bc93ed24aa08f494d54479652280c18b8d0b05c63334a22c341268d24360b2890d04b650740d680f30556012c9d054438c5e4bfaa20c6f70f4150fe338845ca87b1cfc1b6943b8d5e1e82a1cc1f5286f1f241e754358096087aa19c04b24e550c63c582cca85f218c46785b4a83b0594a0e542d862e07b40f78ccd2646341aa15c74306dd50a639c85850edd509e12d940b03a64d32a12c15906ee061aa11c1e7279a0cce1be8332a83f1d141b74a0394062eca9e6c5770f5216ca9d3c7bf274d4db69d3936384b61e1c3c5836f03a6502a501cb29062e280c66eccdd2646333266ec4a326c5280e6838b2926da33343db81e713fe343ca0f87bb19ba50842d993cd19760c5c16e82d71812280c62f5421862e15942b5876f0e7234029e6c37702b227fc68787bb03ce0c5c5028a011196231c46488751162200431a862f25fe1dbc2b28187030a03649e6541f96524d8e1718d0a94071cec12d934d0562074c2239363281527fe3db81e7062e280c4ff83830aee0b8c2d98d0b05ba0b5c604833318be32ec33d825b059208f4156536d83f24db2a0ec25b28161e4c1b754198aee05649e480a3062e0b8460482b1049e0b6c62f825b197605649f5c73106ad4db618b83410791454e3e385ca8cdf182c93a45478b4a454a18bc66f062e151c23f936d1a0e4eb63e393e0a6db4fac2a3c66f062e151c3e381f726da128c3374547862e07cc2a3482990ee23322a3c5471652341ca0c8ccd05ba302416b8c5f03de20a2679c10f021a00ba414cccd0f6e0c5c1b980bd19ba33cc2da88d310ca219c195866f0cf60c5c5028a011052043c08693a125360b2c11793ac905306bc0e9936f04864a6a2a3c3171652341ca0c8ccd05ba30241cf8d0f072632ec39882d70f6e07bc1b985650b66231c46488b111e61d649768565062e30241cf8d0f072632ec398866f0d120dcc4ff858927da3404322815f0a8e197441488eea83709441ab5419995a19baa0bc8a709f1504e298930099e7148c679466f9a162ca4337831707324fe2a08d3a10595500616382cd0cfe09d2337c2e319990c5e59483172802342c3dd866f18120b743488ccca80319bc9fcc2e1181119be3378b28a7cf07640a4480389464b82337c66f062e200c9f38d06a7ef07ec2e453e78f764f9a794c4a327c9200e18b866f0f76200c18b866f0f760e5465d839b199a2ecc5028a0105ae317c33d86350c5e4bfc9fb8cdd05ae317c1de87b7176605640f4831706e616cc46588c7119221d44588801030a061c06c93cd0ed2337467986db0a461a943d0938b1e514f369fc8416a753047c19348b5818e117a337cd0b062e0e6ca0843179a1e2ecc45a8d07062e30241d5866f272f342c656c7c90d2123b63a285628d2307e4a00466fa79a0dcc2bb86570f5207ac2d988c9119a23cc47687590efe1a4218bc3171a162ecc68788b51a0e15dc0f58b290cde0e946568ccd0f520dcc5028a0119ba123c2d988d305ae219462f88ff0cf64b8412d832b0592502c3c3823d0486074c0e581d906e20abc0a480f301764e82656cccd1652341c2bb87a903d60dcc23f85b31192234c16b880110ca317c47f832b0cf6502c12d82c903b2072c0f58373047a090c15781490146040c0c5484b8a3a0fa4375c6ed022a13e2337cd0b04f215dc3d481eb06e6280c4ff87c9071a32ec19993a919b90cce3988159076215dc3d481eb0b32231c464884f100223cc1ab8355030a061c3ac875725da0214322869d01d2197446e9289107a203c12b82f30dd619bc46b43179766343c45a8d072822) (q (ReplayFast.packedGroup 6 0x3a3601e8e8d1d9e0bb4a9e8279042a2054470953f1d220a9ca9c8eaf1dc618f4764c6610ea63b7422395330d1e3b2295cc4dd0d364ae2a9fc34d007a0bb47468ecf2a7a09e410a881711d620649958811112e4a240758201056e23bc760953f09ba1a6c95986cd097a15c42208edcaa7f0bb4a8a553d9cfe3a4413d88f92a2954ee1dc83bb28b554e61dc83bd2a2554de15b8e90aa6b191448a4307804a0c1aa99c2132a634b4c32e4e8181b23a0410a552f9bf600cc7104c7985a60b7463c552d85b60b8c63855258d524d521a6c34d0486076c0e682412a4a0522a95c24302a154a60ed81cd02a154961dd834d077a188411b801327625492a93c75329f154961a683bb077a188411b801f00260904121823d1cc237ec01b9525042220643f98ea51bf60edc08881752a4e38840d280bd1d5e0f045fc552781b25484055552584f209eca7e8e90aa471c7c31d5521810a021c748950f1d81547e381863aaa3b191c4199336aa372bbc5f282d717f153f61dc83bb077a09c4a7e826eaa330b8c16d8c72aa2f1aa49ac551587720eec7748e7b1d35544e0498276aa230214054550f87720ef4a86c651013e09daa85d4cf122d5426995810aaa0f191c21155059022085aa81c8ab09f1540697182148faf1f5c40c54ff8c5601ac11b54fd8bd253ee00e8236a9f3180410a92d3251953de4088819102a21a43f988e1084602a4245865ca9eb021ca6f54f380c2101aa76c08d0c8e1092a75c0870159537e40c87f301594e5640b88eb0d8d3a3e35486d49d1b0ee41dd8e8981fe1ad41834e8391c2196a740d4df015139fe1dc83bd29c137e6027860f24e90d361a6803127623a0a1a6c34d1bf1397666582d718b937e66fc8e5d049253ac73ec1db039a052273dc6ab06010d367468e8929da3a3c1dc87970f1e0edc1a68e810ed61d3c6678bb51c3f0ddc65e434da9da3a3c2ff8e8907760ee4a2d8e7d020637e472e87970f1e0edc1b983a507421d1c3b482791cfe0aa473d8e1f0c8a021433088dd11ca4a243f98257015253c416b87470bfe191433088e311d61a741db94f3069a1b3436393950b1a3322a79c64507720ef41db8cb1189e4d0416c928911ba196a744d4ed07760ee4a2d8e7d1bf2397402587970f1e0ef41db8e8924e617841388e8d1cf653cc0d4876907453a2674683bb0772516c73e94ed1cfe39ec6fc8e5d043a09e40ba8e8f0c8a53cc99a81a91c3e3a24042891519ba02b2a79ce8f0f2e0ee43c78e810ed61d3c1a58cbc9cff3a3c6fc8e5d0f2e1e3c1db82a31d1a1dac740874f199e0f041238e7ea9e3021405654ef81b202a2a76cdf91cba012c30692751d0553ae6fc82471cb9537e3f78814a99701343374df9a9be092c6fc80371d06181ca6588190fce1fcc93a80491c3e0a4406c94e98152002c03954e7809a4ec2a65d4df049637e401b94cb042d53960d39248a9c72e8c5d0837917695386049826ea9bf531474154d3807a534aa62c60703b60734a6254dd8c0a1b6aa6dc4fb26b1536627d94d78c3e101aa6ac6a301da12eaa69d32d042d534610a86cb299f23ac40b54cd809a49d2a65c6011d19532630583e4a98f1a7436554c5a4ea530c0268148a987181c1f254c18d524d92a56c4a1295952fe1d8873111ad51760e581d328b935966b294bf1ac6122c5ab54bf8926121c5a84d6596b235942448d82a97b17ac20294b8a977082c10482c8a9731314289543b8d6650ea3acc7310eb14f3e01793a1279d52de01e8210a96b079c0c354b385960b3412f82310bf552c60fd811d0b921e2428854af8dce148438454ad8f8e4a4aa55c1d10ac550fe063943e915304740a548a38132023c226488b83de0314a3185b48ef3031445488a31116231c22f8779292152a60fc83c8a94f00dc3018077294b4b8c10b54a382e21d142af54538f52514aa50c7c30e55527e0fd93e38f7a4f8aa4ec1590e620d52a4dc58d293550860fe9420a9371ef41ca876ea9331ea42b485b2a92f07dc2e4549587320f3aa49c78b249e0b32a48c1ef091e16d2a47c6ed022a0c72a44c343291152362bb8186a917206c40654898f8a4bea9fcc37d27f1521e07c802ea5eb024c10592f4a78f15c42b78db8a0a307ac0ad856b20434f1c2d84ff585320a4c7fa4feda0420a4486f417f82fe06047f64b939726310c2b58b96972715a42bb8b92a0034004149829120a152161d887310cd2235aa41c1270a255206373870a81f303f407c81e2a8ff1cbc2b6933ca8fb0ee40b281e2a8f705941b7547982ce10bc2b054778f0e1a5aa3ac68501a211eaa21c11528854d361cb934ca8e71ccc9fa4d679ace2d9c2408b5a9acf123c2448d66a8e3164c3b7546f82ca4d5aa36c6ab0db551ae21a8450a8d300fc05f544b8d0a512a194c2c703b20ca2a33c64f04e951963978758a7ff4ffc0c253738ae64dcaa31c45d28c3222c466545f817a0e4c9a5545d817a06b2a2dc0f305fd51660938510a8af15cc3989373a67a4dcc98e5455823a1442a29c5b126e61d5aa28c0c5018632229bdc7a926f5513e9d082cca89b0f841ef855ca8970344166544585b62fc2a21c6ed063550f623c93491651507e214941ea82f505c444542d822a1bb49a254218f96172aa0fc7870f161584a0cc1d3104d501e19a92fb26db1e243c5936ca80b4ff40c353ff900a21529fcc1590e62) (ReplayFast.packedGroup 6 0x190c29d841e8e474dac391938a9f0f16942d38f86aa6b0a34a9a44d18be21342a84c5a10b462f646d9856b1b7153de2d185a7292f027c3288434a75b007405f53a58c1a4ca29b0c35907453e362d285a31f194c569d286cca61f1fbc3e952d9837616d296ad50100f54b1e15b82289f5b16942d18faca5571aa49b04fad81ea132a7c6c3e1261d3e1e03084028b231ef42c8949697a32f642b48bd09edb128c9d64f6183f20d1497d491b8b3215cc360891b26fe1c2a7afc7bb25b1298e19d83268ff703a434e8109262a0bd21fac05904510f8e14f82f087b3010c0278031094e0f8c1ec8f7f07ea3f4c221843d1f9e3f847e2829f0c0218ae10a85dd810e190ca7b43f5809e010c1ec8f7f07c603ac01880170bba174c34c86a31f1a298c7d6862b0ff63f1421e84371fc23f7c7e783f50fd64a24182834906b23d7a3fdc41907b2010c1f18f6102fa1fea7b0c08708320f6402180310bba176c05687eb10d2109429d87fb8ff63f7a7afd27f1f0d298e14d92aa8bbb010c1ec804f1efe1774315c29f1fc1177602183d90bba3f1404383e301d600c43fd8fdf02fa14ec31580ac8ff7010c7e28087009e3dfc01884431f9e3f84300864329ee0862315c4bd112e1faa2eec04f00860f647bf83e3006210f421b8fe11fbe3f3c14f860107ea10263f9881904290fd606f891887b30f8c26e869b01d6010c02783d907ea18442048f7d0bfe1fec25d889b10d6225c43f88f1122e3dec221843d1ef23ddc32193410bba115c1008f750c563db23fdc4dd0d3603ac021804f0062004c2748a6311e223d4434932b256605f47bd8443087a1fea531c4e90086013c0188013122e04247bd87f9088610f443487fb9ef23ddc9a0845508ae100c7ba440983fe00c420443f587c6010c027803107ea3df40ff84098812205caa9440989ba03ac3fd810887eb17fc1f184dd0d3603ac021804f0062004c1ec84091ec20a647af8f7b088610f47bc8f77010e4b1c9a08885110221a443f87f510d6237405484bb0cba13a4248840714c63dd400883f511a93d7e26e80eb02fa3d7c48a52c788aa115c2028f749ec3013c01883e3008610243218f77087a10dc7bd8f7905321d347b0868f0cbd3d860be84dd01d63d7ea8488e48813137407580311db90f8e021804f009a00c400983d91eae3dac0ff86030d360f8c221843d1ec63da47b0829f08121b149a0845508ae10147af46c587122212204c6430c22187c46a8f5f10fe115c9a043e3809a010c7b5869b009e3d5c1f180311ece13647b4829f0e9a10243628f6301be1a3c3178b6e8d8b180c96387030d8a0e2447b52c78c761a2496a4409809e010c0268f57053e1a6c30181ff00260f6421b84431ec23d9c04386430e9a245429d92c711ba18441ec8869112e203c21384b708aa0fcc27484091ebd555639c855aa55705ec9558214aaa70a44178481f903e0bd2a9cc0db015d54de04380a8a907051409981e2a683021c3218422a5734ae40bd88f526564aca93fc645051a4d027a3c73b0ed53b7699682189dab1bfca414eab810e190c93f84229d3300ec01b8f46862b174c10a42bb87720edc0d482ba857b1c8418b42278296092c0a641779cc23a341a681771d363884721869f007a03a474882bd062a0adc11349b98c061a7410b82f3103f20f440842279372204410b85d30b9e0bcc40f82269373207441e8eaa862b398474c8ed51c421a7c7488e8d1d3600f46f3834d04020ee41d683bd076e0c2c18a8ea52a6e3b7477487231372313c6288317069e0bbc3d88ee30e16180432288fb042e235c4088613101d3b761a6869f1d2208042728edd035654e413c82f110224a2447784411d8154e61dc83b7074154de1a68e210d3e54da74cce212a723a6215ece21077a0af462b95398d3e545674882b706990af672184e309c23ba415e8edc9d5b1814354871f0db53a5e1858e969c6b330c62b82d117fd1a8647e88528d3f0a9c73f422381da088a1c4c81b04290af61dc83b703560aee3b383a484471a8c25e41779d5e39840e681d502ee06b411182b307720edc5fb8bf906ee2e32111c29d1c6905de73081771c85081673f8e9082ef3a3474d834d07720ef40bb95151d2105de074803d2a1e54e47608ee30c7a17842f883d70c02085c408881b107a08143a38176840b0d3410083bd0dba3ba434e874f101a0bcc1118c6082ef00f46f38601053a085c4088817102a4a2441e885911c205dc7488ead2a7105de074834d075a0d2c322825504b20bd41c38389040a196c15e82bb01161a7c35087b502ee0c4c9a25551801e0bd2aa7c6450cc1553638f86d8aa970de45fc55498e5218eaaa2c865120554561a582b7189d3ae647588e29d6f03d49244ead8c7a1982755c2270bb20bca74bc2b718993a367468e971cc1348e1be8d229d330ef462b4e97869a0ee41dd83bd1cf60bfc18080250be2178c13b8e971c723a6499a8eb9056e3aac1238eac9d570ef41db95149d2f0ee41dd82ff0602178c2f883bd004a09dc74b8e7b069a1e5c3c78e211d224cd43b58eaf056e1d3c6304e979c6a091c755834d07720eec1de83b7060217c42f19539266a3a5caa28eb6aa8f20741145545856e54561e08c509d1b0bb474686032a29550e322865c9cf70ee41dd8e7a9d1b54ec7108e8d1c85550626e953f81d64cb2a9ec05500e5)))) (q (q (ReplayFast.packedGroup 6 0xb6c5f6567b961a0b5457d56798f5215cc2d856778b061712a0bd41708bd58460b4961106d959d62bb838325f159ce0098404a78b15842ad816b26a9307e3db93c510cd2fbe3d985b4961f2c3cafe8afd17de307ab38d40103c55296a528072acdf03ec0f1566d8c0a181c7de52d5806e4b52acdc5e70bca566ab35c61907f559a615b88eeaccf05c40b484ceab670154ad95665824e0c9ab31d65f07e959862468afaacbf2074b2ec8110425465e8cb921b0e0e1052aa3d5471021596e29386c10e215966b158c78acaf2c9cb2ac48519c949be24787af24dd3a0e7418814aca3191432e800791ba239c944881b000e085263cd65118f2594416f95eea4df07bc29485b524de03921fac61907e9594e181836caca35814603562381f6588ab27c83510260852b26c6bd101d544601d84092a21475e01d8409015521ee7dd881fa3ae103c8fd41b98d3a207a0c5c87b084906260c481b90315592e01e8214ac930a4c148902aac8f101406682c6ac8b158c2ca4d1b9b7635141968d1aa1830a04860563383560eaa587cb0f05be0b8416a8b04ac6358c4b19564384ce0e8a5a5cb4b05be0b8459f5279812249e2b20d59f071e4a52b1fd0ff05323fe2b1ed11305323ff2b1dc7af2ab958e62c38768ac6f43ec87b84111ee558d60b88370a193447414090c8ac67432c13f9004ac170324b05563185320a047f9562fa2260a04863562d878e5514387562b8f161a42b14c6e9123550060e99401058d589e0b881670751317659382d318b958960348503080d588e1ad830498f357ec6654b4b96b20b7469c4b0f98f22d2c1688b0e8fbf1f7c03a56219ffa03647bc53ad80264eb2b0fc88d120149e60c980be845349e4114561da1f63dcc20790f2ac3707c4a1756198a625152b0bc06b26a120a641485b4920700d47b9431d91f6240c4228865063a06ec1e3540186be026ca00561586be09d2b09c79f0f3a0c0c180835b2c2303dc0f1560f83e25572b06c1eb2ab9582e04982c6ac130fa427c560783e214a4a17560595de0b8c5fc52f9a73a4be4433542f8f6e50bc43356038e664d7ab00cbe505b62bbaaffc025017d57f6afe82db05b22bd2afecbe905c62bb2afdc2dd164d5576294955d0b6957e62c98110abef08b453155f58fe654da057c6e90e1d02ae0578003015557ce0309350abe34dfc2da55ef85c22c6246cc8d90e1d57b606c8aeeabd72bf45f7c2d717dd57a61608686abcf018420255e58d3a03a417a55e388d256eaaf0d5e1052e0a5480255e19fee0a6487755df856a08a2085c10b001e02b2ac8c0e92b2105860b08100ab6700dcad955338c0254ca76ec03b1db954761eb951ca79f52ec9e754b3a68652caa3bc79328ed4b3e14692ce88cb192423242fb8bee0bea486c5671219246e3d2891aa57317fc95c5539806654e23bcc4850ef1222e244888aa91b07aca4652c58a3e4b12ad7c1eb2b5d565e2b59596abbb00f410b4f5f87723d7a1f1c1ff07c54f1e2b593c6a9270334a4953bf89064efa9ddc56f2775575e14695d6ab6b1f2497d4123824656d2531c11b14c552e637b94b8a96314c4a58549d86fa5272a4dc73b293551e62c49478a79b07ac9e64cbb8b0e32eaa09c1fb282523be10188ee85e307fc17848678f6e219aad5c49d2b5549a62d19268a29b0a3c13d914cabb70e8caecc3ab02ca0dc2307c60f26694c5626e9314abaf02143228256abab012cae9c1a9022157460778110a8b31bfca2c55cf8c3618743d0549583ea525248dc52512350c6e374831aab9b182412655cb8126023c1654b618b66518422f4b5596c235f45aa84891ac135965b28d64ab93059c2af55c783ee171a5b0cb61091e12146ce4b6196f612045b055c58f321e4c35b9388ab8717b42f2863aab833edc20691d2a97b07440e481ae9b47007c09094bc96cb2d94ae084850922368aae0cb6516c6120c5c055bf8c9210d25b2c48f091a12045b255bd8b12133aaddc623080956e63cf87990b4a049428895b780ca078aadac233064d3f2669f84851a6d345e68c84851a2d3d3e7e480e301be3d3a7e4cfc901b24112ad9d50100e556c6a1d8304ab5f15ac2d848bd917a226aad6c67d0bf556ae2c184292b53507c2e581c703961584ad3c793104d5696062848b0cd2117aad1c1fd0f961722ab4d3410c861154ab4865cab434b8c039559f812609d2acec78b0f261da27b0c7c51ec10f360fa83ccab3749ac0a4559989ae138c77692ab1da5565e0ad9592921b145c485890d0b5d56560f58184a93307bc2449498ab2707ac0c3542583d2509298ac03d2629564634e82f2ab1f225c25d4bd3834a024c15393e897a32f445e9558d8f5e414298cc1ff05e24c64477487190e2206278fc4e109b63c7aac5c03525b556261cb876cab0f03cc0885585802649d2954d2a92af5560e40c932b020956060d293e8aaff03ac26b8108aafb03ac26e8108a99f533c10b557b807a0422abcc8e10cb155de0498272aaeb362c2b98da0aae7007c05e9248aae305d4088556f8c1e012c93a556d804a0442779c4431de555ae0ba87470b2955a634484a48a7f005c93a453d8a7e14f49a255679d164e8c77c47238c160f94391556580760852ab1c6ab2ac303cc182555f8e12236647e88d8a62b1a6c98a92b2aabb4dfc387555b851a53c2aacc2a92749555e0d5876aaaa7) (q (ReplayFast.packedGroup 6 0x47ea17dc79905f60c94b8893889f4f3e9c06c9026a2c73e64071919aa27b3edc07191e8a21f47a47db844b01c615945ad8b3f16622d5c854c7b1273a4dfca214d39890256345704d1fa21e44f48b1921d21524c6491a4c85990a0b5c69c481f97de4dfc3d7881f23f25574057870d0dce1d3468f51698f261e648b4573b82b259f26abc7a51aad5aae01d96aaacdf1e7c3ce80f72cdd5ce63c9878b073e5cde36d876aae6b026cb8e482990521052b99c03d21255cc63d883c6ac231e7c3c9879d055a5844b8e572f978634941be8d56ae5b32c46638ba32e570ec4b0157298db61da2b88c02d0609280e50197112e395c9e6628cb1198e242c66157258d560c0ab91cd4d19952f7e5ef8d58ae430b64b834b9ba5f22e6ab8ad71525f25bf2b16c7b12c595c063c982a706da5c72972c03725ca08426eec0671275347637386e91a392f7eb808bdf2cea377240fc81f1fb15c7e5d88ccb07063432b8ec64b04ed5c6eae091e8ae331814b5d57178c0e5aeab8ad70d062d5c4e00a821b27e55c460128304ae1f188c2004bdf97be2f125f1cbe319915bfe03595ba85f7048c17d56a7a80e5a9ab6cc2af05660e4c13b568b8416081c1574a4b94962836506968b0a3e29a2525ca4b15915a2e2948a0c94a35bfc6c14a4b9562147453b4a0d9556148453849c194a228345248a4b13821484b6c4be38f5e32fc651968b17452f7e5ce82d917c52e6e5cd8bde8d0f1e7c3c9879d0f16573cb5d85e10d0d2e6e16c8b9aae1b3324663958d17455c2eb148b9e9a5b056c0ac8d2cae130adc83556f1a5f2219c2b288612b3a23f4b78570797325c161c18c60ae070ddc6274d4d97620ddc65c4d139a7635346a094171a2524ee3cf87930f3a1e2c49d57019bb2355416c8c98adff0b6464156fd9a0a0b6462d56fb8dce4b62b7cc6ab266158260f896dca5b30fa422f8889110e229c46392d92c115bde3cf879d2dd3024404781e2ace31e7c3ce82c1058659c2b52c013002a034ab2cc065080949a63258272898f131c2af4b478136078a49dc629046d24e6b7496588b17130428943b58dd219e45a080c70cee19d449d89390bf61ebc2cc83b50f2619943cc8b3f0a521204b6c8b45023a2d0c2c588db0e662d1c93484c115ba144c0f585752d495ba633d878b0d225814b748c5105ba2c0ab74d60505a60b4458c514d8526453a639ccc1197e5b646624c65960a31f463296e918e5431e8a690e904fa431ab7ac1d306e15bce3608ba8ade31ae43864c7ba4ca1d62588d6f116220b7463d56f185a60b445a656ef87ce144ab01c5992c0656bab76c56b02b64ab2b75c3e129462b0ab74c1ef2c515b9e3258270adcb07ac0ac8bef263e0d42b71c04725293fd614090c29fdb3fd47f656e18f261e2c3b5432984160824106832893331e6409192b7024e56ec4d68512932f26644cb85faadbf223443156dd89020fa42da946111695b6e2478af8adb3031c2409416a5334a6405754818dd25202a81c7b10dd2540ca2156d781e65392b39c4a3252558be0fd86770cf21e2c3cc85312c321724b39962e97d72fac60b56c3ad86053ab6ac209040e0932b5ac4c10d6d5816b0296b52a355b4e5f396d185ae2bc2b67c1ef091216d2b02ccad2c095b360f4838311fe5514b5c4bf397e62c02b65d5bb0a255b260e4850ea4d3130493456c78b265672b62c8670dce52fc42e4c2197e230821aac85506a94ff62bc93fcacb35964b5d56c3823a14da191c209041a0c8ab60c64b2aed5afe9bf870cad7b24243ab48e98b3a4eec39788b311d146768ce91a50b6e46a2b5dc61b0c7556b634095ac909307c43db832d0a3e16d442488caa88f03141f4877908be13e44438777288d5816b028c06ad731e94360870aad6f1214a0b56b5ac0a19ec60356b38da21da2b58c1fd29114c1e9359306a9030454b04484991fa212435c9480ad5f08bc03656ad8b2a1142b02d62b2c090496287850b024a1012a03c3e107ba142a4d6c20d07c21ad42fd4335866a501c462c22d118926ae4d589ad0bf5510e19680ae90931bb408a87930f32229c4249442987f1ccc0af8544987b30f4623851d187d30f6294852118795aae3008214ad5312140629416ad4f49b4288544389ee510c25382ed0d6d1c4635486da8e1b1c443bb870cad4b0f9c5b0568dad1a31f2b4bd6a505a25a5ab52cc7105a62cfab17d5e708021014454801f2b7206440884bf195fe0b5c5f84beb97d60b5c57b4bed97da2bea8b2d1652c5d5a1eb4382d318ed5a8e2909416ad433144b4fc2d3163150fe0b381aea6fb1b043ab458b919e22342d6937d287e159c56e84190b162d1ab4ec0d303c55a6e0f58adcad33161c2b056598c6a5962b4bcc7105ba2c1aa81c90107d20454a8156958dd25a4e3d7960c95f32be42408af6acfb59f42d75691812e09ca89ed13d056e458a8b4c56303a2144a8b2c29322c943268b490c8ad1f031ca0bc115282d4ff63ab93fd03095a3663d86c118e545968b2827b22250d4e3988352a82f0fa43769416a2d309ec1499168ad1707acb18c6e92ab949869309630ad133f6c2db8fdead0f2d249efc2d11619308e0b385890ac1162e2c593de97e72fcc16b8c2297db307416b8becad0b1dd41ab56838dd252fab40c7af0b6959fe08a84f6a7274e4c2d942d585aa0b84581567da60a564ab3dd67b05c2) (ReplayFast.packedGroup 6 0x392236cc5b05b63412234c4f308da11a463a86930f161e64531811b03f631cc12181490b9600b4a724c7589e611a42368a5b18e71e64091832314c6046ca0a81fb04865bdc0a4804501e633cc0884b4581fe133a4ccc5850ed113ce236879908d2048c30d8665161a18d434986750cf226642028b4514c650546328243135a31d42798c73062d13ce0f682d7078a13cc62d8c5318b2315424786e7018a4b62279d451191e324c6448c871ace0fa4a2392d909e6482263ac53722c531ce6648cbf18a2331466087af03de5b725a2c46d08d22c3433c89990cca31945ac4b41969a2cfc5828b4116922d1406384810f5e5bea5acc317164a2c6458d8b03163a2c843d79608961b2d645864b07874a0ab2234c78b18e6145463281fb25261a4c2348b0698e731cc642867918ea58bc64d86650cf258bc5c44d13a93e1b625c4cb891945326e33282d71933314c62a8c592d523132642cb5918e931ce63a8b590c6a321418b8c910cf2028c3c9878b0cca1e646608cc918a2277c4ee8ca3018a1ebc24493890dd231ccb67811d1196231c66188fd110e1c2422f86b90d820f9c667851326ea1da4260837303565c32648c2d7065a3132642c679062e321433c8cc1199232fc65187af091207bcb184c8583da0b5c3d88c5b189a314c62a84892c6131d663e8c75161a19e4b17831716321ec459acb35120222ac6424c7598fa31d45864c7d96320c5c1968b1498eb2c6449c80bd18cd31c6374886098cf319c1b98bde98df59642894a4985ae29244de89cf0dd20cb456d4c6d91ae1d243844c6b9ab60b6c63e4bb78dd20cb4b164b798d721c22572c0592cd5266630d86350cea19e44cc446d868211b2570c39b264911b649c80bd08d92b6e0f78ae490c31ec4b07446d96f21a4c236851506560cec56d886115c214c465186790cca2e266288cbf198231c46624ae1862e2e2465186790dd22b825c4cbbd17862edc0f786e915c92b866648cbf15c23302572c7af091e5572430c6790a2a0cac3328ae50a6231b4a4f82d72e0e2182572c1ed05ae1454195831715ca31ac1b98b8898d758b4b7886e918d52e2628a832b0f261e2c9ba876f0d7215943868901119e4e7462d4ae597322b943748c6b2cea31ba572d7052c592b6e63a8adb16312b863d784812c192b6e1b986790a2a0cac5ef8531062e1ec45c48b3503d2240456f8ae515c22b6c455948097bf0c5c5ef96f1164931d634985150656319c2988b190cf20caca4f8c74990b2c6c5908b1d29022c5263ac3170f622cd448088ab18d22e240f48adf15ca2b84a408ada98d32cac1c18ad898cf19e418b8c67167e2cbc5a08b4915ba1204b4a4c678f261e2c5ef93750ede1ae42b2870d1202233c9ce8b2497bf2f7c595967515b121860f687b105ae5cc4b1688610dd223f46378c672cb631a252eca5d05ae274a638c0c72d6d31b6a288c6d05ae344c6a084851a7531b6a288c6d190e3224b5b8c9297131ec4b989545166929264e182d714912de61a08b5596aa2d6672e82e305b631425aac78b0d222c365818b1905b22c9a236c939017a11b2234c46916192c4e58982d917112c2e0fd92928d0f568c22385cc88d32e1c34384692a5a3212234c78b0f32148463881fb2c3211a49494b07970e1e2c3cc8687160e14840fd929308d25154585446d88da1e2c0fd85c9088e4a4a583cb3f160e2d62585cb791615207e5aa881e98e331d416d82d71a9511b6236834118c92d5663882e316a931d663a82e319212de65a282d916f131966328c971932326c69b82d71905326e64c852719160b5c6a14c998a52149464c82d71a65326629285291901325e64b8b570a4e2db264bc5290a4a2d4a632cc65191e31de63b8d3b05ae321a647cc9905ae355263bc523191e0b5c6a34c6596b62e0c2918b70961b2e1c5868c6518e214a46424c719aa60b5c64b4c6585c60b6c63b852918e12c365868b810a522d62586cb0d0a522cfc583c2d9160d2e1e5c38c651ab20b5c64d4c65a4964d6a5c3d487170d2da6a80807696ab0b6c63b4b358e1e02bc3738b3488db0d042364a5189022da2236c2470482092c195861b014624e413c879908da18d434986750cf202d405d8a51280e04944d6833b28aa101493a8021003e4e2408884c10d524ce445495bf2e0207948878d1f055a2d541b9831718ca3324b1686e91a2e2ce2632c48f1a71294649c861b049611b431a86930cf202ec200927514a12f8e7e48b4897bf2c945cdc2d718b52946b8d913d163511b6123832b0c36028c49c87990d0e570cb8b863b0bce02d405d846d24da5a9c98c850f08d20ffc23781c7005e112c26180ff0aca5c0415683732e2911b619d824b048e1a1cb8b97190c3618ec2f395c304820cac05187930f1611b43b587690b0e0dcc2b2971488db0cac49c8bdf08da11a4237844b221e15948f48a511a3a332cb8f962d03d22e6a528c48d0922207eb7e8b4888db0cac2368d1d19965c7cb16881f03e25704528446d8656487423f846d06e62f8c40fc32b2c365bf2236c0bb016a49ac195846d00da00bcb0881e5103e0b8c16d8c651991207e8d99721167e207c6644bdf97be492c9ad8b4c903f1ebc23f844708d2557440f8d1c961b2c3416c8b48a90f492c5a653198f32501c30d879f0f3a1a1c31d85e724da5a9c28783ff08e6521a90ed1e90d1e))) (q (ReplayFast.packedGroup 6 0x1a4463e878b0d222c64b1781fb0cf21e2c3d880c708fe4a4c28a8b34818f58bc33c8665163a2c545818b211636031cb5142f996aa24e4234878b0d2213cc1da82f9116a25645cd878b06761e64a0a811b0cf2298c98d8c750cee1a444e087af263619d4b898799024619e4b4587930cca355c662935b0b16147c373841905f631ccb9649c18cf20b5c63f86790cca1ebc62a8c59018a147c37392d918a5256645a8799076a298c5aa867902360ceca0a82f9263631d449c846909e619d4b8982ed02461e2c348879f0f261e743328959191e359c5b394510b164b9c35593750ed20dcc2b289c11a4e31dc2b281ef0b5e231c42792f10b0e35424e0c1ef05ae1edc6498b6107d2321a45acb250f161a441da811b05f20c5c5aa86790f32298c19d9415263631d433289c085f30ed419d8799282a13cc5aa846912721e4c1ca82f91912212636d93748b175a2c2f1821d14060aba1dac78b0d220ed42c58b9a8cef07cc1cf8b048b1724e4234968b16aa19dc1da83170c6a21243d781ef0b3219e43c586910cca1e646ab8cb1194633046288b9d27120ec43748489023a330c29285b5118e221c46b88b50e660f9c2c58cc6909318d43c5869119220b5c0f786792d16355c62a93890912212408e8c570a4a3974a178b9906e62922582d05705610ed659283170cee13cc5aa8b410f161a445978b3b160a18d41da4b41862e1e2c3488c7d09e62d5449c8c9f16b1292664b82b08cef1e2c348867717360c5c33b893908d213cc1ca878b0f261dbc2b28b5519122f7c9ba86792d161a443d78a49221e231c44386790cca1e646ab8cc118a22e749c48489116a1aa4b774a49872a292415946778f161a4433b8b49062e1e2c3488c7d127213cc2348b55072a322489e8b588cef0c5c3d7878b0d2231f42798b5512721e4c1ca93750d7211a46448bdf0cf25a2c58e8b15160624bc37493890d5234e46a98f4e89e724e4234878b0d221e642798b411bba19dc11e8a6298e705bc2b146778f161a4433b8b9b127211a43c5869109e62d046ee867716aa0c5c52487af0b3219e43c586910cca333c63988c7221e15cc6614a49992229225a0c67716aa1e2c348846912721e645a0833b282a048c6ab87f785f25a2c3fb4b418cee1e2c3488b9b062e19dc2798b550cf21e2c348846912722d049928d31264a19e43c58691273a07bc3d78ca319821ba4062921d174615dc66186c125614e76992878b0d22333a992c2d7192231840f78c4d2c52315a90ec7930cca1e640f98393269605941b6856525d25bbc5b04b41862e19dc5aa878b0d222d045cec6790cca2e225a0c677062e24e4234968b16aa1e2c3488c9105ae19e46ab8c591092147c9c48b9d0726322233bc7991682298c49c84690f161a442798677047a377615982af074a325e0f9905698eb1e64b7f85128cef2d5433b8675127211a4b45879916820cec531941505f231d41ac916298eb322449785fa96832d043c5869116312d065a08b2498cf091c1594b59992e319a5a0c3170f161a4463e81f116562c54b148b1e93832c8428f8b588fef31d490e938889e72d5433c86770cea24e4234968b0f161a4408e811b09e61fdc18b86351aae27042fd4a49848e29224e0c665173616643d781ef1092333c6398cc1198a231c244851f0b69212616b8c5918aa313424488488fef13cc08d811d0f161a443328c7d062e2cac58c8b1706f22c945958b1916422c5c2cc87af2d8913ce08d8ddd023a07640e481d116aa19e449c84692d161e2c34887930cca1fdc5ef83931682270410d82a306e2584c2fb924b083213cc9928c91199e1e949adcb9b1982331428f888aa64b199449c878b0d222d5433c84691682046c6ee87f7138229261248693171513ce6478d6709e5270608d811d2d160abc126826100fe49ac4ac8c9d149227025a0c9390f2611a45ef839306e6046c08e8b550cf21e2c348866518fa31945a04bdf8566086c99247f7848e2f7a279cc8f0fee13cc5b3945128c64f327a7cf4f062d4c9608d811703a25a2c158836d04c20c0c2fb926a9e9f2c9458c8b2110922c525efc12f02660cac08e8b550cf21e2c348846912721994159837307261a4c6328f4f16832f7c5a05319ae2e0142925c1d103b20284935521d843a0aba82bc79f0f3a192c13b9735012e078a5aac78b0d222d527efcfdf01b2415a63ac2f92d160d64501821b056531ae63a82e318d5458e11e82aea27b1e4c3c583950ed651bc3559738a21f07bc2d885b30a5235027e4c6c10a4a15cca294d318912123c6984d399a722c7272ec2d72e06586a6abc9bb05ae277a6a0c4891a61322610e82b297174cfc80e80d91f292d9e5b38c8905ae3502279c4f31715354e33287990a1e144c28a83e70e16587c45a4d4b890a361a69cc4811635347e98d8ed49a3b01641154c7f891e122463f4c9f873e1e4c3c5947098f731ec9f54b89997e2e242908cc4993331646298521193127364a88a5505ae273264ec953139e0b5c52b4b9b9736332264dc7b11aad323e6478b82991714c40a64c8585b6322a5b7d51916de351263acc6b05ae32725b7c2d719192c265a18b6f05b22c22639cca32d0632c25cec2d7173259d46304b4f83e216d2589cb13169d2976b37802e92b329744ac47f7978a0b5c5ce44f3993e0b5c6ae44698f161a4423440e58fee) (q (ReplayFast.packedGroup 6 0x209ab6ec59f0b3659f6321841e9e7301d43f488949e63038c24b4f25915e14aa77dc0870841396e775967d1cb6167ca618e17081a104401a8efb1e62181c30f92750026012402784071c7639e427d80db1e4a5b74b6284db1e7210f479e8f09053e5632b6ec60724ea013c73c80491c76227c40d82191e795a0e2cf85992d055b3e0be857cad8b166c2ce80eb09715b0e21096af90d222e2b51c0f5005d5a0e34780df09350fde02b83f6acfb539c77556718d460bca90ec593243959be3df83caacd7190c2125285809e4a12b32c2490c1250cc123814eacb714cc03c56578f6616ca419c2031065307e0f88c1eac9f0eec37a87a0ac8707ec2e3462d8c6618b42fd524da49a08dab1ec6fb0a21519e1b09466ac6350ec180562f99be586466954d18c0653429ffc15927fe4faab14ca092c3227aab0fc241253558663608316ac271ac435687a0ac231bdc3d086b10a25583e9a8861f2cb201ac94d42e7ac9e0b9a932c7a50e624fac9328756ac1b1a9c35287a0ac13079c1c280a7030d57ee30686dcabdf1f0497055e986da04043a2873f0991570637886ef0bf5568e19f92a2ab2b076423d558daa6e4a9c9a055838dea57da03dc7b300f555763dc876880f707bc24985b480f31bcc288400180f6000403c554b80924ec25b7c5eb0bc618ea584cb6f1611525631387a0a823573c31d423fa81e08fa9f0c7cb29294c9699c81ae847f08fc7b68b0ca4b317a42f0863a847f07dc2c7953d264a4f84086810f2822552c9f0823f025a14c40fb858f2a7a504410593250b425204a3594b90b23341c16686852e1d08fe0fb858f2a7a504410593e1021e043411f93251eda1684ad185c90b221e2caa5955d02a24964a4081510232082c5a093cf2c855576166812b2b8608bca35554b841652049d0553d8f8614d42e45411a64a5044157820728223db410e95c30c7608f42f5929ca8d7043c08683bd274254f2a08d4110a6a51aaaa2c609286554f60f1816319e551ae9f0810f021a3db449c94bb0596570c9d05411a7c2043c08693250b1e07dc2e4878b290252eca0853e1a7c207dc2c79325035e08fc99c94bd029214d4a35893903a60b1c11c82aea8d74f8434281f70b1e4c940d7816302ce08fc99c94bd0a6a06d47b696712e2e51aaa96c49d28e94f860fb858f264a06bc11f81d3059a52f41208148847f0ef40fb85a1047e04a49f081630192078a9f0c1f70b1e08fc09e85c90f16043c086932529021706a5d802f2742017c166423fa64a163c0fb81af03a6059c0b1823f27c2172424e85350b8254b4165825f086a5442a96d5bf2a23530c22845c182c605940e9951112720b2a11fd32503ee163c0d781d302c6059c0b294bd0f160b3416585c1047e05322e0c78b0a621704a888d0704be11ec21a844eaa3308241675511a69209d42f083e508a15406a8095071636120c58e55078922122c6685501acae336aa5cc07d2d5d51ae12f946aa90f343459582e3199d484625483e9242152061ef83db08a151e608d8148a8df00f4ac18216a8c707b4b1654518c0a18eca23c5eb29b950be1ef83db08954e7612686210c754dd62f5863aa6b7187c31d53259eda02f4a078c78a62b146455252e7a5ce57bc66552e785be57ea5a5d2e71696305a973d2e716962bda973c2e3169630b2971c5eb2cb14b661718d32a58b19a4b5452b9880e0194413526997ee552c605521d873e1dc28b1c39b274d44f605e81b4a24718cc31692fea21f18bc31a92fea0af07ec29a90118f864a4a639c0d9052231cc039500f99e2330c1718b1e8faf1f5c1084ff781d603a48bc4ff38c36548a698c3dd1a6113ce279972e9ab71ecc3d48d5a978315d42b38bc09e9f00d4a9e4e5d80724ae26eec56725891896325862499371ebc64d4da38dee368a6bcc6ff2cc9048609094b89ad31d04a3c4d57872e51ba6a9c6010d8914f62cd853c9a5f03ac3fe4b619a5e2d846c285171af134c631185fa92b3321c4ac4b619a5e14945b04d2f9ada35c428f8d689a4f349c14f828d2189349e80882871ff1327e5578abd09522a8a643cc8705420a2c14e8ff2990f321c7fb8287201d321e14f8c8699330184add4c9789ba40c2649c5490d6d237e44888df0cbd20ce323883311dd323e5e783771a51189631295e899130a6c80a4c87851a0a848614c7f811a541a63bd11720ce13748914c758416081c1564c73a5c6084262cd19309ba462a62acf5d1f7a13747da4bdf91d62eee34d86cc973b43e482f84dd22012e26290852715292d9e0f5967c96c3146c6bb4b598a6e2d5608e8512968b0b049344b41a4d6054259dd1fb240613548fa4a5d841a297259ac6b516892cbeb1e829320920a44b1e4b05a4c25812524c1eb2e75280e0f48bb693835b0c0a44959a056453c14290ee916b03e4265485b82b615acaca47f78c0605f498a43198dd20c6233bc42908ed162e142951089e713cc1bc8383177513ce697837717c111a612d839505590ed6397815b0ae215121b2c85b10a90d6e07a86b685f74f3498f93ea85f332fc16b8c52818f11a449c879905f207ec17d80c714c6046c82b916285f70be40fd8b550cf211a449c879f0f3a1e64063833b0236505409187f70052034c0f1836506b60ac2063cb5505f258bc33c878b0d22199418b80c71712199416b8c98818f0c5c17c8b550f16) (ReplayFast.packedGroup 6 0x42cd847f03964044949888f8f8e1ef46bf888f092236c46ea86c11bad22562cf859b1b3e362a447cb6b16fa1b045bf40438b720184000859f0b3616742cc847f1b8236746be8b7507fe0ff42828d750396077c065847101a22dec64a84911b9e010c447844d008a00fc454488f8b32166c55b859d1b820f842cb802f098a03d42fd8daf111e241c44a844d0b2a02f41698c40808749d42cd85990b3a37040268043115135d62cf859b0b32367423f8b77104e16746e08b7507fa35f455b83e10b720184000842b0bf654146ba86391ba135d62cd85991b5e165c36085271ba637ac3dd961296ef166c2cc8d7d0b3e367433c8d7496eb16642cd859f1b3a16746e083e10b7211fc5ba847b0f3251525bac5990b362adc2cf8d9d0b3a37042dc806108fe0764b1e85110f321bdc23a8acb885617ea2dcc59b0b322dd42dc8cfc93e711d423b879903b2144a2dcd70116ea16e4030859d0b3227cc6ec83e11bb62ddc6e68acb2d5d2ddeb8085b908fe2ddc2c393b696ef16e4b808b7513e637646ed86790b3a166427d8b771aed376e2ce859908fe209c23a81d309f632ec6e64dd993e65c045ba85b900c2166423f8dd922d20f746ed88272df6074c56587390ac5376eb8085b916ea27cc23f94190b32376c2c38d869bb716e423f970116ea27cca0c85991bb612442c38b849bb716e4b80867916ea27cc23f94190b32161c6ed4dd988fe50642ce85990b0e37324f9cb750b3a166467b85b92e0e11fc0308b752e0216648b483dd1bb227ccb7d4dd9800256a43608b750b3237642998d849bb32dd4ad4970100021b046ec84912e19376633c85990a663762b86c5990a662e0ab83c47f00c216e45ba97010b320f84b8184fb098211d433c95ad2e0b29bc4a8849115895c0e2ce859919ed372623a867916ef2ddc2488dc8a76f11d423b8793276d50662ad855d0f265062476c17111d95c065ba85990b3e338ab7fc5870ab55bf62cd85991b5d56a65ba859b0b3236bc5ba859f0b32363423f80610b722dd4ad485992dfa11d41ee8a9b2df55bf633c8b750b3235b46da849116d95abe26095acab532dd42ce85991b554b46ad58d9a96eb5abc298800116ea160c2cd859d1b8a16346d486c11b8d2dd62988b750b7211fcad485310002167c2ce8d890b3e16746cc86c125a2366a6cfc59f0b36367ab7dc475104e13ec1fe81d329a2158a8b4d16908e95bde5b584911b61534639e87410bf5370e33c88268b73167c2ce94d11b8610a42dc96f71b3216646cb800125a2366c3608d88adef16742cc859f1b2e5abe23f9056a9a3370c2cc859f085214c467152d18f7a4b426e1c5b916ea14c46c0c5990b3633f26bacd811b9d2dd62cd859d0b3211fc6e08b751b861f1c9f24b758b3616745ba8d748b73166c2ce859908fe5344b578dc10b7235d4b7b8dc316eb12445ba56f78b3616742cf929f1b295abe2cf859d0b32160c2148d96a9a310f422094d10a62166c2cc8e2301be2deab41d6bb0c76187c23d55058b361664a8256238f3211bc28955059b9e35f46c0c49116f535fe6b58d810d8235faa68c59f0b32160c2148ce29e4f187437b85fa9b431eec34b4d9f9b3e1b046d04e5b809249d2727c7c30b89225672984e31e4d223e26f84e51c9d191e2cf859b011a191c21340618c0e018232cc6432dba49f432c4497adba5abc75344958b3616642c4858f1af9018624a800100c2167c2cc8ee5092e22544478e5aa7a70a74943489590d25b742208ec2892f3b940008e230c12398c03080df0b3e166424b889511bf206c10c44958002018477286091cc63b7c3a6859f0b321a3c14988df09293bee2cf859b1df53b760d393e89d4f166c2cc8f30917b166c2ce869b096d018677286091cc6018475e840b081a3b5c6fe88bd1022206440a886911262384b6e8ec32d06388c1498ea70922197c3a68edc9d4f167c2cc868f093522f677286091cc60a4c178857b827a39120a0c59b0b3a1a6c26c8141117a12da0a0c59b0b321d3426c857a80c33b943048e6302823b4434d80611c8a1374b62889f1136225c40d887f11e20f8cb6e89171c463b74761406182823b4477286091cc617f40308dfd006e3a9c71195050d36166c2ce8869112e5b7425b8ec309b23b762208ede9d4f00dc34d859b0b3a036c14f82191022206444b87f3097e003c05440618d363b943048e631bce179c2f2859b0b2e1674af9806100823b747118ea7005e039c07884bf113621fcb6e8ec308e24ad2753d5f31bce165c0658ea69dbb1a6c2cd859d0432204444b84b709aa04f476b41419dca18247318de70bce17942fe85972dee3b5c2088dfd2be601840a08e45008203d4017808101963a9c711829f007608642ee8819102a3b0c3f988e1013e02a474984912a853a9e04892b4828318247318ee502820a4c17841419dca5bdc76b84e30b36166440c814111823cc476f41418c12398c01e8ee52dee3b5c27185df082237f4a7995f31bce178c2fe8811102e205443488eb11c25b7476184710882388c14f93d30e9e3ac4b7d94d10e0e3b7475380e91d3a588c0a08546adf718247318ee5053e17f42ed868f0cb94f4e36685db27a55bde2f185df09f6101cb78c01f26a93cc63a6857a80033bac00094c31c2d396e34784948003396c2cf85991e62396c44a87e901c60002b77c08f012a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc38e87bb0db1077e00086a900861e2c3c3847f0852013e23a85bf104d010e000847f0086013c5ba81df0bc61a9c35486a5086627ccb7e8d9f0b7e143c41386791fe510ce02780430b3616642148dae83bf2dd402780430b3211fc65d843303be2a6c03095ad08525bea0efc06108fe2dd465d8433009e010c2cb85991536077a219c3e107be0f748b441dfab5a17146a994d10bf610cc41381df0cee1e8265dc04f00865bf264ad4d10bf610cc2b04c83a96e00f4074932c96eb013c2ce8599008636aa027c04f0086166c2ce95ab1b51013e298804e88e756ac6b5404fab5611cc02180010b36165c5ba86790b1a013c30286390da911ce23f93e4808711fc02193e508e616340214b77865a5b32239c00108e61c0c36c4b5f8d4e1aa4ae4404388e61c0c00086d90b3616642ce80431b82000423f85870b3616642ce8dc10e7210a49e286a9283111ce021859d0b3211cc67b4acb868a0f2a55bc6050db911cead58472912b187ca7944738086166c2ce847f1ae9010e239859b0b32010c6be84730086166c2cc8b7b09224a846e740438086072c23f8531252519de3c885050b7d11ce02181df0b2e0004239960d03b2074c23f8429197611d41ee83fd0b7214cc37987a10a1e1d042a58ab7089516e636c80008b0b4bec1d24473808607643cc84730a2214cc3cc804303b211cc28980010d52074c65d93ae8087161423f8b77008616142dc84fb000211fc33b846f2832161c36c46778a66010a2dcc47f0ced161623f80430b0a16e441384770a62225255bc60b24ea00642fd48958cfa00042cd8599156e181469845b987be161423f8043000216e426784fb0056225423d45b9808614c42cd85990b720ef41a6950f1bc20adc64a45b9800216142cc859b156e11fc08e962308f60ff4021850107be165c3d0864d0c0a17ea2c2c0430b0a00042dc86a90d56166c2cb85990a620474b11960d07760d346f18ddf1a420c2c09f8de48b7300043548597023a588cb068de909b6379c21e8dec8b0b010c23f88270cf200042f18ff28087000402185b90f321614354933a8b0b1e64a0380010b0a225630295ac8b73010c000859708fe209c23d804f07fa161430283df159516162cd859908fe2c2c55b404388fe010c5bb404fac1a1aa435281db0a1d010e030800108fe013c3548799280e19f434080430bf501863028000809f1e6444a850f08de367a021c6790b3256acb82400188fe16e4021804f2cee010c027858300c211fc2dc8043009e37143e387870002167c2e381c70ac2320c6af8d8f09222d7a030c47f0b72010c02785850f12371403092750b06004c2e381c926a214422e2c5eb0bde0ff46a94585809e010c2cf859d0b0a17143e195ab1b31171623f85b9009e59dc0214585809e010c2dc80010b3e167423f8d871b121b046e485c5252616140e58b771b3537260008d890d82013c021859f0b3a1ef49684d898b3e16746c48dc5809e56ac0214d87809e010c2dc847f0f1659da6c2c16b005d320e76b84df09aa3b7c2a48ed0809f16e4030859f0b32013c6b18c831b0727341f28d83081610447004d839dea10347054d7f898235fa641c61f190535fe37b8124990716642cf804f1ac6101400995e70b72018493a8dc6809f010c2dc80610002165c2cc847f1afe0f846e484c1009e29bc6b695ad1aa614141fe94d10bf610cc23c88271906077c3d08b571b0a0b6c6c14d858b2e166448387c11b0e1b046c24d53ab5a11d423d843303b258f42fd404f9afe010c6e484c107c216e4030847f009e273493a8429003256b423a49cd9dae102c75e404f808610a46e483fd1afe010c26083e10b7201842cf859b139a0f9493a80190062012402785fb0c7a37142088f011c5a39bc6a98f2a9b8b167c2cd8e051bde37d47098d53883e0a7c6a949cd88fe11e46e483ff07fa35fc282804309860f842dc80610b3237646e28dd5104e072c0658dd70b3232b403f89cd005d37662dc8ed69baf18eca44881e9bab1e2c33c96bb04961caa6e4c0430b7216742cc8d77085237246ea861f29e6371a6eac59d0b3235dc02184291baa37262ce859908fe37226eac0610c3e56142034dc79dae37162088dfc9aff16742cc8d7f19ed367e0e881d92b4e158a6bfc0430b7211fc44a8d7f0f321e4c23794ab0a1d35fe23f80431afe07645bb4d7f88fe16e444a80430a1e1e442df8b778852209a2dfc1d308e2158a021c5b90b3616742cc847f008616fc6e08d7d16ee35fc287878916f6124434b8dce96ef16fc5bb4d7f8b3616642ce811d1b812256286850b03b21e6423d45bf8b36167423f85bf112a35d682b8dc4912b16742cd8d7f0b7e371c00086c11b5116fe6bf80430b720184000847f112a16fc6ba8d9f07fa18ec0fd94ac9aeb404437996c8912b37542dc847f0086143c0e492930f8e40442858d7f00c200046ba88949bab11fc2dc859f0b361e243cc9293039637544138d8a9bab16e4021847f0f124a4c0e4850d07ba1bec37986f71afe0184000859b112a2a5c5654d7f88fe16e4447c7bd0b1a17122dfc1fb20224a4c3c4878b0f7a1444aca88948087010c2dc80010b3611fc2df85c50f86223a2dfc0430b7211fc2df8b0a96eb5bdc6b545bf808616345ba80610002165c23f878b0f1e1f0c2df87c7112a03e423d84cb1aeb0ff431d4b758b72) (ReplayFast.packedGroup 6 0x1d62740c57703d64dea73dc09d086939d6327836104ed398633c8c989cbb5ba4b4e4e558d521b72721c78925f538ce3c386b68a9315242ca4c7b8f5215dc63d4e218ad64be2230d6df08c1384607f92ae9c171b4436985fa9c030e649a34dfbab9651a26fac1f328d605326f6c7bf1e8d37ae8c480df203537a68c584d52325379e3b395fa9bcb59a48aa4de38352114a6f0c297258137262f88dc885eb1a7417a4ddf8cf6031a6edc2b301260ab2697c4d71a5d09661a5955104b1376698d92b69baf047437985330a1d3756062851d277e518403d4dd183de5a026e7c2630e860dc26e4c25f2539371e02a8076905720ac41a82e89b8b118cb0b4da99e4a21ba6d2c4630809367e11682cc9b371bd4ad14d998dce14843874d89868252a26c3c15906fa061a6c2c67907fe11ea565c7c51595347e68f92b69b0717842f886dc9aeb092c8cd4d6b850e180415b868f2ca1354e6fc80888fd71fac94482b72bad34fe2f884ce9a6351244254d278b4a5102690c447056534661cd94369a271f1c251869686a305641a843cf87520f3a3aac0412d451afe35f86550ea9323e3a288ed02e25022631c7c90795313624493cc97e30e6cb374b478bbe17ac36e469f84de025c5a342558c020952315cc5920e9185e59a8ed48c2703b4b3843ad890619a4a0b434f8c6218dc2fd4307a00a0a0c80a425580760a7c315422984165462112c58f2b8d0816a0e81ac8117349c8ae90ff050a40da044c34d07720eec1de8205060e3a44a8a869f1c423a3474d808905523abc1a58c630616091c7524089869a2fc46fd80550d3e3a3474d8e211dc60c1c74886452a2a081413c8de707720eb41de83b71cc205dc1568601000e00dc0d28229042a1a0c1d2808b0112204430b86130e8e4a2440e865b04aa0894346834f06261e145cc8c5103d220225f8c24b060e1a7c7468e9b2a2a0d341dd83bd1d4a0c2c626469f860e081405182af04921a7a418c4632be51a7e1838e911dc65454aeb88310fe65484051820504f237eca9794ee860f0c1c710869f01b237ec5f883071c421a7c06c8dfb191e0ef41dc950d1d823b8c1a682191022207443483f526823aec22a95f2991f0c1c710869f05b603646478dfa997700e40bd80ac991f3b8c1838e21040a09e41de83b92a1a3b043218be917e309247304be98c0254c410c469f860e38841de83b92a1a3b0410282791dc61a7c730821900762f96afa88188d3f0ef41dc950d1d823b8c1838e210c86081413c82a31d5e2f9474d82492a5e1a7ca9b8ee90fea239c9434be587720eec7448e7b2a763b3c7748e5d1c851a7e1de83b92a1a3b0477183071c4254841eb820504f20d341008dfb2a5e0154a9b87eb10d21f34b3580ed01d214e476794c11c850c1e10282a51cc21a7c75782791dc61804109881511c20ef41dc950d1d82190c76442059dc60c1c14c8281040a3882183cbe51d4a0c1c1de83b72bfa2fc431c95ea860f0d341dc83bb077a0edc5f48c0d2a2a0c2c138826f1d3617c41834bf187760ef45f8832d2da52f967718be51cfe388414c83bd076e57f47718be51cfe388414c83b9077a09c431e9533048e39825f2cee31d22545414083bd17c908a6748834d2a2a08a25ddc0412ba2064495a4b75a3f6425c26b91f4953719c4b4748fb8e3e14da042cee1010a37e473a408591f6021477085a10b4e11146b28f16939b16942d3816e91f73b8404284450f3a1e3434b48a58c861dde32e83898712239a042c0851c22530c77047758e3e2d62042ce33010a3cec30187751e0a3b84a7b8e95086e162c06d8f168eeb021479d86031c66021c01d87771d010216719803b0eee07fc06c80851df20f5430288fb1e0a021c77080a9114a1fac3e68775299a395247dd4f71d2a162c3008f34810b229401d87770b4a169c9d18e8b11f63c14a7b8e95056e021247dc08701b200ec3bb80a90fe6206410c8f34914b16942d3805500ae559a3c1c603299e2eea3bbc2931e691dd607580e91d463e3479145d181d6137434d84bc810b0214114c7750ba2173c11482568eeb085434188110bae4a2412b4683aa8e085233bc341257d16fe2bb81eb28a516e62b6890a88671ddc3ba84a909ee151418dc8b31149070e1de86830f41010e0f59020800311fc021800120ae344a0b7c61f080101860b78d84808716fc2ce85990b3e010c6cb8d630cee16e428085152c2e10cc5e780610b36367400086b90f0606f40e1877b1b1a1c7c30f8da50c761c245318cad11f6346469f8845065a2edc18d8b7706e6323c1768da702e24d5a33bc0430b7e01842e2d27500264d422dfc0610b3e16640218d631b061664021859f00c216746cb80010b7e14cc36d45bf8b32167c2ce8d970d521a945aa45b98086371caf989cc8867010c2cf859b0b3236742c484328b2f04740f9814a8867010c2cf859b0b32367403084331cb6059c93a804d0b2d10ce219847f08a5165e0f981ae88670004021859f0b3202f46198ee5052602f49d28e6283bf50143ab40438002181423f80430866077c000941f0ec21b72219cd8100861ef4219870303be165c00044338086077c000847f0866415c3de859780c21b52219c0430f1e1e2c3c380010b36165c2cc92a51ba1077e02181df0f7a1f0c2dc41df83be000435480430f12166c2ce85991b824cec02180010e3a)) (q (ReplayFast.packedGroup 6 0x44d614987778c021dda3f5c3db0fd643ec31c9135231a0d0c39089df23fa279430189fd05be0b64919513587b61fac87d802d00360cac89a91b3258240cc96e832b029d4b4630091faa5830f6c7db803707ba474c02b83df23be0a4406c808701524afe3f687e100e51fae1ed8fb707be477c2f2801b048e08f48c69137226a46cc939933504f20a8c81991fb22b200cc06c87eb2a6d48ce1ee83db1f6e474c02b82470482587489b921f806e1864341513586e60f044ef87c5079540163e193f69d031d9c36e4e438f221e1c3954d1d8c323472626c3db07c244d48fe4a2d8f221daa513c32d062d26d60f787b7136a16d446588fd145a18e49b18ad72886289c19d936d25c128b616b89d50f7628b2063c0c70d2d2b463dd9363145b1a5c31c80c6936b11fc2478489130a29824d2ccad13bd267628a891c9323127c4c244ed89da15124c2c3dd07be3fca489c11d13690bbe19b866d06b20f220c3c9df15a2061c1778cad12c624bc4fe81f50aca4c84a448a09062e1ba448982e11319244e3d3854113ce19a42cf8c5f27c2276c4fa94bf118e4c72177c18713be2b4449782ef068238042f2801b24e617dc01680290be64d1c0d5838f04ea0c14930866d13210bbe2fb802d12ce07e419b95b505de317c182866c85df2614170895e830f277c5689005125e15040c380c513cd061e0c38c5f125e159417785f7005a0c144ec866d83f20cdc08d8e4306490bbe2a0866d18be0bbc0ac89da8cdb0f741f085990b3a167c5448a810a623b6a177cc5f03ce15044ce88d31ec20bbc0898115134a28b44f38c4d13e90bbe1d987db038a1ffc42a89db1412244c1d98541056a0f4c398837d1b0e4faca4e82ef13ce0c5c3d286e90eb24bb43c2866d259d26761d981e71012044c08a899c945b045408989ef136b0f741f085310a1926961ee83e1156a3a04348499d87ba0f8434887890a2627ba0c3c92f03ce15042fb85e50be617b41ee83e1030e26744da859f018a0cd44c883b3281e26ac24493cd118e28b43ed8113022a1a444d28e818f12144a516c3df07c2056c0ac89a911da264a0c3ccad030d07f61ef83e1145a23b45364187925e05d4014801b017e15942a082e1014e05d41ef83e1151a2b5490f8385030e2af447681fd14862b1c3988e8105020bea0c3c1e702b6061c40088c92932503c563521f87b60f7c23f844ca00b40144ef47cb8f7e4d4a1e7ca1f1daa2aaa0fec7cb03fa0f3a8b5c9331daa252a810c7af0b5a14a449f4f3583ea5222568c92f13be3cd48104ac9a2d62b243d98ad0a2d71eb43d78ac69e6b45a40fa9321291258a42fb85e5264207d4a4486d51e8e0d04ada83db1e6a48048b589b50ada26a28b5c2e113f945a61cc8d88a043277ca408029003602fc4b1940f18be028c79289f522d240848b18a46a0434f344648801243e5234acb9020a2d33c948b4916b0ad6282489c89f0a2d745ac90fc3731b1145ae0ac81e72b26200446485b30f461a428b4c15904f20f4c794837d279a0bec9e4820306653c961ed83df1e4945764b38ed512f931ee1be8c7aa2730f7c1f09554a04328f40aa944ca02b0ccc9e650058f7e1a42794cf290af215dc54e4f2992f215cc4c14edb823a143252bc6f3280d200e3e388029067128ca17465586fa056439883b10f4e19a424580c50b3e15e46c393f903be1ffc32a884f110e235c35e93eb27ba569430a883294a707eca9e475986fa1d62526c3df07c21ce4b7f45418d0a15023bcc3e9109614743bc454187ba0f7c068847c85073ca4526854128721dd452982830c7214dc808428385060f846eb8a530bee179436a83db2c5248023bac3e10a46149c28c8ac91bae2aaa141c3db07be112c23f87bb0ede1cec01485f314a6495452b85231e2609d43b88f47200a1dd48e5940722360a0c76d477587ba0f843ba501187b647e2802c249286a091c9b4428385060a748b54edb935224a44c989a503de243252bca571db63c4e05e94809db728fc2fb85e50be60f6c2f689ab06ea46d2529cf470bee17942f983db0bda0f7c5298ab90ada2b3422880bd12a626ac99082dd14ad294e7a383db07be15cc2b38ac308a202f44a789a905ba4c8452945419e5229341ef83e1130615042b98567131655544c045419e52260c5268925091e07bc29183dd07be0f842d788c71db648cc789921f245e482c2a089751fe719e423a4edb9e52260c526892503de148c24785af118e0f6c1ee83df07c247e48f991d523c23b6c2a0849f12e915064c1859907ba0f7c1f083e908b625f476a853312ce261c5ac87af0dd21e4446b855b0a822602794c7c71e513d1e0b3944c949b29344bc4f3b87ba0f7c332866908fa29f2526d4811e7629344a380bd05ba268279dd439128e02f479acaa305c2268278bc3dd07be030c0628f169e5703443b94f2588fe112a791ca191daa2a5278bca7d0ee6271a19cc3390dea0c940e492fc9e0b1cbc9dd87a50d8222c4b5e4ef98d6213225d9c33f17650d4e463884f06a53bd60f9947c9dd30e0ca714e1f9c3e538a771c1f3287d3b8624f96169d9f0de47e44ec98d1e0bea2a9c7a10aa63a92760c25b1d770e941594eaf8a5233ba751ce611d461a5a752d613099d3a8e24f95f29d3754342284e95872644e2748d2b5035d010e2ba80429d1b14c42e64e8b83d615ac9c94e8986f2) (q (ReplayFast.packedGroup 6 0x299c397815b0a422a9482b8acb096a128c24e89df097a251c5518a7d075e07a43da84ba850b13b43f582850bee00b4aea858d097e0c0c19d83ec910722cc3f544ed8fd622cc3f5851b0a3229dc0ba828511061fac28c858d14f212d427648838bee00b41ed83e12baa379c4ce47eb8a2a0fc43f54775953a1dd4538428591060a144c384e90c72292a441c883142112d61b98383096928461428987158e147453a49e5957223b451f49d985660abc1c6827691070a1444189d9139e0b6c4a949d9850a220c0c382e312a5274e334866b151215044e74883930e147c44189a185c60b6c0c389df1ec2274a441c51d127d0a164c382850b1a0bb425fc9a10a3214842b28aa5154e163c2c1939f20ae220c25f8a19094612740ad872f076604544a38aa314fa079c3d384bb818a19a425d49a18b3a16342c7858314f2299c44184bf2776146c0ad88b714ee4e7c82b8a11093a0ecc08a893f14c2079c0628808930f12cc277c4ef15561fae54a8a690a4e2ac482b84a3155e252c3b3c2e305b61faa277ca950a4629a2142c4b3050a1d9c4be8a950b1e13ba3b3c28511661d9a4bcc51713d522ce2c7888392f214644b8482f8b1e261a25fca990a3229b2142c285097e202e28d852114cd12fe14284b3097d1fae0c389c8897f2e24534428589660a143f584bf15622a540ba84ed101612d2276c02d07b6006c27681112101202e1c1858d156912fe3f58285097e202c4ef837f07060ddc4178a351342526c553483f8a82271a417c3830a32163453c480b95960c5a25fc285097d1fae25984f10ecf27ac28b89f489e32a54277c77514d113b61ed83e109ae46c225fc3db07ba0f848d884eb235512f61ee83e109de13c48dd44bb8b36071440588db116613b225acacb13bd12ce28a83f0896319ac54644ab947223b4554441d8e5e1eac3ab42858a2a0a1420e83f113dd107628a85f7005a107418189e50a42147418b89f5067e1bd4a50441d87b60f741f0917909d645d21f8c3dd07c23b6a1f6c51507ba0f8476a811b152a05340fd8a9d0a3a299a142c3ed0bee00b42f2876724661b5c1f88303060a0d6419f83e107be23b44f883490a2a295c4f7841d09d612d41ed83dd07be40b48799151239a423401d82850212342c99b441d87c20f7c1a483090e060f6c8ee91572062462c87c8285266e20bc426833087e30f6c1f083f1083a13ac866901720e600ec7fb957f0ff2225c25d85d329a510761ed83dd22e90fc61ed83e122f10fb601683db00360f841f695d313390fb62fb85e51d010f4e0eb87a0857b276476a89ee82770af41e987eb13d604ec62642bd857a0f4e1ed918d0fd60f6c89c83db07c247c41ee91d30fd6184c41f88831a3a3d1a18ac30b0c2620fc4418d1c85e32f7c471422b82ca0da2008c011044709243f541898b3a166c25f40e58312079c072401184460f841ed91f1002212b487d81ff07be477c1e991fb0c02190c178880f2cb900461158ee907b643ec01683ed07b6279487d91fb04563ba411183d307ba474c1ef91df07c247c41f88643005a0044043831487e3190c300800f000a12c410a901110220fac434842687db00ec18ad4e5206500460ff83f107da0fa400887cd113e204418a43f183fe109c20e888511020fc440d886b062b0c5425f441d80222214213422b93ca0f6c1ee91d307be477c1f091f121f6088cb99822b18990bc61ed83dd23a61fac30c8f46845717dc2f283d307b60f8436d8a5716ea27bc1f784ab2021088e1ed90fb25a20f841ed91f1096603b435190fb03fe0f7c8ef83dd23a627941e9822b2e6608544088897044612ec1f783f1083a203a115c3db05e247f41ee91d30fd612f48c6824321f644dcb2f822a85e30f841ed91f1096643ec1ef91df07ba474c4f283d30c060bc484984bd231a084c1f083db23e21fac408883d0c2644e61858f47848644da25ec13b0fd512ce1ed83d313ca0f748e983df23be0f848f890fb22f612cc8fe82f10d36180c0ff85f7005a0c0c1828ed5069227bc1f7951d22b20f6c2fb917b005a0c141ac91b321261fac965813b25810bc634d860303fe00f417880eb1022206c44b84bb097a0fbc1f8880d083b10743e644b387b63ba47a390fb2e6627942fb802d07ba0f8418183051daa0f841ef88ed07b647c48ef83dd23a60f4c4f889ef09660fbc8fd901183fe1804321948b04293d1e2fb802d0bca006cafc86dc9dd30f6c1ef83e12022477c8f8853b1dd20f841ed91f107ba474c3f584d909b647f4849813b24ba3d1c8bd8243226e08ac18588231086184a7a3c7eb026a1794a36925b291218e4ac18a5a8457016430c822b06120c2c92d917a9dd30f7c1f08a99227251347a3855b154e071c3c385c91e51387e7748e1ea5fb3d844ef52dd9ec20e92965c7eb07b6463409d9092a5830f04a5489dea46700b400d95d28fd717941ed801b23f61fac13c829324e643ea3f5c3db07be477c3f583dd0bda47ec32185e50c761a247db83e123e2474c1e9877721f608f489b82010c3248cc8fe869b0bfe4b2a919c3db07ba3edc3f585ed23f6179431d868907be477c321877721f608f489b923323a617dc01692c10e8e197c46e881d1a3a0c24185830322f54b063f585f70bca1b5a3bbc0370eed48ce3f583db1f6e0f7c8ef85e50bda463431d82470d1243ec01b91fb0c86) (ReplayFast.packedGroup 6 0xf741ef83e111da4edc5238a310d824d3a277c4f10bee179436a831707b60f741f084ef23ee47443608457152226444ae8ad5092229e2277c47f0bee179436a802307b60f741ef83e109de4d3c27c859511da28c451f8991126e124c52144f987b617dc2f286d509de0f7c23f83dd269e008c2c1891309f212a45428991129e327c24881fc89f30f6c1ef847f07ba4d3c54089911296327c2488a6889df008c18b83df07c21b0452388ed1586165425484ee89e317dc2f286d507b60f7cb1491e4896329a425481fc895b1ebc2d643cf850a0f7c910922b0b6e489a1abc6e9065a1c2a0ddc5f7005a0c0c6ab418784e64d32061c02313b60e544c64023804608fc06140238046258a061c02312c627d40c389eb062e13c42fb85e501861b541ed86c10ae648020c3c565062e13c43d2873107620a142c48357037612b454e8a190b320f3c3ba818714fa271c33888db119e16b42408a66837715942c481bb062e13c41ee83e113ea12c43708b54896312cc0c3858909f212c44e586710cd62a144c88abc89f3166436087a50e620ec4142955e896312cc4ef81870d8215943d28731050a0f741ef83e10cca13e425889f308fa11fc0ec85ad0a26232c464878911fa23ccb5c875706560dcc1e644b1901612c44e244f982be12cc4ef81f50aca1cc44c884f906e650da27cc6c10f4a0a147e4875703de244446788790b5a4f6c22c894289671cc40f88ece879f0de419692f883770d5c2788317050a06ec2598aab079e2ae450f84ed82260c6c2dc44b386ae06ec3b389ee837713b418b84f10f4a1cc41d88285095a2a7454c8a9514321dd40af8a7d0376218c46d8671138e061c1bc854486af0c5c27887a50e620ec414283dd07c23b5427684b3095a2a7454c8a9502be1dd453e81bb10aa218c46d8671138e061c1bc886706ae0cac12791528377233c45588790b6216b49ed81bb08ae13e23bac2850a8226444e38947154601ec335935e89670f741f08ed509da0c5c27887a50e6217dc2f280c30daa0ec41ef86c109662aac1e78ab90b7212a443c92252426236c22d89d31512264456344b389e20c5c36083dd07c23b5418487a50e621d9c554815f0eea0dec7e4875703e224240c3884f283612ca3bac2850a6e00423b3c3171bba27c22a2c32d10cd008e01184f181862822277c9131569008e0ba83b1062e0f741ef83e10e621e9401185651e5215c42bc8833153212b44a38aa3289a156cad581d103a61e4453e8f171e76144c2cf88db152a22349df8a668047008c4f541099a160422011c5f70bca030c36a8731062e1e941be86c124ca1d5c48788fd050a16fc0ba834900460f6c2f683e109e246e41d283a9077e061c2a284ef07a208dcb8489ce8a8b0a14195870c89e305d43f540c3949a030a257c4a32b8512b618b83dd07c21d9a061d5c30186128c12bc3db07be163422540c3862e0a14061825715721ebc25680111352253c0f784f108fe16d446588fd095e1512278cab90e8e13c42a2c77513bd13c614289b5129d12be18b8ab90f5e0a141ee83e10a6e3b54a218a1c895b253c16e818705a6272a12bc0c313ea27ac1a485f70bca00a42f983db07ba0f7c1f0856704ae164c22880bd04ea12b45ac86db26f112b614280110446459c88d8287247d095e2b383171bba1ebc4c887330b360ec414283dd07c2095c1f8897512fa3b544b390a9030e258433888d7118e16b4240897084af159c0af8733062e0a141ed83df09e2231c464884f116220049fa8545095e12b441782b5030e0ddca1292f125f20d5c043832d23c609fc12b884105e520be18b8ddd132226ec18b87af07620a1441784bd0ce20af4b01482f850a1ebc1d886e92c0619c44f340c393fa27c406189f4822712a4b3f40c39592030c08947678dce1ba479141138e66166c1d8831707ba0f7c1f089471bba159c4a584b50dd2044c46b88c7204211fc24389f31285044e334866b1286150449540c382be1ccc2cd83b1062e0a140f7849300f6231c06186e7121a044a061c0c3062d044e46b86690cd620fc53e40c38b361d9c142807b11a6231c0f783dd07c220bc45988d70dc2144c08988090186031444148b38cd219ac441c4bd0a8212ca417c28500f6231c37488d70cd626ec1718186901719a433889d08fd700b400d81108f6b07cc0d6477583f23462343c2dd13bd19b633682d3138519b616e81868a3712042468a8c89e31ebcad744ef8bee00b4336939129510af61ee83e10dce1ba415e43cf87ba0f8437386e9079d13b62ce859b155112fe1be939a897b0f741f08a151daa2a0225ac3dd07c245aa259c3dd07c226f476a89c887e30f741f086e70dd24572142c51507e212fc28a8285096a401454e84b309dd12ee3e185c8896b12ec27744b38a3229c2142c285096a12cc52584bd1ec213b422395ef193913b625984bf92f227ba25ec4b3096a28344f784bd0a3a29d44d0893e897b12d43ba44bb897629dc28d8a668977148498a44b5897612d414244bb896627bc14280a30aca145425d882f0b061a1c2c68abf13be2b5c552815b03d24eec1c193d6897712cc40589ee896b111c82b43ed83e606b40e8814c850b0a1428a83ed09760fc425a44bb8a2e147c55244b5952a149455843ed850a16a428a8a5712f213c2142c775050a220c27687eb0aca16342c18aa71532)))) (q (q (ReplayFast.packedGroup 6 0x26dca5d82092896082c99382c70182072c3cc8329041a074c3c9837103b21e2c33285f90056008410380270032159425585150b6e4f8c2c184cf095e13bc27884b5014602fc13c82ad06e6057c5498ab3146e24844bd84f51559057e4db94bb0412082c99382c70f320ca410681d30f260dc4332815f147613b44b4415f84f2167c4db94bb0412082c99382c701821e6419486650762057c4c48ad3144a2b040f38159097a1bb408a87330d1a4d120afc3b10b3e26dca5d87990652082c10482c701821994993873109622a5c5508977142e057c3d381e7285912c64db94bb0f320ca4104820b264e12c4491897f157613d60f386548963242c258815f116e259440394b489e3256c4988935129a2514258894889df2a3c5098a7b14fe28bc2588a82896b27b425a896512d225fc4bb84b1131112d625a8a3b09db282c5198a41148a0ecc37687a711d112f650381590762079c2cf87310f4e1d644888909111a071446b84f52b4912d6103820b24c25a2c4d389b3131e267c258c6ed09d912be3cc96ca89574a4c22385f90056081c2f385f50bde082c2c192612d16133c0928997124e263c4cf899b13461464b5b445b84f6453220ecff521dd0fc6103820b12b10f8631c8dde87bf15c420e43dd8f5e02ba1edc4fb1a0d0f3e1b683690c9e55da1e6c7150e3a1e821e2ccd3091e2c7a1e1c3432e350d4e008873f0e8618b21a1c3431f5e102c7d94343881e10448e742bd89aa47ca142c4df09a647da111c56f0af215d46e941bb86fa333a0c3c1eb03d2079c5a4413b8022076406580cf02a21d540a6402d99ea0e0c5d44011830e0044171892e80370d0c5f8401180364bf41df8223005a004415e801b07c2288c4ab8dd70a6a2abc563877906a6296a016c1bb0035004615e85f7005a0c0c00d8703050a04ec008834722dd0d4e2a08a8c85bf0a9ca3342bd803618e400d939f067e0f741f08ed50bee00b41ef82bd193e23b418242bd80220f6c1f0918a85071bb40894257888e06b20fec1fb0b1a54f2008c01b25fa006c0fe863900360a1416f82790a6a00420fec2bd0a820f141e181fd00361c0c1f082231aca095c4d08a8d1bae560c14142578a8207f46b2801b050a0f844a1895312ae375cac18bef1296095c49942df86a624a416f895686a7006c38189a105ba26c215ec01b0c724942141c28514462b1c6988aae84af27fc42542238c72006a0fec01b0e0624fc4d081bb8c7229d20c3d2fd0035030e1bc835280531bd41934023871e0f3200dc257050a0f741f0801b0052004429b8ed503fa008c2c98f130376264a014c0290cda24fa014c27902ea07f401183db07be164c225802905060e5c4ed402984ae07f401485f3094a15040c384f0803700a400d80c3124a0af413c80bf03fa095c4c1802312d60af41f88971091e0c5c1428dd1119623f41ee83e1079e2d64111900087e30e4434343cf8f1207f4011896b0e760c5c12b89830f5e0fc41428b790ed50af612b828503fa008c4b5873b0bee17941ee83e10022257c5ac83950f125cda061c257050a00a400d80c30a6e00441118279017e4002061d5c3057a0f741f0811d0a261e443cc87890dc23b54274869708fe0f3c4d281fd08b61dac1b980c3062e095c14284ab2c360b7419684b489570b744a9445b8aca1ae40f483170f62095c14285f70bca17cc2f687091202233c2568a1f13560dfc5db43cf83fa17dc2f2884904f2030c0fe42bd87ba0f8408e85130f221e240fe85f70bca5ca212bc1fd095e095a0fec4f703fa2b3425781fd07c20f7c0118a4711da2b0c4f582bd156a12a425e84ef07ba12c41f49208857b07f427b8913159907f627b89eb00460f7c1f081fd0ada27940fe85651066570a0fec4f90bee179436a84ef13d60c5c360851b0b1e244c0fe872f057907f625e8023079e0fa40fe43cf87be0f8425542bd8a360a142fb85e50daa13bc4f583170d8216c41e784bd0b1e116c3d2859f0eae242415e88d68b633cbc79b85b71e35163e14283db07ba474c2a2d2190b6e483a27cc4f90a3713dc4fa44f986e613e499189de89f30e0c11f896289ef0a1418b84ef13d628242b984ad119623f4b1487af0e120af615e8316897b27ac18b84bd0d8213dc54844bd89f212f227bc54113aa26444ae82db15a913c60118a43137e0b6c49b44bd89e227ac2778023062e0a141ef83e1152228c454488ed0ae612b454288cb118e229c47e88b10a3612f437384a9037f13dc0df93848a371e9414286e90e1113c627884f99322570a278c4af13d613bc2fb85e50daa008c18b83df07c22a4451886c111da48c454284a912262a02258c9eb09de17dc2f286d500460c5c1f08a7909621b0491844ef89de11fc53384f114fa26145518491128d13c65338485128d13be2778f250b1258a42fb85e50daa0f6c1f091f709de3c941ef847f07ba4d3c27c84a90b1e13c44c88a8914c2123c4a144f189e22a2428d8a6089e311fc1ee83df07c227cc4a584f1155513e623f83dd07be0f84542858f132227cc55c894f09e3124c64f44ef89e211fc2fb85e50daa0c5c1ed83dd07be0f8427784f90a8a16c4360898b2dd615bc8f991d50952115c55a89f3152116c61ed83e1240247dc29d89810af25baa2a2c5f70bca1b54011831707b6291c51e86c10ada480227cc5f70bca1b54011831707b6) (q (ReplayFast.packedGroup 6 0x15b44b785a11a1125c64b8896f92da075c2d185730ace340c1cf8c0292db168c676896d19ea075c1cf8bfe92db16842b48cee92d71c8436c49678ae6159c62141d792ce075c4b585730ace168c681496b92ce075c4b5856919e925ae2d18cec83af259c0eb896d0b4225c42b68cee83af25ac2b281cf03ae06c47d681b31e1a1114769496b92ce16844b5897112de33ba4b8c5a10b4633f24b7c5a10b4e15b46d38d4b170925b62d085a50b4637346e984a91b7125ae2d3896b0ace15a46c9848916e525ae2d185a712d21224aba496996d615cc5bf49678aca1e543c6876e92cb1a6c34e8ed31f1a3a7a4b1c6ed2cfd186e30d860712c3561420248f1854e067c94a42598d3a17fc3a786450d9a23c4944883d04b1257e5d7857119f924b6089892d05ae0b6c4fc8cad13b925767b0831692b71ce4b1c49578de61caa4aac4a10f8e4a7a4a9d54f24fa53b24a8c3e11a25253e38e814a8a2f335466c851719a5253603495b6929701740d74949813e1944139494783e64dbc0d640cf819e00ba4a2c1ef1f91250e1969730928311e4b0b482b8522036401b8be5043109fe13f882b2bad24fe036802e86c70d8c1d2493d8c0256ca49bcc51197e33046518a9b19890c763d882d1065a1ba418e49358f1a1e2c110834d03c6493c08d871d2b9608da476d4a3088223b2499cd1f2c2e35e2498c5fb120e18ea3ebc1ff0fad24be31082090c0a1c6c952960d1257193c2fd492985464a12311c62329290c6e18d8282802300446fa49278022382a492c011289d248e0088dc88eab00443aa434f80220d3a490c0111929245600894d092270044793406180220182102c0110409170600885c092230044a0e490f8022443a46dc011224522de00895c091670044a35488d80224ea2441c011168121560088a5c909300449254841802256b241fc0112b8920ce00893ce905f0044a59480b802233ca403c01125e91fc6008934280bb004402e47eb80224e223bac01125391c9e00887268ecf004498441b7802206da399c01125fd1c8e0089282823f004408f471d802249aa38ac01124d900be008802e8bf700442fd46558caa497a385c011077a572c98394688d0f1d3432f467185820abc582466d92321d343f887f511d6239c36685db122919ae1488293206d1996961865f23ca1d348f0465585220a4c82c425184a211321e9c1d507a50f7e1c183de857b137c15e462d8f563a222fbc3bf1c3d17d61ca942685df07e417745f38f5a36622f7c5eb1afd17b606694b8800f0a1c00345e58f6e2d3a2e5c0cf1b0916e633d8d9e8b631ce4b4c458f8f924b822a0c7b71ab514f6a65872285bf024c16f451b8002392a27cc0011d9513de0008f1489eb000474344f180023a82277c0011cd513b60008e2a897b000478c44b580023bf2258c0011e1512be0008f1c89570004778445f80023c3a219c011056a044c9d040078c02001a1d6c2a72c810b463d8944284a3114c2c484348457082c10382d1022608ac25a825107590b46115845f06ea12d2115c20d041608ac9c7893505a210cc51442d1895650e416844ab85a208ac9908113056a2c32219c2d702250fc63de942885a331d416884b104fa09ec25542d184564e9c168811318ea12bc4ca42d184f2082c1038027003202fc64383f1040e082c64490ca8457082c11584b5040e0824219822b096a081c10582d1075b453486142d1856e044a115c2d1096a09e46c4820d04160e041c283ad045625b2168c4b5022636241688a5e896b31d4258c45f022612be16b89268957044c10382090416430c15b90bc88bf36244ee4433a24e42f41439130865307d49f64229823a596a0afc2c70f16072c97d4113936e044c0af8433095e1224255895482bf24b44db815f13ba58aca5d415f822626dc25882e306920efc103820b095e12ac0af8373055a08a20afc0c503de057c1038209041652ec16387990cca1e4c0e981d90652288422f832b065a093456795f32cb629cc3bc8aac88bf1edc1d78867183e586c43185650a2a223422f845d07ce10642888561155a2aec37681150a7912c64db82e3041a082410594bb264e0b1c3c996f5148112be0af820904164c9c5454113822626dc2558ac5297625443c582e30d222952255c20904164c9a219c113136e057c255843312a112ae08989b702be124c2458a868867121c4a043ad932a297c1bd8a28845326bc52c83751481057e06886850451044e11f89b72976082c10482c70396074c3c9878b289617e401580270bea044c21a85830abe17242989354822726dca5d82092896082c99382c70182072c3cc832903b2074c3c9878b0bf200ac010815f0b92158428a84cf095e044c4a08955126225241d6893c822726dca5d878b0416082416381cb02be172c010944b0f26074caf185c90a2a15840608799065208341b886650956167425881e70226284c53d8a2f15060ecc376811502b215bc39984332689044e2fc802b099e044c50d8a17141e15bc9084113ad6e1bb45358a651456044c2b7831b8636242a258c97312ca5adc4b744ab936e52ec104944b04160b1c2f3801902be1e4c0e99275004207642fc802b0ac2133c2578a9308a225ec0f389b70412082c9938aad1242083416381d329761e4c1b88a37289629fc0138019014602fc13c865515660b8c5708a4e82bf) (ReplayFast.packedGroup 6 0xc0a2acc55913cf193421a45578aae0f4a4f2c7530cbd278659884891a29277e6a08b3e93bb123c52849db922a1582178c5ff0e9a0bc434349d58c860f5c2ff869b25924b0a1a9c3b906a6108a4e9c4572b1905b60b6802e93a3108c3b483b90749273e61e8c2f1852147c61549cd82da05a401749cb806653ba284c509199927260e593e687770eec08d81e2938f07b417182d705ba34346308c0b138e377c18b8d1319be1ec46848529091e524446588fd13920f044e58d131a12337c29495f707ba32ba4e5c6e12c752726503960706560cb465795f722a61be437e825f0c6a17ea4e3c2e30c7234321b5d5d906d527161a3853503f6046ca958d9a93870ef408e81f31166151c0a4807f122126fe48996a68bdf10042f79496937b4dc422649bba8ca4f649c249b78f7a16342e4441b8af2106a4dac1fb023a322a4d9c433059d26c6033806303c526be0c681e293571bcc299872a934f425484884d92131269604d81e28b7f1cc41be85be83eb07d40b2838f035924ae1a3814e8dab0b04b8e4339876e0ce43ce871912551a9636a89a30d4a1a9c34986950845268e9ba86d4929b18041094085810a2532497c085125d188e0428622929702144a54931810a24c21e6c0850799268604296308e170214385499f810a39724cec0851d21154e042855293370214752498f810a3bd2008c0850021198e0428662930f0214a41469f810a1a7a0e1c085038526160428bba916b021445a4983810a58424b7c0852b6125960429410916702144594907810a5ba247bc0852c25201e042960c8f430214926479d810a593a3cac0852ba11e3604292b48e4f0214ae74723810a3d7a38cc08528751b2e042947c8d8f021440340f9810a03e202ec08500b918a60428d00858b021416245a7810a4aea2d2c085120d168e04286288b43021438c451d810a1c9a28bc085254913ae04292ee893302149484487810a1c8a240c085251d03be04280ee884702143d041e3810a078a20dc7a526f9077e0ac873103bd0fce206845700ae3ce424c41d7810a25342024005801e001405441cf8bae108a045c383183d021604594c30109022e3ce878d0b42169c0e78cd919a2022c76684870d2e336a045c0850492073c47b81d71d8a53dc04582af17f5075e47b8e2503ae3bb404282491cca180c0e785a719a23e1c75f85a519aa0fcc4f085a319ae26844b2841b101e204410c8ee6839f02142758ed91f0e3afc4d1806f0f1a073c2d3814709020fa428b841710ee23342f292fb1981145e04284eb1db23e1c75f814709020fa44d185a7091e2c72240c08509d63e1c75f89a30b4e16946708481010a01bc3c681cf082e21dc46685e525f63312275c1d7134e02142d285a72be63afc6698ceb0b42169c28e83e91b19078628e8dac83bb186440741d792de075c76c92ab1da6169c04295f31d7e13ac2d085a519ee33ac291851683af5324042c6cb06560214a73936a810b37fc0f087950d96077401b832b03ae02142d085a50b4614dc381936b29ce3bb43018217102e23ac4b286c70e8e16540d48eb30e9e3b9a3cac7951306532c4b78ed893071b2c195936a8f2b14540f0c7950d950776365832b03ba073c4c781e11c7e539c732497397f24be460246cb8d96267c4d248f783ae111c04246cb8d9623dc4ce8ed891ef078473881d7010a23dc40c8ed9089238bc10c8f2c91ef3c440f08e711c1a23dc3f389cd1dee015c01b81d7010a01d406d8e2f08923b6247bc985139a26744c38ef68d9726944cd88f70d9638642d085a50e422d82365c1dd039e1b2c0a548f793062612365c1e11bee180c7d68e090d3613544b986cb11ee206c6ff81e11bee075c04284491be2086470a49739f5a382426a870312e5260e4e6899d1306380a4d4c15b1d15269e776959909aa391c7d68ed29337266c2d085a50a2d266e0eb8085081e10444cd89cd1de526960ee81cf131e3904a738ea883c3091c3ce81e103ba1e340e7823d25f60b340a8938b0c722c324c2c9851335268e2d085a50b4e338c1f48cf693430f5475f499f8b4216943948536933b075c22180849337273475f4997806e371a4cac0d915d91e561958794932701040884991998e33242b48cce931f040c0a4495f92be15dc2b48bac931b0a1caa7498b8616184a4c4c2930eed26164c28ed8930f260c706840d1e2126162078dfe9307103c2058e06930316ac5ab44d189a210d24bfd563035d25f66018c050ad2302a4bdc5290a3e35ea4bcc0e929a523ee5758ae70ad22ba23cac1dd039e05420ebc1d712f514f613483a083af075c2d085a50a7a136c269879511f6182ca668e508f2b14f42698ed912de075a29ec1d725563b4c0eb92ab0c1614f4a668e4c8a7b075c955853d1e3d075e0eb85650f2a1e343b441d783ae25f44bc950892fb16842d1822312fa159c2b68be092fb168c2d0822317ba15cc5ed497b83ae16842d18cef19da15ac5d441d78b42168c4bd81d70ae625b62b68cfc83af25b40eb85a112fa25fc68485a1073a33224bfc5a105ba2c924bec97b0b46159c591896d05ba159c0eb85a31a060e74663497b92f225b40eb897b19860e7467a497b85ba2c7a4bcc5a119de168c4bbc56919d925d631c84a492e716842d28b610a5225c62908daa92df1c7c9c5496d92de075c2d0896d073e30124b6c96d12e2))) (q (ReplayFast.packedGroup 6 0x34d43978944951728d45454a8d95c62d0c5b6967516e5246e0f789450efa246a543ca8716852a2e5ab8969167d2a266d18536950f2dc41968b3292d34be42b4c9690ace15a45b94a8597ae36dcb3a8dbe950750341b88a818e8617ea53fc3bd0c464c2a53ec9152d6929eea4b858708a529e63b2842294ef06ac94a4a7586be064c1d34a738a921132538c1ab1bf529b68c784e5232529ae311840494d341ec8d484dd233d1bf637e86f90bf5299e15a8113077a099c1af871d03c5297e2528d65165d1c2e36c870b0ca9296e48a8a5980c21582527c64d08452936859829320c919ae335963e948b349c9b849e1888e4de24cec4e523fd25060f9899c91db108c1b887190e011c2e3858b1f05c233c2385d6191a1a0b84595450986be0e8214bd1af1f4210348d542958a02108a02fc70b04f2017c94285090e1609e402f9285052e0a5481b470b80be09e4500458f921e1dba284d1b70532408a034c0690a11107604b80d2879704b409c81e2851f0f241e581cb286109f681280df01b23e9202fca5f00be111414790e314be017c222828f052e43fa02fca5f083a024c147827d045609e4533858f00be512ca34823f1aca57bca6186350c5e092c4f889e121a5170600f85c080bf297c2c7803f083a024c13e822b04f20afc160805e8b1f299c52f841d01260a3c13e82790e16512c526867b28ee1a5c2c789412c1e1eec31a862f148a23b47b88a4f01c62d42526c27d28960a3c13c8a4d049a29a414b8f71081a104487190e514b2181c52d4a69851e3df42068411262e441452d8a5894cf0a3c874829722251c2e20e828f04fa0b0438586972bde163c3dd8941148a3dc487480e316b62cfc116824116620cb48684a45852e3df488980e31489250652f828f04fa299c14b8f7121d21034871894121c9299e7be9113081a43fc8828941887e2502385ca5f051e09f4385862104f209f452f841d01262d2c116824107920f2c9a381c70f0e1f1405f863b002e17842f196532b3d1c2e53382971ee243a420690e30e164392533d0ff262e396a532c1d3039606c252cc28f223a0a5c87541a1834206540f148ed8ca210d447685550ca24d2447689ad06d910761478a5908392986530838106fe2f62530cd49070a2efa363c0930d8e4fa2476c0930ca24d24476843494bf0a3caf04a4596ba0e0459f494188f2583a147c293051e0a4481591b70c0e2912385c43f1281017e02f946903e61c2a363c0930b4e066403386c6949b2d2c9918d6493bb34cc16e8b528ea307cc2a3431f877a0b04310831e88b70bf42fd431f8c760a0645b851c84fb09e422d8a4d14be09f41db94370f9250e40e395e105025b04abb809304de4a5427583cf002e0c7c4f54281949a2964526841c84fb0a0414b8a4d08b6578413c827d219655dcb60824b1efa024c137894914be5a5c87f80490892111494a928b13de4484687816501c61eeca73866f036244940e5875113b90a06526845b2bc209e48778281218655dcb60824b1ee2024c137894914be5a5c87180490892111494a89ef21da343c87481650f76038ca73866f036243c40e5874d13bb209c4ee8b8494bf293422d82792bc2298413e8297219639dc52f4a61949a578422d82791cbe43bc14090c314bf5b04abb85e90bc2193c2d0863a94b7187caa44a5984fa0a5c8654a4fa1ce115c87245038a06100a526c291052609ec1478279229e40acabb85e1148b396c8db445b88b6293413c8a45049a188452d95e12aee178452f827908b62934522824d14b657847b89697149e29648744a4f881a438c52790e494b709e43108293052240ac7d595770bc2296c52fcc6307961f1431d4a5b84f25a5c52d8a61238d296e20691b7237e293e024806b149d296622290e2948b291452694c321c5291613c845b149a291414994a9161e5a5c52c9577012618e42f094691eda296c52f8a61888a46da52fc03f01260a4c01491c718fa0b7452ec48f1991296e01f805f149d29665269648949f55dc04985e9149e09ba22dca4d08b6107252bd47706dd116e526845a94ab168c11b4a51828604c40f14a4f845600bc11b816905ee0f3a169c2d318a12936a548a4507825a82522ca45051e0a5c86f4a4b9222078a523c0f3005d291686882932305290e017880b017206ba520c60b1ca928fe3dc8a3d8e661da251dc91513cd28e649680bf146f1c7495e4a3596622d6c1968b3e94670bdc136802e94632fd45138bf8945f4aa4a5b4a1b95ea2bc41968afe942f285c50d4a2b82162062514c0610abd27cea2a89ce93c335941958c6313bf27cc63e848f1ace278419689de8ab724542ad4029925a047c1938029144b1e243cc86969447045c080410b80724cac3f9810a8ff3563c3fc4a2197d20b6c3414029823600a250fd4df042100a601483270c3a18ea50ec2491d75271e59589c7199d285e50e8a1718492876b6d84851865286e57c8afa94331e5c2b04a17891230aa50ac6032bb9229630088a4800721a440d966b00060852506c2911419284e96986869423180430190ba941f21a444b966b001e12e2506c0df081300ec20489fc9417377c9cb4a098e2a1432503c68f0d0d27f601d953693f30a7c3218be88317190c0c549f5813a02643c649f397c631f45138d1693e3298c3c486f90bf627be33a869693db34e459249eb8e32) (q (ReplayFast.packedGroup 6 0x512ca0080c928ce14dc93083bd04f224e4496805f0cd60a4434a844308462ac413d4291a52e2cbc07189ec833f05dc0218029052227242dc819e852300a41de8635125a017c13c812d027250cc930824d045e0afc45985090795067e31c86350052010c0bb89c926de4ee413c8939059a08f494b819f0d2a0ef4496805f0a6e1d441af842304f714f4489419f9fda2cbc0718c7c82ef010c31a802902ee09e4a198193a99a19aa021c029077a09e431c89390c6a18bc496805f2b9656040bb804304824c9c16f81930d2a108c22385371a4e244c36d826925ae0e8a0c9c05f264e512c94d965904f224e449686970f121eec1d583a3035609a42fd944b04f224e4496853716b204842608925292e01242254043805209e402f86391272572cac08177160a18d4317892d049a27249b78221045a4ee4021844500921a5c47889348087017c13c89392b9656045a1805f05be09e449c95cb2b024dbc28a83bd125a0dcc0c9847f0d2a111c21d842313b61b840218a8b13ba2a443b482dd0d7234ec5de891f1a6d010e1de82791272017c16f869508461b84223847f2b9602fc00b824f0a2a5604051892d06e614dc4e0899b1226079413486d70d72010c547827b2c76067a021c05f06e60b7402182911786350c6a7938d0ade0a4c8ff42918f5e2f146a38d2d1665010e0218d551a4a353c38486a127f5010ea4888cb11fa1c245e28d471a5a010a13dca87151e067c2f28bc12561067e59c831d169105de0a782412536072c0ec8226805309e431c8939195a344c014827b0496090c31c94c304f20924560900124c23fb40a1813d0262017c0bb869f06b24e1c0cf427b8e4608fc391802904f632b431c8635155a2b041d3832b0cd6498402f827924ea00541378273072e35a46c189690caa5a7cb46417782ee0a4414c8e768e4709e431c89391a2618e46568b112d2e09e449c805f155a0e9c19583ab07421eec39186970dc211fc430cadb10c25a4c56e43a7805209ec31c8cad1582400431a862f049a14dc13c926100be19ac93a8013002a08dc54c826e85a707cc4e0427b84f218e449c8d1304f24a1413c82470c6a50cc31c814f0a6e091c31c8cad005208f46bc8ac3033f31f416e82d2832709e452640298c7218d40c98243049632b458883a700fa2954a61827900be04c458883a7034a06ac0cf9697007e49e4124806f014605dc55c8a51120e00a468780c1155a49bc225894918fa09ea52ac05f034a00fc125892d016628da1d3d69704f2017c01f92790492028ca349295011e0e9c8648529155a11d63e381fb2ce50e9e09e8a51298605da0c9ccad032506e632985fa832711d425181b9160a11d4222863916225a5c05182791272017c55685292192064c1a6817704420dae09f824c832714a434a847f0c6a18bc496837306d6067c0d28193169e2724195961b074e1e444878af8874f108c3708adb16310dae34a86350c5e24b4223843b06be194c2fd88070e324b5c1b586d686bf18d43178791121e2a4c1d341b988ea128c23a869504f218e449c8e7f00be0b7c21186e129c20d641af834901265604582847f16225a5c1b98aad0a5229540cf81ab072e2cf40dc8b4f13920cac56d961b1631295631c969708ea1a5413c89391cfe017c16f842329c20d7c5828445252a4a8400996a526a22b9c4c3824d14aa290e37f85368daf111c96b83a688eb18e4588969704f224e431a892d00be51dc34b87890f1e1f1c3dd8aad0a522b4c23a90c9168a0eac0d581a5032602cc05c8b4f0e3a272419d83a306d64ba45ac8aa516a911d631c862f0c6a09e449c86970f8e1eec5698b112d2e2ab4294878f00be024cabb94e1129229d4ac085f106920d645a283ab03561b5c0dc8b4f148611d4b528b55a4ea112a521c1d900be06ac13c9581125a2a8c03284fb0202290a5a7c3bb130e2d36596824c968b07cc1d54b43833e27025a0c045029d2cfe302875d12c92a061b8873f15012cf63028b37900e1b5a599c57516cd2cc6ae6933504992cb631087a0960b18d45694af995260e8a578c2df01262d143314aed877a2ca434282df0cc52bae160824c95cf5874149887a95af1e643c5872a8e871cfc3a1834e95ab384495b4ad3a66a017a567c61f2c792a4e1dc842309d62a4a566d1ed052643da562c79b03b61442555c6531225293649c805f15561a5a0dcca4d158a490c88e917d142a03a40dc4ac58526433c88f8ac522352b267c78ac78822462255ec79115792b16074869d122e49ec17a4ac3a0360a648c84a39ab0228e255cc03f0262050c24f8ab895835a5c588852915592afe27e8100957b194c37e47458e8a58d255dc44d08a610bc2ca427b9576452413d90de95770a4c8604ab9a4f2267a55ad2b71a0d2ace47b93549563051409f81ae955f10b4413496980be0dcc16e8968955b5a1c16e93de95571eec1d542d585aa3172554cdd9255d2a9e4039330954b02140f18471133d2a8e0428406954300940694a9d8dd22dda53cc75f14f12a6ea7e81cb2d2217a43d043258f220d7419245c1803a170254cc359256d2a5e3dc879c952b43f4272910095271cfc2fd45c18026170237dcd270df617ea2f2c5e52c0e231c196884f165a4fec59b4a91967e28d4b0d8b56951f2e0c5be8b4d167a4fec98f85e49517017c1b989dd15160b7469b8d3d1a76) (ReplayFast.packedGroup 6 0x1425eecf8f01b2406a5ecc67b1249284e3008a1304292f5e95c816e927f10a42ca40a180da2f5c0508849127d2f5e132802e85e33f647e88fd71fb613641784bc59d0608525bccb790a2d01a6034847c9783187c23e4bbf84162e0a2d3c20b008a024c73f871d0b4d2c460e59382858717ec1618a4e9547187c551426b84d60b3a199c333162128e651c81e28e4f1c9c2fd4bbd8dfa0c9a5dcc68517712eee3798406977303441674b91a85617ea5c4d4cd0899188e21186230e011fee00a92748d9f464c83a87fb22d91b26325864f0a2d174e36785d30d912e0e38d87130a3a201c55b4b7d8ae22dea5bcc6a70eb62ada5bbcf9b0e9a3e725bac0f706090a6e1118573053500b60168cc296ab528c5aa454f88a611342a789e696832dd45a08d231a910c76128831c96eb2d041c183771a550a26643828896732ce48804b6b89aa40c259cd0fb09aa43e2530ca611876306c1c18b9094f729ec22641a383a22ce20cbc1a3032e078a55ec0610ac505a60b48a8295331e6455e4a87805e03de07b8a8694ab112c23d8e7a934f29544d384e515312d9e66f8cb305f62e925aec64f055d2d6e76082ae96af0e6c1594a398aae28e22e0d7250d5603ee07d80f70b820c025aad5c907492d3e15782b3072a5432527c649149d0ca61cc8328969734fc21a466d89ca19b21c2c25b07490dfe1c2837f199d2d260e5847c958b2b1437d417ba09e05ec8584365a77a0d949f549bd8bd217844de4b4584c605ca5a1c03b007a3fa216ac2d508a52d065dc8bd906f22efa191c6fd06451f6647787d929d92ce60e481ac833f090c0cf45ef8bd617ba363d4fd0d8d0d4e3e083529467082c5194b33881e4b6a09dc1cb027508161158204916707cc4594a9b80524b9253bc2a714ed263615f8a9a8f6318044c643578f620d5a492d4bb1249248e2f08922905f24b44174775925a1dd2172c02905c90bae01482ea85d300a41744b2d854a5b8a588c1eb265d2c1624593c28bdb04642f645a38442168a57cc59d28592bc60b495e885cf00a41734aed806e31ca573c56f1e091afe3d686be95bb0a7c5f44ad386fa4ffa566c1f326492b0e014960488b705a422d4abb94e61adc55d85fa958341d426b918a837324b40dc49bd8be226f229ec53d08992ae63e38b0a955b34246648383175d2aae3a78cce87a71a4c34a83d2954b0abc54882769533136c8fb4a91855e0d64159488d86420c9c10686fc86470c8c4464a8f881e4612545c8f70a1d2a261ca827688b708ac22d836e950f03ec0f14a85aa6e3374961497192e236da501ccc919520c5c5018bae84ff0adc13f4a7585fe368c180493bae3a007449d445b84c6116c1b641bb837632c2335c79f0cd529c62f8864f0586108a52fc7150a1d06e63f581b894ab48049cc89a68b5316a45b081e18a4614a40f04a4d8e2a13ec0364a3981f2266a511cc17065a303a1eed37f07b92866487842293e7585c30f8d7908011bee37d842292d3302c4b48bf893bb45fc3a791929383201ca6e48f191e227046158527188d27062918525185d25a61c18b8c92b31e4455549398a2a27ca49ac40d21e5247e20591848e8b528c26687448b470d342d148f1984e30e42948c3690ab15b4620483f80c215723b9c1d51431047e0e880a1023d1c8e5d1838117691c2e18195da8daf2a146a346a18dee2a4a335c855005e03e441f45e5916e0d4a2e0c3b903c516e60228794860f00dca52429b8ace2f72144c959060e0a2414d90ca8aa3177c9d5453d886a154422945039682220a1d6c71d005e03bc0a642718c9e09c21d3c64f08450dae7a18f6f053e3e721afc0850a06078a161c61d0e010a6618b8eaf19a50a4e0fc95b485231bf4a0a4193827a0daa02fc1d904820b32021c09b2c2900a6014804305260b0c148805f0a6614d452f80d10b2251d43b984370cd5017e1618291052618dc021805f2896090c0c9892a80bf0b0c14882931ec200a402f827914be07ec4db823f07550a461618293068e18dc0218029125a017c13c8249047a50cc14c82912896272438f87170a6a1e4c33f87f1058e37e4252844d013e10d49a4845306b2324a161c293068e18dc02183bd0052017c13c933506be2bb429a84a51aca459416f8af10cc60934a0082c314a10d7e13c805f00860a4c31b8347266a00a47b08b4b074e090c117892b2b02024cae5835f165256ec57343a7849a582c01f8a3886bf0a4c31b8e5a863b29cc22942d58b06500a14cc609049250cc0a74293852600a4a0792e68527010c0148293048e0904a258a5f2a96010c1498241289600a412384a51aca2b32149c2990d221efc14982d500521c2a16ac29904f224e4021802900be0b54121803f059249641d642d584f2017c49c80432b96560414c81f913810a6601492e6852709e449c804305231824124823d28662724166427ba6de51e4596419f83f20edc97993331659010e16a80298052200c01480432986092431c862f0c6a090c125866b00be09e4993929b0192519ca25965903b224e42e094c3077a24b46fd8a712b0200fc0088433033e112c34a842304f2017c49c85c1125a37ec0089401148609e449c83bd125a14dc4c1891309fa09a41808a22833f2a249b840438052200c656804282ef1ebc9c09490808700a413c86390c6a017c0218177033e091c12092612536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abe1ae80a1008e0934279821b0c5e18d414986930d2a24b43579271022203c40798a83074a243c39688ed91da17ec09084631b4523b62f894dd08724b5a396c62f0c6a24b40dc8959192a1ada357c0a109e6011c126821b0c6a1a4c49682b10d5e4634938849f08761b3c4ac8b588d5f0ac4349851515923adc99d435d86ba14dc023835d049a13cc15180a1043618bc31a86930d2a24b4a949333162229c4314929b2ada09da1aec047049a13cc15182a50142086c31786350d261a54496927102220094078835d0d5e2914350944b14751abe496849f08a231ccb22435d8c5e18d434a892d1556537424f8da28143053c52b80a0852b1ebcaf881e58f5e1c22050c047014239f40a7824d0c5e18d427982930d261a5449681e5074a243c4e092d70b6e028402382930d2a1a4c27986350c5e09340f283a5125a243c0a78e7d0846270496b82a30a6e24b421c895883cb0a8c1b9814f0a2a39f44e4936f052611fc496839515262a041ae8aa70dc21abc4f592e911da06e407b853103ca0a5421c86d7934e0b0e18b8cc3065a329a14ac62b0dae321cb1d962d199102860a78a57052a24b402386950d2613cc31a862f26de18a40a78e7d13822aac4e4929b05262ab405082650a6e31f428a847f0e59099608e89828143011c14986950d26053c73e89c1125a18d43178aab09e64dbc314829513422ab44e4929b049a086c2fd894505860ac413286510c9e29c438e80a1157e108a161cb2d058525161498c7d029e145423f94130e5b128449b42c3925a2aac68a892d18fa145423f872d058611f449bc317192224da396c5151406028c63e892d15562b24211872d122a0c5c4e3894515752b26496843b12b12ab68bf85f7232227746674295925a011c34a869309e618d4317936f0c5239f44e089c925360a549c38d7925461be4182801f29ad0a560a79625029207ec49686950d264dbc3148aab1cfa0a4c14a85fb155a1a5434988f70a2a028c22d8d270e7a2b2214ac6930d2a2d04158864f052a29c25a0c6950d2624b455585150146116c28084fb08462454564c595134e2d045018abb862e33b45d48c9b20a12ab61588277003a2f8a314c62917ca2e42367d31326a113ce55686cf26de39f44e4875109e6053a367c6cf155b551412646cf829e1b3c14980291462295e6bc947903f614da367c0470946011c12686092866272494d92730062005c73e862f2cca0a4c3498695125a295c1d083491526011c73e86930d2a270429b8d7909fa27ac31586ce94af18bc3498695138224b434a8aab00520a4c52b4aab8e661daa52bd19113ba2fca22dc49f02dd011e126862f008e30e4680821b1bbe116c52b810d17b22ab46f18609052633cc08681f3125a289415886970f1e1f1c55d812d15552aee99983c326022a8a556c45b14ae011c6f18047171630e46ef824d08b6295c10d810d17b207cc680862f0c122c6c564918d025a2e2c58d8ac9231a24b451282b10d2e1f1c555caab2a1a2e22555c78f24a605949748d0f16b1295e22d8c391bbe3684126821b1a02011c3178609052624b452b8aab144a51dc34b87c708a63f5408880f315752aae63e8da10c1209f468a94771a2d295e149892d1716310c58d8ac922fe463415183a502720ee468595871501116e6ef824d1872086c68080470c5e18240a7936f139239f45f589c9029e145473e936f1b420a4c4968d1919e631f422d837305460e94512869715021e8c3e392e91406295c1f38b5894af52444658875091e104a22dcc7d1b4224b413e83c11a2a2e8ca3b845b14ae0db40f382612df227ac38e802f0f461f1c0368aad07ce123c41480d920922aac8254d199716310c8bf82a3074a46448a2834920364bac7c74d0f810a078c0eb80cb005d33f604281e3012e00ba61cc0470052340461c8b8b15dd2fae3a884f39eda14da13ec27d01be038c7a240c780522faa023cd0f017a33f414980c71a1e34041268cf3054a4c9c63e82a90c5e18246ef86971b421f1c023945b1a2a13cc8a5912d1d2e45c2023d4770552011c68bc45b022133f614980c71a1e34041268cf3054a4c9c63e82a9125a4dbc67e8a571bbe1a5c6d087c709e646bc68ac3c1037706eca7144f381c6123c2798c5b22960adc7c14c4d8f76163a063c24d1a1e0aa415280c70f7602f4149917f189a310a687ca0104991bf637e92a29a17074c3ca4d01944a4a8a61cccad1461304e6098c39065a306a67ec0b701621c749ae49a5812e2692679ccf3062d33de670924899e732941968cbe972318a45c8494d8cbe4b4c4a64cebaaf22052670c0172bfd24d649a8f72927f114c49f844c99ab02e4059871c999b04b464fc90727d13276079896e992b02244e04c9383da2eda2c7c92d0b1d031e99380c699172b0c34b4c89921e4b5a2a9c4fd0aa5321e6998b5328c635c25ddca8f2319297652e8b188de31bc45dd4c75a6aa18aa12bc257036131ce48a8a3b2d5931a6321898892e749a44be897298bb3edc06c903298a30adc5814c4da312038c7c74c4398d22c62536ca6d20e90e9e73f83a72b3d30f680d8f8f2252451406c827e823f076408f4c338e760e82350c92d2a1a1a849b84a45aa1e2912614c651013e28ec37d4acf9bd24632545cacf0bf6244c5454be991ee13225f2c2630bf52a3e5478f8e97c7127c9a84bdf8176) (ReplayFast.packedGroup 6 0x303c60b8c2f171e2a746184d2d841201ac0174b95989215e45ca416d825a082c07783cb02da1a7a695c03300e50d36110834d28f24dbc3d04c338ed230cc3b84d259af2366c29b4d239226144a620d4d707852cc65988316944f289c6554969823a05321bfc37f12d1134607e809d0aaa1342336c5ff0cd916060be858097272e4c6204c4b952632724b9c02912e530863d485b495ff00a46104a95845a512a391ca9515fd0dfe1bf872296032b0c58783bd08452a560149445189527ae54a905e926b24b40178935017d0bfe17f89ea95e700a4a8d4a7f94fe0b32259caf315f62bd458084b315fd347eb0d8c049837306cb0d8c36958b0f548e6450b9226142c5624d198b3216742cf8d96916f3f3c06c904a8387249c45b81c2904f209c6644d179fae03648274c9781b23faa556cc9715592dc65b88fa89a2b318416b8cce96e30364814496d857e107203bc7e7001a01da279cd9116e2122c6dd42f185e213cc4b68d08926b244408045e58c66179213dc24304f505a649a90f681430ef4050402b805605a212cc28b04b109ae064826a98db0e446f6498d83a62632491c92d1245156604e8558948f08345234bd18a42540a59fc7a518d927c649689f0949b004c526431f84120c7a19cc7c5067125663cc895894e3192c53845e58f82179257cc763167d09ee73e827a8d4b181435244e787662be214dcbd10536139a178c2f119dd31066248c410ae22e5250fc03b143d342e48881b29a0308b44d94cfd80523336b008c06992f038c06f8f5085a313f41684c95867651e261ec22d1af1209e0f78b188f2b07bcb4d468180961e521eccf4d07b23f1a23bc82708ee1a0420346b58d6a03fc64a46cf987a1b3c66d4ac99592139426c90a68907120ca839654992b033c420882689072c742418b269923324401c803d1ff93246830803b1fd5321e830910d09ba4452639cac9245e1374855431b9962331c651831b19892b26857923109b648e255dc22f159120ce11788328ad315a455d4c6b8dee4cea62ac833046d314e07a8a0894732c6c66d82db18a513fe27f84fd1471142e358850a987b30f4593848f1a0930f6248848d16490bfe1dc82fe987301841684bf384ba2b8a557c02f019e2aba5f5c69d17cb4e541094be3930a06b25f0c03700e52f6e4a294fe97ab167ca424b1398d62c4a4a2cb29128916462c880cd01a2100a5c8c775281a2b8a5bdc22f116525164a296170bbe591a2c5c0db0b152d0648994549663147c67c4b2d975e2b642498bb095c710cc1634ac9858220ca55dcb6d170a15b45bd4aada08e03647e54aa1a6261e545508110954f315406c8176951f082c11882c105012a0e7dc80d920692a0666482e31a09295e05880b7005d29166598cbf06ee2e924ffc4fd134d277666f8cbf19b259d45d2497781b2401a4b8ccc32c3633ba4a2cb292c2e1dd497182c6926f012c11c835a91db074c0e581ac914335948e1435b85921dd416387990f2610cc079835a8e5b10cc16545f7963632fc1718cda837717dc0dd40cf8196033a2d4c5a90a4e14646e546cf9636124c66c419d833a06440f146a1a8b6498c359947a86cf078c1b38b748ca71ce477c456397aa124457142bd91ee4d62142c28505790bc64bb8cf4850b0a14178828523f913ce2b385731a05116e0f9845a857b47e415e920089cf2f842b68bda88b706d49a5956083c307845b0435d9a122ebc1be8cb681f703ec18141e183c225c2178c4d923e10b4e405935c850727fc14140478c72011a168c9150ac50a4e09c8ccc82ef3fa464b903881430434087819108660f2a023c0a11eda0bc428a80a109e6011c14986930d2a0b4c29b8d79017a05dc15782b10c12063c0d4839f0c5e0b444c1849f08a2022463e8cf303e624b42a380991476108c370865305850b4605084f3017a05dc344845a82ef13cc0bb82a3049905de02384f301420b4c1788537017a35e4087810d17b204b408182930d261a5423f82b30c1218bc350845103220d7467989830aca31f40f785150b5e232c47e88a110ea07cc2c485930db205dc3cd82d10a26129c16184e70d5f58644e342d198fa14541f3841505860c5c06c86530e0a38e20bbcc7d125a33f44cd85130dc20c5c16181772c32333c1688cae8ca70c5c4e386c102ed18a606c958c86bb02842c986d9052646444ee89c685a70b4c05042f181423db405084f3125a053c08781f302a21c7405880470d2654a434a89c126020434559925716224a6c9998aa304f20a4c344835d056206a422d8c7d130616a481980d905e10d7623f809f08fa0d7463e89830b5224da1aec72d23190286279824d043602841ae9587270d116e61e919086bb011c3498d13014213cc023824d04360a4c1ae845b24e218a4598853724e218bc31a8693125a044407880f315060e9448788ed125a256422881b91faa1ada314c635056214dc0968693125a127c21d86cf12b2144a22dc0470526116c1ae9327014213cca9493330d5e18a43298c7d08fe127c49b4653930631f4679862f0c6a1a4c34a892d023a2a2c2f8926315020e9448785a50ca61b8421c92d70d7205dc18b46298c5e18d43498695125a18a48d989451a291abe3578cf293070c5c664832d19511abe3578c7c928b270455546af973614a418b445b8d5e14dc8c686af008e116c396ca8f16c1)) (q (ReplayFast.packedGroup 6 0x2d84450435ba76625aa1acc1a70ee10d1605a834506062c3415281cb06a708f41634345847a0a941818b0d008a08741ad8249008a24b438e8d3702a10c0e022860924ea263a0dbc7890f221e640db42cf9bae3692136c26d077a0edc586426d8f3e1e3c34b8445011109864b38855189108d611a86fc83eb5c6430286a90fd505b60b68ccf18160dd465e416d8e8e49a41bd8381196104be05e8250804707cc01181f5044e07d4011892b004607d4130811703b20c0c0f98bb3025e090c7218ad7068a0e3c1cb826d059e1c2c377816c84db01fc01181f5060604bc1a28261071e2b5c0ec81f3125a1c74533826d0bca2c3a1a2c12f125a33541f6430383ea07cc0118721029a09845d981d90c0a0ee449685c11aae2d1c5618b8284c307cc49683931d2a4ddc05b871c83eb0d1c1dc816504c21e340fa81f30046043408782f7011e27d4a88426184c207cc1dc8165004607d4529925704ae0e4c0d28639068a2ca425294e708a509860f983b902ca008c086810f05ee07d4049809704ce09841dd894106890bde496805d110507d6087810d004605941dc81f3125a06a40fa825705ee0db4974925b060631ac56b835906a6033c3658aa30232241423e4359834e06a4087810d02ca0ee40f9892d0866099c5f1888286a706a412b81a7021e05941dc81f3125a0bf43658be30e3a09841a2d66516990bf6588809700b50bde1dc87931c861cfc55b425782ca1a841b441f58046366c1219256835b1644a3a416d925a2b0c17b402383e624b40b680230d9633540fa8e950e2e06b412b82f786a62c3a12bc92d004607cc365816d19aa3a5456141ad8a6605b41dc8165004624b40f986cb19aa3a543da87170e3e52f42c488b5035a09a41b083590d6e0d3a0d6cac3059502e684d84dd241d008e0b68345035a02e406880230f8a2c3a011c16d068a06b405c80d100462c3a0d6c0b9125a19e46bd40b982da0d1412b892d01721f0456189ef0bc902e60f9816d02ca02e40d8838f068a31e205cc25702da0d142c480b903560e3c17b83b903590bde63c95ef2d4a18cc93a41ad914611342a795bf0cc502e61e781f302da05940d682fd017210cc0ec853315e20bdc1a2898d28f624b43a142fd83e605b40b281ad01720f3c21981d90a662bc417e8345125a2b0c1648269069d0f3e0f9816d02ca06b4059805b068e27221a2c39328b905b612b8165077207cc496812d021a043c1e580cf079e16240d38345134a05b413194e704a10d162998257021e05941dc83cb021a10cc49680cf068a1d0ca3d416da92e05b42f08b88879f14cc12b810f02ca0ee41e5810d086624b40678345025a07cc9a5945f133e0f3c0318d9b0d42498c2f8816c868b0e4c0d281a9089e02644a48745086a114c2f094cc84af05941dc892d12ea0d144ba849f03e6059412b838f150e0e4c5874a8792ea14d454385331a8135ee38b835292eb14d44ba4a8782ca0ee40f9892d086e10ec21c8ab1035e04f4086810f079610cc067809901a612940318046868b04340878d7a80470d140114905841a543c04f8a8684d717ec3f8826a884b471448240ad843220643f9881110d200ec3218087084a4f5405685392ad514a60e581d90299031e01480c715fe14a45f64dcd8c16396a08fc11f15320c9a6e5c029248d3726302952286630c241984dc78c0636fe01b821693fb00f495f89fc9b5b00a40718dac9b6f0a9c1654ce1821a33826d6c40d248d36ae3f992cc9b4f086440c87e70fe653a2695c0d91a55027604e8a5094eb19143219160879b4c6c76a8a74836f108c1e68a05036d369650286db036e1aa452f4d9f996251cc6634d9984561ee431886371555163e2c7921c82c304340b0458f8c0a0e7c115858f0f7218c439994708b1f163ca284d978da20d3a516c789145936466648cb1104e331c4868cc48e4f1d843ad88070e4d163e3dd839f0b26163a4c7c247131d2f163008bc49b0b17a42f08a051479360eacf8d828e6f1da439ac7370e6a0d3a6c1c043035d35fe24e94969af7033c1e54d7193e63b526b4c03b29ea5592003c0070f612daea788cdd2a9d01a60ec80688ac32dac81945118a2214343c487910ac2266a6b3c04102991db63c787970ed905ee0da817b17192cde3028423121e2cda455d44b2c1d06fe48088ab10f206fa6adc2432895355624e905697cb180c5f24d4f8c06464a6a5c2af1bb609841d249a38c0a268a6a3c6930a2e27026a1c61f1b492da636096bf2cf116a631c81e10a2a11d20f0c1e10b522d824c7c23d0492011a363c2bf0d8d22ce01b8b6884eb082c38e827482db04b4087810d03e6082c13a801d012e22cc0b6427584ea09cc219898e9a8316447954d3f8e3e1a92616c5930369124e6168af7092630aa606cd5f09162d4a5f3cbe72da2303202dc05b01a5128699c81fb010a12840fd88a908052dae5b590389a7b1d342e98eb92519335e2c9877082ff1e24719417b99ae05fc0bd4cd7a10e409c0be91ca98e733645d28cbf1c42335a3bec77d2d712b265648c729a77111c3b84d398a76254a380c95b13ce1da2356c5050c4e1ab43804d378e3e5142240c18f090134d6293831695832b048c64d338a4e2a7255bcab70eb6145a698c4d51f6930c611c82a5058d185e30b92b6972f58646054b95972a15d42b98b96984f15342254b8f984e) (q (ReplayFast.packedGroup 6 0x15dc0f593cd260a361a2d1c1d918dd0d9e04489a504ed0c961928acb0c72265a19fc0412b0d0c967b0811b067e0d9c011832507562b0c54b43678236366c9cf892d07460e842c981f306ce074c031873501121ee437a892d0f3a168c16287690f8a19f44cf897e86cf02243dc8b7506ce5aca4cbd583161d25462148f2a91432e6c5924879811204d402e4863802a00943cd47f9802a1fe242fc727074920ce04489a50759201604481f314951fe60128bf28f3f02240a7807f07591e6e4198924811715dc0454797808a3aea393c0890f7628622d2c0890c5e24b43dd85a50e4d1e3e04486390c0e49d44e080150cf65c720edc1bb03b60dfa3b9d50d08760ac23b6c43908f9158e0f98204820f1fe408344f385424a1a22dc45b2b0d11ce8d991ab081e3e8222cd08108e61114842908b08b2417430080290d1e13cc7ad8037042a2054470843f2586420a279d4c3210111ce8408fe708e6530c7ad447388b24174845821910321fcc8458473210a116482e829f259a002c01d80db0fce01ca239d081132e4204845845920ba062c21b908288b337e484044258e9a553a1efc0552bbd0ef6249966115f90ee603e8148876f096c5c8400192a200021dac67911423fca000c47f07720ad458f80011d1a0ed42488485076d0ed623f80011d1a0ee46b783691819000611f80010ac62f22000cb1f08fe527c0008dbd092235ca000cb1f03ce0ee423f905700020ef46dd8d450f4a0e0c1e38d1b152a0ed21decb1f09224b62000cb1f077200041de849108e630321decb1f1b6256ac1dacd8f090a35ba000c85f11e6218c43c880510ba11fc82b800102b61cbc2b893db076a582420c847909e61e941de8a9f1a8a363c1d7838307be1164a3288d70dca27521dec49118190ee658f83b919020b6c6b743b9892233c21dbcc8d1b1e0da62c8952c83b7096c1b481d30849075622382b0839b01f403f89cc829708bc57140778c0601da044c3bd076e052c5878a89068e02243038d53077249d472d9259002a4fca0a5ca89068e0224a61860703b61e7c3c781cd0f361a5c22194e7086e49d40a58773093e128c009853726a20754388851283ab2a240448d5300521e5c3cf878f03aa1e6c1db869725ae111455889d10eda0acc5c94a89a98a0222543c07d00fe00ba3b6c3b9076e1db40dd8eb494fb13eca924a679fba036482a4a5582fa3f72526cacb037528d63f187ef0155284606c80e3209123661d986e911b127be02b8619258d278e1508643010e4a1c66e8cba935f038c45b4999863a2da20eec3d503b9265e22190888bcb179483080351ef109c6380845080d3252434f82712dce01a42114727989a18d4393822a931b11fc18b90570d9d1f7e2ff8a848edf1ccc3b744c78f26110426395be8bf3204440b87cf11d60fec2ec891680ef00f450a94d300ee2062149d4d3001a0c1a135c819007a34ba010c01d0041009e013826a831718040c5426d84da0a4a1b3c79706cd0f3e2fc83ce85770aec3ef4975877e0be23dac7bd0f69058608b816080d31e64034493b858224ea4b6c06312d925ae1eb8ac48f2b011405f819904da26ba18ec1f10f2906ce5f181b285ab0b5418e496783a629524a0c20b185124de3028b82920b0ef454745538aa62aca35ac71f167900860108a4c8673082c19c46b38c062faa106c20d0d690d9e3598366916b09b464f43cf8bd60f3a450c61f17ad08ae1158aaa90ab18145df47df96f23f52194c589017a0ca23e2c9272ab906e62fd842f03711f064f994588f6b1ce44cc42f985f22c6a3a2c48908fe278c58d86cf0cf232b417c80d128ea0b342c8822f0482270a244ccd919a2122458d473f845607cc685470b96ce3362335c05b0cd51bde02692708d9713647b2462798ee189c83484db2231189e26c84e520c5143e28085908a1b143c286862708091a865c68b95187615dc61b45e5806e00f47b145c185662a2415743038a7259aa0e7d0990d42073c21b90a5088642e485d84451fe228440c541cfa15e17047b58df920d2073c12090710052038c50895b2839f170485783031ed6396483f89c926de4ec40248ff101b617940fd90570a620eec551909f00ae10340e78a35214a10f4a1045e5a15e17047b585e506064ec40248ff101b6004c3038d652d0614cc23b94d7087a10a423d90b92b3a15a2181c5c1029e0c0c12390688607179430385c1029e09048388f6b215e42d420893ef132e1f8440986cb1fe210fc22496431aca24ac18146cb843242ea0c5c0870432062c321829f1ad215c49ea41cf810e00cc06d81cf0fbd179684c85c11ed617947f880d9006600a485d8df91b4e41a2319c057081e372a2f2c6330bca1a866fc90688c6717944c790688bcb17047b58029142200dc10a881511c242ec34485e5258642922f2c43f21311706a6190988a9f276458643f988723caa1f6cd1516550f3e37b8a7c870327b4242848f19c50dee0e981cb035d0dd66fc898e86c32fe45188d1e839f21a43e7805708ae073c1fc435ba77218bc11b43458aee2df2181d6bb178218ea167c02f010a1c54adc8510848b464c8c784d92315069eaa282a91b12069a11ccc851b69069e1818b0d068a091411c821d06060a94154892d008a30c459489370eea0b245c8960b019a1aa41ad81a7089204fc1678347088e1b64620888f148a) (ReplayFast.packedGroup 6 0x12d40a0843d09ed21c627c86f78b3e2b2c26ccdf909dd10862cf85991ada12746af423989b2108425782390dee10dc22188bd020637e443848bd84721bdc21b94e71c9121c67348f031c923a9c57a83e28def08e476184d9084212bc2cf86f71dbe1d3475388bf11c654d474988711afe1ed42148d9290e35bf4214859f0b32363237bcb750473136425784210b3e4d04442881b0dee08e432bc2191cc508e626c84af0842167c9a08881117e3a9c37b8edf0b3e166c11c8583093a362a11cc59f0b3616646c68daf093e161c6da8b6d1b72195c3a78c371d620a8c59482388def110c2cf9341110222fc753886b117a3c8437b8df91ce51bde2cf9341110a206c3fa803b053e0f8ca758e5309e705d437b44d98842167c26c84f31dbe37e443844f395f210842578b3d16c2110c07a84f316eb10e476144f38b3e190c9a0886911ba2b2c73195d509e63ac25b0cb6109c6110c7224b6188863b5a59ec4431dae13547684ae58b3e16745724af9967a2be42db85991b02161c6844af995f2136476f4b4d8c523c0a59ecaf909b23b7c2578b3d0a66586259ec5b72e052be626c84211bf2110c2cf88719ce60864408886926822cf226cc4af084217fc2cf874d09b2139457c88711da237e421b8e6d168e3bfa57cc4df0e9a17fc2cf8ed71bf210dc7378b471e0121c621084af0e9a15942ff80a30b3e21c457c8df916c238f421b8b4c96c337e42cf8437299a178ca6d8e67168e3bba57ccebd09a21142438c74d0bfe166c2cc8b611c8a03d44388e6316f215fc45c87cf16ea2be25bcc04b2ae12dd602b859f0b3a0fec30c823d1d0921c63a6803b053e04f46fe821910e22d9e2cf859d00ae0fec2eb85c896c310dc6fc859f29ce38f45a6ce49168f0a7c7554421895e3b9421084431e661394a738e5695fb021c2cf859b2d862bf2210cee5086e3c1c30380871dca167c2cd8421110222fca668e5715fa110c79944d189f6118c2018d1909a2170c0424b3d886e3c0a59bc43900663b0c2cf86288c8f3a4c3238ec28a9723dc15e936509fa152c2114afd8b361664b6749cb810e3bec95389ca87170f041c54af9827a37f257ac81b11852bc629787c312ad12be2578f3c8c5300a431444af895e39e46fc8eea895f12bc7754acba682237c44244af959638ec22284ae95972b2c257843710563c22565ce1729863baa04ec09901392b1632786628013180434780e301be3d2c7a4864308ae197446e88e710d2206c0048214957b015c6d64633a31a406c7c780d921a646448c286010c652ade20384710a8d2a866618cb506f233d23d2c34d008d0c6618c87a525310d9e1b382ae947b24b4219825d125d28a6496810f0252201249cc92d00fe01f4402492f8e3a078a48cc1fb136d1fde08e81f3100a359c980478f9bbe1a5a3b0c32b1c01198604293508c4f00bc2618a2881ef03dc01743df8f7627020bdc721048e0f7c303817b08861d6c3b08c8b125d05ee313824707be532c3038721039e05ec227875d13aa1d8c5504627848e0f7ca6587210c0e073c21b817b13aa1d8c645417ba4aa00a4626817b0c76187c49c43df87be1eec15782b3072a1e3a1efc72113aa0aca0e7c58d0f7a4fdc0e78dcd07be37e469b858d0946200c5a7844e8b9318049e8821487bf073c30387bd03fa1b6c5618806839f1fdc303892d0b1a1ef4a4f8445086e37e4a66927507ca28f400a940f0b1a1dc411f87bd0ed21cec1d0827912b607ec2e485311df2073c31386111fc624b40fe8d850e8e18841088811103a17041ef86608fef503ca4f84a3201d1b2e30086ca8cc319848a1900d228241bc3fb913e8cc3180410a8819102a1fcc47086610c864024836913b01b2246252acf6914aa3d4a365c5ff21c1073e7e981cf0d963d9a559cb8d03d2079c57a4089998232fc6658ca3258a3312034c08900d106de04481b6859f022416742f781120bda4fac08913e90276044809c934b02244d2451181121442555c089166d128604484a09547022469f4aa18112351a240c089090116e604485b88d0302243404a9f81122d3254bc089189513fe04484fe836702240d942bd81120af20cec08903392a3e0448aa08aa702242a94a8b81123272132c08904c92a260448a8a94f302245f449c18112270235ac0890d69068604481a094e30224687494181122502311c0890c4524de044893694d702245594a5181122a8a42ac08910a91b2604486c881ef022407b41978112065a527c089149d292e0448a708df7022437d435f81120d7a1d6c089075928660448a7893ab022457c49d181122cf21e5c089079526c60448a5093430224535475181121d42140c0890501267e04489b08d4b022435241d78112075a042c0890109252e044894a92630224498499b811226824cbc089133d261e044899a8cc7022433149858112261a34fc0890d3d25fe0448d2692df02244c24965811225ba497c08912c9241e044890691ef022447b48078112201a3d0c0890f41151e04485468f1b02243c6471981121c6207cc08901f10176044805c8b4302242d0451d811214723b3c0890ecd145e04485168933022424c44878112121a077c08901dd108e044842283c702240f147c58f8e128c2c193e48f3b051c302824317791cd604482c1125d0a6e2ca84411579088e14d93c7044636cc2bb8dae8cfb)))) (q (q (ReplayFast.packedGroup 6 0x21c47724427811e02444d8442189f20fee0a0860b1cb601d2006c075001a01243378140801b0fec0068e4487f70fec07596c511321f445728e851dca08f4731860129a50fee27c8075001a108426d84268383111c03a400d801a3b5c27c84a707ce01d422381c101da227c44c881b0fa201d42cf859d027a069c6fe8e6300ae00dc1fd85cf042d070603a80450282166c2ce85991d3a496cab195871daa528c11f8dc0801b01d400684d309ae108424380ed03821114213c4471dbd00362ce8599001a22643e888ad15ca116c74284270a55116e03a8445001a226c43f8075089213dc2cf843f08b612f2243c89b10fe22643e880750b3e0fdc2228449097a13dc21f845baaa612d21fbcae51d0a0fdc213c40f092d003603a81410b3e166c2ce96c5097212dc007800d0bb617641fd886d10fe109c21094cb0af613e2210c07507fb3914222851a838301d427896d709ed06f67568140831316642cf8d8d02821aa435c8781038206f43bd81672cce2f3c0c48d28843f1d4408780ce840f4a0407641f7847e4c4a0c4c37d27f90606ab186ab2b0e116c1cb80230db101d60a080750302182ca658189086e10f428d84f7097a00a40be8207043e07dc31d861f0c4212ac27a8ae510e61f743fa83f505b602aa10fc1410b3616742cc87030e3e117c270857d0a5a22b445d4207886e00a425e843d09ee1a2431c81f78282182c2cd8599040e15f42bf84db03ed081e0a0860b117222fc44b88e30842197c0fbc4b10e8e3a3a0c0c0750312060478381412996392425a84431e0605f401484df1c0a036405587f3103208646fc8e68830313b40a08443299653246fc8181095e384a0c0c1410b3e166c2cc934109e6220471e8e73117e05f457e857f09c21d1c5518e6e80eb07dc03a81890b7a0ff4742860d117e3b7c27c859f0b323b940c08eb10c8e37f406c85071cc6081c24f84a316c5081e0a084f9040e3af42078d371dad081e10386051a86187c2318401002618ec379821f0e360a8c5278945090d141e7728219102220643e787e70a0d191e01484f910623af4572887310360924b558e628b7b062403a81f708a2050427c8ee51b8a3af40148243047a37f47318033081e16f476b88110e3e1f3c352874716cd18363f2881710de220477d8ec30a0e3b942dec219047a398a283c4f91d0a2b9475e8d431062014c6958dfc89df036403944af8052272a210c4db2d890ff622881f79dca06240fb8dfd08420ff424ac2491cc5108621c84f887fb13cc76141f7966e13e203ac07507fa39140c481f7084216f476f4421895e167c2cd8421093a160c6b044218b3233620fbc495095e01d42cf859b084207dc0d781670a0d108603a859b0b323b8c6be43fd895e01d40a0859f0b3616742cc860b084213bc2b284370c1a35f46b18d7714de2d7c0b38921108206bc1fe8b488c1b10840fb81af02ce167c2cd8507893a3582277c075095e110c21081750312394c01c85071ce64a1413c843709de3c0a283c039086e3ccc781829f09df3bec95394ea884306242cf8437088613bc01984210a0e05f45a68f328843110c21b859f1ca6395c7248507084237e42bc8e3d0c022d1a277c14109de53246f944ef88860504a6485bd1c1d12be03a818909f2146c25784ef09ee16f60be85078b3e166c2cc8bc7179a56ac5e544ef887a12d4276c6f7097912be0ba81890a36125427b84af1186206c25e8df9043213ba257c1410b3616642bf857d0e8e136c25744dfa992050203ac14100ea532c27c4075831201d40a0859b0b3a1664a6584ed0c8e118c23584df1cc6081c025860d0b7a35f46bb83ff07fa30e407a8507033a04422dec5bd047e1a02323c59f0b3616646b085831ac5137e26f8279028201d4a6584631d863b9401d86010d8a5b72276c189028201d4a6581890b3e11442318b5101b220c46fe44df8b3e16640148c2b093a309203ac14100ea532c75e44af948212c20c0c59b0b3206043a9857e80eb08e41fb8873103601d477243f795ca0fdc7428497848637f203ac23900ea37f4124865687c700a4ab240758066015c1fb88730fd2036403a4239a99605020c4c1410472386ca658e2281db1a8c0768188847313b40a0823915461d1c71b8e231bf210dc70e8e290c0219643448d36847338b471182391c62138427681410b3a1664a64860b1bde137c713843724ea38a40098e372dba220430f9351115e127ca8f852c847313b42218e228283050411c83e30c8e125c2218e30892f050432388bd1c3638dc1f18239095e139424b84371c5122f6a7383e28c8f0f8c222823889bf16742cc840f1b520fde2cf859d07ed0f8e11c8141095e0f8c26f86471c463b9476f84e51c8a069c73188bd1022371a45ec869087621c6b6e8ec28c8f0f8c11c8141095e388c77286471dbd137e1f18239028212bc7118ee51dbe137c323c4970af710ec76144df9bfa0f8c76f84af09be13942bd8ed689b30254049864687c708e40a084471c4508e611c814109da112427c423989f2050427684f7047212f4257843f092e12d211cc4af09ca13e4a73851a828312bc11c84bd028213dc27c84d9053e21c428d84e502fa28ac1f14871a9ce13e2279c59f1595050611c84af097a13e421e84b509b2167c9a0888510361fd40a084b100760a7c1f194eb09e6146a0a0c4f910e2) (q (ReplayFast.packedGroup 6 0x3edc8fd8c5d23a6180402b8dca857b539c11e82430c7218bc49686890052377c2448695093e585c43d961d0c02121c2d48463057a3a6422f82150c7a205403a88e123fa1a1c8fc42bd8912121c231863929ce377c34a82bd0b52128c31a862f125a10ec2ad8495094212acae58093016608dc24b8a99189a019464444ab808a24b4670802e894318bc31a892d0876156c25186950c7202f424b89c11911125e11191f8892b007403380632ae61e52243c489093e585c31c82431bbe0904317892d090e111c21d8493003e019c999851089270114a2c82372b96314c01744898c72090ca738ddf125a28941e18d072c2e01ac24396ef008a297c07a802e890f18e4a738ddf0052121c9cb94e70c7209041218487078611343c7961700d61eec214847108a624b43fb8594890f08f412186350c5e24b434486950d26127cb0b887b2c3a180474c8215102a238432e863d0a1617ea231c6952542585c21c84470946539c11e86390482090c34485a90a6e32b424082f9045a118a240c87b08be190c8ef446399e618ca22fd03310f62b74b0e43818702122222dc49f08a506de22d81b708be128c512445f8f8e24b438f8aab0d264f9222dc1b70b1a0ff20dbd54d036e18bc496871f0c0a1eec4988aab0d5239845ac41b7925a18140db4421884e24d21fec6390db10fee3dd871f13810f7e1ef86d887ef1a544e043bd961a096c63c439f879626c402843978a02188a1acd0db2342468c80f818b23310b3e489842b0a1908e619e824c840f24b43f54113856a044c3f841f7a6d24d9c5328938801b003446c41c5801a4d120e1c00d167d06f600694be836b00340e241b1801a1f6a0c4c00d101106060068784811f003446b40658ec61d74211401183620194008875d0ec60502032c0110b1e164c0c093a503e624b49d99255036a06340c480650b4e0eec3c682cb153d01960c6810f021a07cc04784331016017403241898022164c0c441b58b260044532936712724da40c4c347031106062c9858f00220604a1a8247038106060c08593036a00440e083470ec627040d8c58f158506062c78ac30b1e04340878181025600441a38a0503624c8439689c10f762c3a0d8c1f3134a09d20c0c1b100221d743b181810f3205020c0c1b1031e00443ae8763021e164c0c0810d03e624b4a0a8423037a53244a589f508a106f654f86050cf619fc3f881c316dd06c60878593002207cc496873f003a01f4441871f03133134a2841418a2e2702008d21d0b260042064d6e1145a1692032c123153d00460089321161e24b4644401180ca164c0c4858f002219ec06481c1021a043c5ec872d045e4d240d8873e8193163c0a08011837a164c032892d264208fc3b8959d02de0dcc0fb8b2905920b2c11781d901920b4c008823b0a2a12946b2916506c107de4968593031205bc3b881f3269206c492c8d8283630694a738450831307cc2c9892d02ca4d341cb8267031206c4a49880a838307cc0d794bd03a624e49b741bd8b264de4afb41898e7656220b7c7b90e6d03b69d18a7e80cb03b40c4839f02de01942c981f3035e0904a0040ed81da06241cf9321161d066e1de8493091e124462240ed81da062449696c7143232220c4c16f00ca30b20b7ccd7073e05049908c7882831eec4968c89121e555a076c59326f10196a738cd7033604340878481125a033c2c98065047e114422980990e021eec2524065834a0d62001c69500ca190c076898f000643f434489891d463ee2001c06501da263c321861f0d261a5434480292542579c0b7961709d213ec023800321f214ec0a08a0f11ba197432f93110e8e27420a0c13f2719000e01486430c02262432e8fb511ba239c29d800281db1a5430392a10b8901d630288070bf50196032861f0d261a5434492a126a2579c0b796172c1e0074280842300ea11148f08fb1008e00a412390f50c021ddc0de889d102a39d447089e5235901d634a92a126a2004c03293b108a101963498695086e350c41884631b8a01940b780470a02108c2ac8984801b050403a8605090e187c0068dcd0e3e13e431d80ed03821a5449684870c3e050430280750b3e166c2cc843b09464a842ad8d9c81db07040a086a909f629f426884c9003e03f49e08551080d024655a8bda801b003403a845f088a3b5a006c00d00ea108404883fb01da37f40148189110a206ca5b84948313116c27c40ed87f6050403784f90122040c28a859927de053c39083f704821284656929b1141024603a83fd00ea02440cc80ed004a492403a40ed80ea06640228141026a07ec09b892d031200bc07a94cb01d906260a094cb090e01ac0a084f901da011c354935907fe1292048c4870a2a01d4496809103120634042880a831324b403a80450a2a024438e81a7090e050445a8279040e08e427c8e6301da10ec22d86a926b2530407a81f71d8621a477282cf005e2374300928d07fe0622076c075008a13e4768845b110221ac07695871d39081e03a8449088e13e2048c0750282023c04a80910776151c92d9517092e112426c8ed1040e3a7224bc59f0b3616742cc855d1b2a370424e85c6890f003403a84219d7a111425541f780ea011449680f503ee00ba1fbc60526b5003600683fb08423b5c22d887d0fa20fda0dec0370429003600681bd07f63b4222dc0750876) (ReplayFast.packedGroup 6 0xbc2258537024e02fc8c74127827a14dc36b811f81fe131407e85fb26e2373c58340fb92be271a05fc6270445027602d8a250486298c02d82430c7202fc04e40f781ee03ec6498c17090a123c60c8955183903ee6178485091e30d44aa8c4681ef303c242848f1822255460a40bf995a00a43c78af30f8e512c50b409d995a016c31c8317141600a45fc8bfb146230146388bf480b706dc121824b0c6a18bc49686950d2603ec03f807d195a04f4098805b084e10ec223849f005e02fc6448a5b2be624e40fb891101a60b249b08421033a29e202dc131028604f403e807f01f611fc0db8243049601bc28a8635125a058409386fd270e00a40bb9327023e027402d80f682ef4e1c656824f134a28cc137944b02ee0e8c2b18bfb18022fdc5fe8c0b06ca2e320bbc011074203220b0c243049635e4093c029195a03ec31c8a31024d03ee124816101f60aba0b0c14304da090c1258d79094604f465681b729861a4c34a86350c7218bc496842702c223dc27f85fb124609820b0c47f088e269c161823281f718bc31a86950d2604c4136807f00fa24b40a189a5005e090c1258d79094604f46568279298611fc0db824900de145431c82b3057a17ec31e892304c6193c07d84230dc2140427e8161143a36142b28177039a08ca0bbd3110d1231f44c18cf3058607bc2d78177173a41ac46581ff1686085456e887511fa204418b919703ca1aec0ee42bd995a1a4c34a892d11ee1c644bf810102c2243c1b1426d894618e429b40fb925a18bc31a86950e3217ec17f899b01f60094275826300b62562119c317194e330c6698c7119dd07363158a6d11ee13f42fd8423088e2d72093ccad0496530c251847f0486145431c80290c6a01fc1198aff17da0734136809d00b626c4093849f0ab21b841e9405b88ce016a136c029125a114408f856517ce0f7425641cd8262050c49689a50d3e07344d88261893e016a119c62f0c7218d46ef82430d2a128c09e813100fe24b416488ab28964a6c49281d30a6e067613285fb0c9e09a421183cd157d049e014892d00fe01f46568131100a0be457f8bed156658ea050c0750c7a2622031c6950c72377c015823d0c6a0904121892d0d12053c6568063014216dc09387910a6e1bec37f84fd0c7a08cc1618aa718f9049e01582430c7218d4120814f0b6e4dbc4e486951bbe18bc4968423122a243c29b87510b290286031802b048618e431a8241029e585c34a8ddf047a18bc49684510142293c2fd84a311ee2d62050c451195a27240a78ddf01421e942e18127055e250429b4127829e38d44ff853681434ee44a084a30a6d018e01582430c7209040a786951bbe0fec35a402b8c720904317819929ce00ac03180cb024e377c05083fb0d49049e31c8ddf0332539c06580632c2e00ac656812d0c7218d4120862f125a00a405086950b6e152c29b843916b235c4132895912da0f2c0ce81268467406c8c88add21a5049e9898237105e28c428480c904650286b0b8139025a2894a3b86970f761f1c29b8b5914e606440ce81a9014225b4a3d89330f41032e01594e708a6049c34980ca824f0664a73802b048618e431a8241047a018c22984a30d261a5423f8cad0c5e24b46448126848b0acc157879b1a9639d45aa949684670dfc1d5917e824f00a42289617025a1454496853704ca25042fd82af085e185c9b28127048a306c71a8b7b14c1049e0148127143609845414127805238d41168c12819718e41fb406380560664a738639048218bc093845b025a032c0e9819d00c5032e4aa8139125a032a093c12703a6499a093c92d0c5e18d448a89550cf200ac0cc81390c720f2c4cf80d1046e14dc37f84230d2a10a45c440cb8796267c06580d1101608dc29b80630c2e2adc228406392aa4a843dd85948057066413680bd025a04e44838045195a08f431c86350482090c31782330a6e049c6ef82bd03a6018c54f8c55148e0afc06892711b460ab45ed802b0a261b6c1d289e114490af631c8045033209b405e8139046614dc6ef812d120e539c1e580ef1a5a0af45128da116b20b3c2aa8c26859f133c2ca85f112cd0af607789070c6a18bc4968695088e10ec27f85131a46156c5a2895884db04b409c8907125a09b43ca8063101508ce0cc8139008a08fc4aa8803151d08363e384a30f1d049e0228233024e4adc4838a4683330af41208243162232b41678029041a090c65686390482539c15e8199047a2bdc23986331dc22e2a239cc2f06b6288a106c243195a539c15e8199047a18e431a8241041a33cc15e835b845a0be2106c2b3195a2c4449686331bbe0be4683806b04be096c4e1820c859f4ee417c420d9226217a0ccc489008a18d4120862f125a124c0e481cb03320b3c049809506b62564a2c92af256e27cc10686790d2a2a5a167c045125a00bc07a850d14be0b3c24f8dc28333124c0e38199008a18d412082430c5e24b400e806b275a26fcb538a090cea2894a668d1308fe111c21d89db12b2530412782a704c6322463181bb08e61c2a249c24104864c020ccc2410c5e122405e818d033201144968493092a2b540938a70892b2f6c36394fe892706640c6899f125a5164249867b0f41122615e94e7047a090c34485a91a0e121e23190fb1f6e47ec8e989890c02015c3218dad23be10ec8f44463a1f6))) (q (ReplayFast.packedGroup 6 0x42c5ac40098152539c02d86350d121124221843d1bf249d40099351033a002407180d92c4231a481f40098052073432180091e9a2b747bc400981be00247a041cd9e96037c7df419d80b63f8c344819d0052079432181cd1eea2b747a441e580b600a451286350c7218bc49686891e963ddc3008add1bbe08343c791d70c7a14dc5ac87bb02ea17ec4d681e5079e16520e6c8a51e82274c7bc419d80b63f8c51286390d1200a46ef820d16b207940ce805700e61f8c3f087ef106e204c17482eb056a25d420681cd0c8654dc4c48ffc839b40fc10c9108833b1a240ce89ed24090676014864313123fec3ef9106815318d431c81cd0152110c93a8a2500264d441068b588153016c07d81f529ce3f7485b8029006a0674222843720aa48a404380a90fda1f84039805300ae4d4490b419d8c7203ec6ef8029039a48f4a7390b70422448447c819d2489084631c820d246e32b431a862f048e08f48d389f113bd07d60fa8fdd14ce038c222923683eb11240fa41cd81f6016c31a954b24ea004c9a881cd14ce07d62218a111f9a037c7a941cdaa96539c02d8df91fc603ec34481cd1ed242dc84e8443087a42b41f990a2839b552ca73805b1bf23f8c07d8689039a552c6fc80fb00b618e40148ddf041a14dc27e81e5248a416490d8fe1224a10f402b89fd2459079631a8639125a2aac3dd8e8e839b07940e68fdd1ea63df4221843d0c063f345068fc283cb485c81e9105088610f4301920d141a481a0e6c05700e61f8c3f0883710260ba41758a15056a25d4890840d0886444a083c057060d03ee31a8e5b125a159431a86390c5e041c227826f01f649d400a8017169610bc3e285fb0217130429b40fb83ea08440858107142209b407d80eb0d36139401a89170ffa23d207dc689021609b401a81f509ca08440e681070aca51dc49686b91912539c02d863903ca091c5058565195a07049b7855f01f5041e108810b03ea09b4251892d0c5e18d42b286950d260af421b855b0d1200d427281cd125a159435c8c890c720dd429b822303ca13a40ba869b01d6041a15ec53f04c109b608582110aca539c31a862f125a09b4aa59275057a005c34a869304c10af60718c9684db159431a86392a9649d4009801504da0af4512806b05a50af631a892d0aca07d435c8c890c5e10dc251855b05e107d608582110aca18d431c954b24ea004c00b82cf03ea0af20cec63524ea004c31c8a25033a0b4e34b93510f8e2d62167c3750aca016c31a86390c5e24b4344865512ee26bc34a86930946127c130853726a20474691863d0eee036482c410b8c6a396c08541b7807a06da085c2cf04221594a73805b021629547b48fe11ea600a406f80391f9a10dc7e194eb0fe6206450a8df91ef9042e6fc868900b60b3c169821129ce00a417f86870216239c46f8f5685ff3dfc06f818b1f9e10dc7e2410b8d12016c16782d302fa00a4272868702162392169d4e71e7e3d5401485ff0d0e239c40d964b1bf23d02167c5650c7219bc0fa8013057b09b41ef4233846623ea14dc44f04df10b40354211842218d431c954b24ea004c00a826f0f121a543e3806b26a22d62137c565042218d493a801304da18e4317892d25421a5c9a884370946156c29b856904ca1b6c644426d8c721e643c586930cf256ec9f28b5884231594a7386350c7218bc496954b24ea005c0fa8c89042209b46ef826084db159431a86390c5e24b434a87c7089e14dc111842f098217ea130c55314d6261c4ed84fd0aad07d631a9275002e18e4317892d2a4a07d474784fd0f7601943b74233868a2dfc2b58b84842315947b68ee30ad107de31c8ddf07bd079606c8ffe839b06dc06c8a15102e23ac826874d122e176c0148bc4836f285440c932b1022225c3c185d10ae24aca05fc0d9200501ae94f87bb0f92255433c94e700b6145431c806b0a6e13ec7f9847b085210f40e981cb13922ac464a832b04462ab462180bf140501ae94f87bb0f9251dca73805b0a2a18e4317819d00d62ca46fc82af24c22bbc0db833b039a0dcc1bf947b02d907364aa929f0f922bbc07b8360836f09341a681f307560dfc13e419da53e1eec1fe4127907220d43f387f31026084480194e91ef501ae94f87bb0f922554a3b8a2529ce016c31a86390c5e049ca258a9528ea4f2c23c8221048201acb129371087a1adc1768515033a2b2418b89c705862e2c18c8b14833b24b40b0933f05a614541118a691519049ea73805b0c6a18e43178df9253e1eec4aa867928ee289428a809d089e370c02781cb0b2a272464a88ed06560dcc2b2929f0f761f244aa81770aca0c5c3a28a5d024e32a46498b2482ef0c5c4b888a107da246c05fd2f9163102764a493710ca2027202dd4c300b5027655286b680b7016c31a81b700fe01f40a181310492027405f82af134a05dc34b87c71b42090c0ce944b055e114c22689bd08525b642ca419d80b618d40db807f00fa050c0988249013a02fc15789a502ee1a5c3e38da1144a18e4af989bd05aa2d6205fc14300fa01fc02d81b70c6a109ca6181770d2e1f1c05f4177925a19e433d866a817f027402d8243036e092c12486350c7218bc05f416199e631f42478982824f4be4679848f18f902fe6d0807f00fa24b4213802f144a298c6569477017a02fc29b859509860a6a05fc07f00fa) (q (ReplayFast.packedGroup 6 0xc31a800908ea18e4496869303c2110c08e8d851511013e31a80090c5e013c031849f12c1018e004804f00c6000c31a84750c5e18e4a738e5b24ea4fbc009840524ce16541118aad013a2c6a031c63507c9013e004863507ca013ca738008809f000c0048475009e110c512945500c5013e001804f03924ce431a80090b5251543cc8a2524ea10dc00b8510809f000c23a88a900c500260018475009e01f41218063195a18d431780030c7224b40048405168200a405b88f0801318e46ef807f00fa090c125898f195a18d43178003125a4a8424f8009155e1e243dd802526761d5409d8a37023e370a027c6391bbe00a4031811d195a18d4001892d11e2013c0cc80a9151202de4918c6481531e24a2a88ab18c9013e31c8003029e0904027809d9a6a0a62031c63903c1016e09a8832809f32b49f7929b05f100264aa944b0011008615982af144a23441c2804e801332b40634003804200244c7805b0c6a18e4317892d000643fc8ff8fbb0052377c031909703ee4c44901899d036e28bc8fa829301ce038c8f6869504c1018e004898f0042018a001c0210012263c00180638196064a001c009131e07dc988892d0042322431c820d1bbe00a402d86350c5e1a24031809d0d2a000c05b85fb26e2199447288e70fce206c65680a921fa3dcc82f89eb220243cc01a874d00ae01cc0148c3b1a92097c16b8c56816f099429b409d80c600244c781f7262218e410680290042016c28a86350c5e1a24225878f08a64dc43e48699016e02a440b881511d620dc470809d06e60a9c4a482b505d2032407b8a95142d032684791ef122e47aa04ec0290cbe02749008de1236902de0048021125a07dc644898f00b643f47b989eb220243dc3a680e316e5018e004898f03ee4c44014802100b61a2403180c911ce206c41d80a91ee6431487b80e3016e0ba415b90be816f00244c7802100b600a40fb93110d120324473881b015243f4880874d13d6238c4758063089618d4317892d016e17ec34c86cc8193550c32f915f0e9a456a05bc63d08561974b0b88e511ce1f9c40d80a91ee6417c87981692b15018e0318009131e07dc98880210c7200a402d8689000610ec4b5866511ba239c4709289103602a487e8f7320be440486290f321ea00d43a6820300ae34e4046933721f21f4c1a480e926364332031c0210012263c229845b055e018c9938cad15e502a610a964b006e3d72050c8170bb61f5204ec74d0ea646e2043d1ef23b210347de404f813a0aba015c0b700a1008631c80210f8e16dc3c740218c7214dc004898f00b618d4317892d004219e424f92a10b9651dc3dd802b027e05140278595010e1104215842d00a217ec557876708e20482043c00900424a843dd86390a6e127ca3b804f0b2a00ac120944b195a1134036c0bd15e5013e24f86790852013c27d8ff28057002401092a10f7618e429b811d00b6011c015935d1392499c2ca40218c7232b429b8009131e016c31a862f125a008419d8d710dfe4adc61e89f30c2e349426184c10a9a048c4d68915005606e404389bd012600bc5ef8af28043002402d80a9088e028401080a91546111c349869508fe032431c8537023a00244c7805b0c6a18bc4968241027e01440698915010e108c0e980610a0201b2069c639028a04fc65685370012263c31a862f125a165418b8c9b01a613f447b84ff08462a4c2fd88ed16ba0e8a069c639062e1594004805b0a2a03ec370870f1202233c2d68cef154e2c92054c0c9004218e429b811d195a00244c7805b0c6a18bc51280eb048204fc0a280a90b2a03ec59a8595028a51dc1c0812f0be219d4ade8017004a007c07c80d312460b244de8a7704d205b48d7412f827e14540b088a302e20b54097963282e3074ca2e836d12e505864c281a102c614f207dc6390a6e04746568009131e18bc28985a32c1e06840cb82b315e502a651285890152144c2d1835f02e206ec1d28381235d02a628a892d09f613042fd863d0d120e0405489dc81d700241c091888193008431c8537023a32b4004898f00b618d4317892d0d120cac023802b2c2e4d749b78595010e28945ac84c10bf618f46798161015305a48f685e52269021e496862f0c6a245434a869308720b4421140218c72002402d80210656011c043844700c5021e3dd878e80431eec31c802108fe1e3a010c0210b0e0044496890f0f7618e46568ad10d26021a050c063008d021e21186e10a2a01ae18b8c7310c2280a010c7bb0c720dcc064878f0d260fea004c6350012127c01084490ff601aa010c6351cb6002424f829a801303eca73805b0c6a18e4317892d0d1202a400480210d2a1a4c222843700060af46fc8fe3010e3dec7a889f91f81021e0438fef214220ac8334087805218bc34481cd01420f5c321819d0eee175405f9003222e440ca9b808701d6015c98740a1925a1a2491580a1221507362ff819d221623e4911419d8c864b0c3bb88e5017e57d480140218c6a396c010410b854a4a12010ca25001202a407d805b0c6a18e4317844f155a37e4014819d1ef63f2c7a886011bbe08343c791d7142e1f243dd817502164d4420096592c2e004c00f80210489067602d80fb001202a4a7386350c7218bc2e28fe3155a2894106810b208e4444905821900ae5682085c029089e285c1579371292e) (ReplayFast.packedGroup 6 0xf44665832d01d9064ea25817b99ca336c5e880ed82f60c5a061cc07125a08b461e811b2bee030c9b69153152a4e1c4918cf90f221e6412d8ce501da1bf4166931b12ca2a2c10e95cd01ce14a4041879d0c0e336c62c83e9145e4352061ca95032608fc6b280c283272a5467283351996454c12d8cb9187a33e4127822d12464db44968bb11a9a57dc9c386fd0f320bb4ae682cd15160d44037852910a6336c28a887509064ef20bdcb27125a0d1cac18023195634343dc81fd1a0a336c3bc8cf9045226ac4a2825f1b2d008e7b08ccb068e2c9c49687470046341411f8a5303f614d482b844708720b74603817b074a096c157821d04360edc424823b02a105ee223834703aa0acc12e821b0492220a011c7471ec2560c6558b2700462ec40c985150a66336c67c802918f21de40bd825b16523392011c703131a3d8463c83470045064e7b09583068e2c9c4fd89f7033200a40c9942319710666381898c8327332c1c185770f562c9c9e68029118e232460383bd110e23cc5948ce5018a064c3ab86b915ae502c16482431621064e3bf872f08ba33fc20c8c8e81870cac7008ccb164e08fc68281ef002234340d08023062e0cb4655822d187a454c9c38b31049e096c1768c21018632e2011c0bd1c02332c0088d0d004632e41bc87312b0632ac15a823f1a0a1edc59381ef0332232c46388c910ea229c47981930c5a1d5c9768cf10d7a06dc0d18cdb00de148c0a78fa70352345a0dbcb2713f627dc28a853319b633e437687790dd60fbc0de863f0ce623520d1ccdb0a46105a0c9c23f032634120d0c32b033b38045864199847e34143d485b3032715cc678417f980e0e6c1c6817b9a1a27dc65c89fb066505de0018c7882e353fc39a8bda82c3542c50a4145807a0a74a934137800618ea097c7430cc504ae683824c82470ecc1d783b11a21036e300829f1ad1020e06d808320f2110c83a40db81b6048c7f2907b20fa416c0419079031641dc21b9074824741d4041844520f1020e83a86070106396c7f24121a986053a041c0831eb2530c83a40838106416c06dcdf920e9020e041860120f9020e01480db0066085c55e8a0d103220543f98893106e238483e868f00164b34a9c865d0cbe0bac20880830c7e07a41c1967511fe118424d411f925a177c2f4823481f71c7c07b800313aa154207bc0031b9103ae2928b6881a712345f740cb8e26293c03a400b81b61804ab292471032002c6d540c98f7a4fda063c64307ae08542e4964d102102de01480d92b6502a60148a0680db0fe4252406b958a0d3a031c23d0c4a0aba027ca1902dd011e0238f4d08163d22023c411081e40ea016c6790c35009e49183228043180450a874d19d5002606c8be0800718e400180210c6a396c1f294e7029e009c4968009121e1eec96b84430f1d00260018cad0012013c01094e70c6a0f940a7863904824fbc94d832b041a228402383c5005a25c2023c31707da2664450402782f61b62010c04f06ea002400186390d120084014820d1bbe47ec84990fb004e0f7c8fe40278c02592c40a88e10cbe1d1c96191df007a284c47c91f90a9247c2010c00308ea0dd41f0802101ea018c0018009005206640278cad0c6a18bc31c892d0d12011c34a849f14d623dc4c3811d151224540dc863d085e108c22885050b0e15340358027124609a443c8bff074a05b47d384b280d70be422f824b05fa1e32023c4530d2e1eec5394021808e1a54251847f000600240148cad009e00845598b8d020618e449683df00d6243c4ad87690ed615941b98c050b5e2324400885b180501ae1d5837f2365011e0108063000600240148199009e32b431a862f0c722ae422989f1144a113434b933b0f762e3c2ca8429142e10041e18a311ae90086031804f06ea18d43178639055e0f7c0239477089a368404f8020808f18e4001819906ea018c1ef804f26260024656862f093e01ac2028b39008e092c19f93870586436a035c49f0d2a11fc031837505660dcc6898003001200a40cc804f195a18d43178639125a1a2498983df080a011c125807f025204d454783b7074a1d1c4ad87270dc20cfc190894d00d62cec161404780063b6c24f8695055e0acc0048199195a18d43178639125a1a240238463067604ac09b84811496269421a8a3b0872256c5aa406380060dd40048199009e18d431786390d1233dc92480f501e203cc03680471bbe04dc1ef806303ae121c1e18447094101b6496804f0006066405a924901e603c407a801f008a1c740048cad0c6a18bc31c824b026a01b433c867b132d01b649680b50e3a0f7c03181d7132e248c16485fb054e05fc11581db22e646f48c0912f062a4722031c92d093e4a84512817f267617ec21583b4809f0dd46568003009e018c0cc810d021e2f640368af301030acc157839303523a6a031c04f002207cc1ba8009195a18bc0018639125a089c08b8119023604742038063049633540e085890996463416186d91239018e0f9817519aa01448008463129e40ccb0e8081143d013e0f9823f001232b431a80030c72539c72d83e5044e2b340d18597029e4fbc2b28593087a110c1b983b50656587c1c08176801318d40018639001211d402781f303c2539c1f288a8809f018c02787bb0006002423a863903c2289434b929f0c365152031c04f0f76))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc020804b049a18841228013046e080c02282af04b6093c087870b0082012c12682350006004c310823700da341c1f384390aca129422a847f0406011410b82af04b6043c1598245074a0efc15f824f06e601340e09311273a0ad40148031020607e434893030a8e16543d1851502aa14e411d821505ce204440a8869106e0b94130831704ca037406c8829196e2ebc5698d0884cb099436090592cfa4102132cbb527923422130c41310ee2334a488cee847708ec988927721ea4c5c01486291d5658647bf423b963e49dc06e80d9105233ba11ac003021e091411a823b1ac908d602280410096085c1268621009a0914009823704060abc15f80030382030c087823b046909160258003040601145ab820c84770134022893e846b0054b0b82210a7a0e7c1e1822bac5e47ba10bc0410096004c1268621046e080c022821704b60aba10bc0030d9e012c101804527e201040258003002609343108237009a085c59484a522a9085e020804b002609343108237042e0104025863704060934108810f25b908862528a7a842f080c022804b056508360098041009609343108237040601141068637055e084612f8904841b004c31082370406012c0268045002a51441578671057e083453d84a50b1a1ef4138420d8096080c02282b308d201045b780c328a2013400a8013041a085c3c4876508a210a49da936516b2084210bc011008201340228017002a256c4c381730796085c567900e842f0b0c63e8cf31306158406c85231f6d084676d947503c201b4005828505850836a0994d72a59082e37a86370a39080e0018c79005201347b0810f0d22503c3df81c90db21a849008cad281e3d84087804b0d221efc01481c9008a01346c483a90db2080c0cd820b094a11540619311069200542ca84390a72589c1cf80d104e640e4880920307c629d4408928910d249fc20f916084171b6402691ee84073d8434887bf0db200a40e480410682503c0229303139e3f6caf6905283ef00a439141f5963e0b6c67841e9a1ee00ec81741e59d323dcc0198ff883b7075c72141118f1a28a4078811083af18c449b41d5868231e20e6c725025e1c5c1d341c9972e2ffa0e0c605026d06ee1d684a5085a11f20dcc33125d106de305871083471c7c00194471b9103de38f80f70c3e18742a881cf16b1068630f96248333187c09b419395b22cac58b96190b7d05eeb3793470b2905c618e8187178501a63df839100d103f6328950d013e27641de400b80163e64a61918c81db415c6b2400ba31a552c01480fd21b6407c01992df234618048c6821901da20548cd88e10016162c2ee840d228e46648ca820b0ca2187c2fd81370bde11bc42a91a5015210f48d040fd9bf24632076c445088610dc1ac40e38c02464203cc079047a1884071802901fa181c09b870301da438486c84370886437c86b90dd0d9634f207ec23d21a601e401480ed8106039c51740e380f2007c121823d002e4ec4014808301da038c7c7847f158e10348c690d3230a53646a7964b2a7e462a071c0291f1e038c8698f8f1a9e4b5203cc01f0c4208dc121806700f203f4001801f2a9605ec0a440fd80f2007c0018621046e090c11e808301fa181c62c8171057e03e40bdc08318b2053c0fd94d9032505c64a282af0326504c0bd40fd8c4204dc10480fd0c42007c11b87f10486019c0a481cb059601ac0a740fd80f2007c0018621046e020c00b80670bc605c4377927518b229b407e86b1098a535c0c987c3294216ec162419394da01b4367918882e3178c0bf4079803e18143108237002e019c10481930fe219bc07b813702e22b0438d851700f2245453c41938c42181400b86a924ea03dc560417f8c4204da033c0670006046c08e817b805231e45fa8c0115de2fec7b0940f0dda0c5c56d8c04825b25442524067825a0904310823d03a20724121811b153e076408b8067041205ec16080f702fe053a0bdc12d0482188411e81d10392090c08d8a9f03b2181441786a70006145c31d412d8482188411e81d10392090c08d8a9f03b208240bd8637105e17c40968281048208f40e881c90486046c54f8117025a064c3cd412d8c42000c0bd8703131a090c1048241047a07440e4811b153e18dc096892b0a6a0b0434282af094a552c8c441938c42000c0bd8703131a090c1048241047a07440e4811b153e18dc096892b0e4a14d428a8f61023a0764a058663122a02ec0e482b300a20dcc2c28971297a3644221961b17162c92096c1d9105e17c47b08117025a2b5c3cd940b0502043c3cb417b839207641208621047a0744121811b153e045c0c9819902f6000c08e813716de181c63a900e8333090c11e8621055e04dc55d860700a1064e3108243047a04740338241025a064ca6b81370c0e18ca0c9c12d048207241218209016a140a0bfc2af14ae16e20bdd2fb07921e2c6db40ed807a240a061c5e90bc204da011c92d004634343dc80c319f208a44d5861f128a1b2449340c3980e008c686801117622c9c0f680c31956064c11080ed291e05ec42388450d0a2ca4428885d0bea093c65c8d4d02b25a141e340ed82fe332c0618cab180e03b4594825f065a0c5c0118d0d0c6e24120bfcc071ec23804a0794a9062e2ec4682851f02fd03b60618cab180e2c9c67280ed1a0a1de466d40ed99ca) (ReplayFast.packedGroup 6 0x90c303820902d2053c1178863006200bc07a82c3024e03642b04051812208b400186070c12178c2f0844700a24de4a0a40918006040415380710bc60c0404882430736111cace8637161a31f40408b290596129458894b105c6145404441018c121dc415984470c1201c412085e105660ab4a89822d2cde18dc303858f009e2914679917e80e30e5403896e118da05b2038c3950ee21824690804e80a301445f883052636558401285c1088e082a028c3951a762a42027c621000608f4104804f0c0e04dc0948a3f08920abc1088b0c809f013c0b4961708f2251402882a708821dc2028c169045a000c11e8469009e251412f831f0bc60c04b0b8479013e1a14683824104860824038805104661c540a7936f07b60402038c003047a0904121804f02d208b4b0b84790d0a251412f831f0c6e027c0688bf1041200c411980f5000608c4b1b900f159e049c2b08c7d00e22bb2105c9a7161101e60018078809f013c0b4c003048201e65f88b0c809f000c11e824302d2021c1a183c304822fc498886210b1e09e42349475009e04dc11b96e10ee20a5c15982ad1bb65c8c15f8213102e213442c80bb062e1eb4116824117e2090c13c87470f3608c403c870507820e2cacd8cc119620cbc2dd86690416161cb958cc6846f000ca3a823d04861d1c11d823705960a9c53d4237a8ea0ad40b482bf046d08ee11e8243048251d415a8aeb000608f40b48747046f120c8f6800722a908c609c80ee809f08f41218087078605a410482790e8e1c0c6cc86370e2e013c089869917c908162c68204843f24b446d8516840b290c50c41c59afe11420ddd313040106ce1a08a87029106a60149014834b014c9ae419da3b63794899402b80a6201449c821b00550666118944a819f13ec0674191964a2c5458d969515b1063e3038198831b014c0f98201128e01fc102417b8f720d1c29982291bae00444d586a90da6075c4208c992b764c4c0a7407580ea1c6c0e0416d8bea0be20b3c097013e11f20b2c143134a2a1a095c8950255058e029899282ab19a43d9888a82531ccc3df92f6821f511c0e0404b8096030a086c73d0e820d3a075c1590e620712013d15304ba009a02dc0410252016a06dc9b90c2648c2067c401080617acb7840b38aea15e468440b1a476488488a80db20950216075832680bb332c1bc8cb880a7017405e80cf00ba014c087810d03e602c40428c6705ed0216042810d021e000c219805d027e0672058c085019e07cc0ec805d134a0ac2042c0cf010a0174029810d021e12640f983cb05ee02c4a5493b10f1a02cc17c87f9147a08f415540cf834a06a40b140b38796151c52883c2810b014c0f9892d021a043c11f8003094a033c0f1805d0932087c52883cb023206ec342819c80bb014c001810d021e08fc0f9892d2a8a0174a7281a9010a129410f80cf14a212640d983bb00da2a7a042c1f3021e004402e810d29ca06a4001823f0166066c02993b10b1211340aa8167010a46bc0b2816c810b0434087808482cf08fc02e81a9068205ea0b2c00300ba02cc0d48053021a043c1b782570f26340466641558c9a192421880c30cc60d1c17b40b383520434a729545021e4ec4086810f051211344de8085813e09d202ed5450022014c08793b10006043411f81f3125a058c0d28cd50166078c405805d0866033c04284a51aca059406181552d22431a0b2c347064a2a7a0aad45102aa0724043416380a6043c9d88003021a08fc0f9892d08a6114425280cf085a24ba029c01103a6074449c816502c6063c0c6810f03e624b402982371106091c1a082b302d9014e496810f1222014c0e981d11272059c0c7818d032208fc0ba823b048a00a44be4245847e074c0e88939031a063c0b38175021e4ec40c8892d1222014c11d856904fa05940b1810d08a20ac423287731576249211dd0291f5200cc0148b71146a01ca11bc16702ca063c0c68191000608fc69b813f027a52a455086cf05e2521c11b8d91163214ccb0c8fde846f0de465c82e3162d08d60c488d2846700bc11789248457503c619422180060752100c1190771052e009814a83bb08040ee4217805252da08fc33b023d08361468b6a82831e440a08a2c84170c24381832b2cde260a101d1331a3a473a0aac6d90455049e7db8d311f7903ae9c386f92ac102065138cca8097192c32785a0808b114c6a184508063011419d8030808b01040258003021e00c4126822d0406011400a80810186153a040c203008a012c15782b3008209343108031003218dc040864b04c60ce410583a48103010402586370062080c022824d045a005400c8aa5052101360018b0c806300c4a07810f0406012c0208045002601341268621000608dc1068b5a809b04fc018940f021e080c0258045000624645ad8b0c806300c4101804b009a0114001824105660abc040944b04b60d0408782210749020609380c3040601340188003008a012c0408127065600544ec85c1170e207c589831d01d62c22093c347006102fe05f8f7a806301040258003046a1294022824d0c4201340aa84510852004c23f823704060abc12d810f056609141d283bf056a00a401882170466049c1724217802a004c020804b049a188411b8203008a085c157825b002e043c0b982bf049e0134385839f05e2027468b4155846a)) (q (ReplayFast.packedGroup 6 0xa47d98037042a205447088112512196c01f82db008500fe54d804f165500be8f690f70c0200a47d98037042a205c42c8003001200cc8d782ad1bb600bc8c4800d23de1d3c025827706920e1c1df8b0c805f18040148037042a2054470881710b220643f38009239e2ccc1e091e9034647bc3a783870692544c31e93d280130024a3a82b5239e00cc014821b043a08f412491330ff23ecc02a83f5104a20843f3882d005e0a9457182c70eea0b240ce81d3098d00be817930d09dd002687b82b5239e00a404b80092312090412591331f66015490f4009a1ee025c2f68009014651d48e7803300520cac01f8fb300ae22cc04f83c306862044944809301763ecc87b803700ae027c40c87e700e6038406b81a323de204441e8097005222cc195824d03fe0f544968ec70e3a00bc06681a501ce040c09c8a4701ea1f5c077917723ce036c15f86a3061a0bd48aa825302ba0d2c40781b107d61ffc0c18ba681270ad4019802904ba025404940cd805247bc87b908f11f2479c7d98037013e20643f3807301c2035c408883d0656025c001892d1d8e1c74017814901ce03fc0fc81fb0fae534ca3791771502055c2729591061a08d42d7403fa1ee025c15a892d006600a401f824322661fe430c80590e3a1a0c07b803d026a423a049d15511de476a021c03300520a9c8aa88ef23b600cc15391550052110421291ea801343dc0f4902f056a473c0148097042a204440c881d0fce0fd489982431f66015c0044033806608f487b91ed0c02024c8aa80430482090c7d9809f102a23840148003180e553c3a38b0f07a259ec06691eb0e9a15dc8f78b8d1e6a1b62066c04300062c3c0499155006608f487b824104863ecc04f88190fe600dc01480cd02ea4d1ca7881ab205d03360148003180e010c0198241161e0f44b3d823d21ee47b4300918904863ecc04f881511c2024c8aa954f0d162b0c7638b8d279a232c46388fd03f252a40cf8f6104f60aec28a81f723de1c140e1409380862524019862104860904001844d0126112c5878edd03f20d3204fcdbf012f18048f640438066090c7d98097239e015c120823d21ee2b0c02182cb039607644e481a5116a2bb481740438066090c7d98097239e015ca3a822d045e090411e90f70052000c6038209057e027c134826702ee07e4a54815f008614540d1854723da47bc0a98c010d16529c1838bf52d522ff204fc03304863ecc04b91cf00ae08f487b8241000608245618aed205e1b1cacf814f0bc207349ce4097812e07e40bb4097806608bc12182410412025c09481a1019a2b0c1658479013e057e1d68031029d04a604b8033045e090c120820903c60334a1e89cd00620522066d6170065025e019822f01a24d42019cac3005244cc01990f7021e0ad4a2582c9059a072c0ec80cd012e03dc006824b02a63ecc02a80370d0618649a891ce81ef512c15a892d21ee44cc8c4824d2be6473c1fa8823103a210c4088217211e00c407b875522ee262c8f3410f800633f2019c249021e00cc8f6410f9f6618248998ac322aa0b2415b932900522654817403384923ecc304823d048e2804817810f006650cc847410f889a252404f89bd06e60a3ca258a7b04a20dfa019c10301b200a40378033226646bc087824d1e9e0a8c3f18ac313921fbc16695371292476a087c0d9005244cc123893d21ed04063be841a817302e490440f781e6291c4d28ae2819724b40688833177102fe8f491ef09c6423a055c15f059101b6252844714a500b636881130a390036390810e800f3e3ca658083000e3e5403682790c0a03ec7a1800d17163e6c0be80ab0fea239c7ce868f0cbe1d1c016871f1d1e03da016c0071f2a02fc07d8f8f00da00342278f9d0d1e2e2c13c8f432996020c7cd817d01561fb4448892d001616ac205849b1f22115430f818f0e36393c065802d16c903eeaa58f8e817f3e3caa58f8f2996020c0038f9500da3d0c0068b8b1f3605f456f913d01f6002c1128980800f3e3c22184371f36001c7c9409d805202463478c0680db01b4038cdf91f1d01b63028ac3049a5b5431081d7026d001e2228f431f3a062c0034051886e3e3a006c00d1f1d01160018c06801b3e547ce868f00522e2c7a18607087a2e247c9808300722a1430080079bf23dba002c621026e090408086070c121d1c0288169056a0014153919121a6001c8a2400582d2182415782c10bc60404116822f0c6e090c00180510736181c2c78005001a18cc0228f8f2036286406c86ad159e2d4a006c3730a2a003450c806d0a1e51d453d400da0360c5c8c78ba5197e32940bc8bb6800b05a430482af0582090c30381e500e2178c080822d060218dc00180510bfa1d1c13c804f01221454036901b2322464c869918f1426172410a868d0d16176c3208811103220f43f9916d17ba1acc002800d05e502465dd800b2c2e127404e405182020e6c028804f0c6e0d6c679405182020e6c0288003045a2c32028c6210bc218240288129055e01c449d82430202181c2f1858f000618dc05f8090825353ec2e040bf8a2a0e6c157837304f201b405f87b5038902fe63e808108fe260c25284510f660b8c03d841908522e8c46388b1198e056c2b585431352480447c80be80db1d943af8a190b6e0e5c03640918c6e04041cd8c7d0c12014415780711276) (q (ReplayFast.packedGroup 6 0x2fd460286cf0dd2072414a407b82ee4d2412785150d221e1ca5483730f960f440148003180e0ea45778bf7180a01ec463884f27f6308c601409b8062014c1e5809b01e2018406d817282a708b429085f3277a0cac03780270499052e1168239067a009a09dc1eb03ce2bea092c187063a04940b8413596321244665412f9aca00be252802e8257530c004412989220152092c1ed15d10486163804c804f24b4013410d925a0592083c92d036503fe4968a86805724b401540fd925a05ea07bc92d021903d649681d681e724b40ed40ef925a295a076c92d02dd0386496879e81b724b44e640cd925a2962063c92d107d02fe49689c2817324b409d40b7925a0d3a030c92d00c102464968882811b24b44204077850e0e243d8406b8ee249540db8512805b24b43798af10a5e1814318802d0dba1aa40924057abe6092ca548003048600ca01ac06b1ee2015c01a8fa080d737e47d040579f42015c6fc8f7080b7000c68640579f423eac02b8f45041e3e9414f82b30006024202bcfab00523e943478601087e3e8c96188e71036539caee8458806b111422184371e8a3eac01a8fa8808f10f47c9403583163e8a019d44b1619008607a8162803324b402d4017aa960022007c0211ffa005c822802f1fd6006482584e3205e003c38194c3031e3d340238076801f41240178feb0032412c0108ffd142a20649958017208a138cabd80e92032003c40b88eb102221a41359043205e174c3a69047087a40fc1818b34804340bca618017048e00bc0a74019805e02dc7f54017834640bc00b8df91ff9005e825902f041e005c82194e71fd63244aa08a14802f40bc8258603041e07fca738feb1922412400c80330c22005c2729047087a40fc59780c6803340bca73904b1fd62854408881711d6006442687030e5206e480e4019a9863d349d8801329b240ec02b83d5107a005400c820f29ce32447f5860303fe4064074869d2bca41243e689170692411c21e903f0c8602340ee9013201600dc36a872511ee01aa00bc02f1fd6412c81793b1002e285401a88192656180c40b88eb2afa410c01084cd26aa40642f594c70e0600ca010c02f1fd6412c30184e9004225e480c4021805e3fac50a8811205e00d440c932b0c0655f4821904929863d349d8801329b240ec02b860711821f9c4348515166a14e405c903f087a10bc82389ad02c217e479886210bb6402c01081551e9d02e629c90492cd6003ca6940b7816e02e40d190448173040c28a800d029d02dea64902e806b00d4a618f4c8163162404a40ad8e62106a04fc667259d025e3de849d27c902560298ee281273e4422b8f9280c70d1c0318607299a0482031c4490a6637e49d894c329ce110c00989c9087a11dc0498003049a018c56140938a66110ca6194e713924ec4009843d08ee535c00b87250346181c38b8df90a6a14542248565125a198c535809300960f6412686210a3a24540978f61165e16540ba81f3016251e41a689c7201e0c6c01186c3190e02e41718106812751dc33140759d9231ea00fc01f00fa1e6c575814a80ab015400185f6804f086c10e822d004d01ce0f0853700150156656802917f6015434887bf1b12503c1a08e01071a28e4594824f0d9e1c2a02ac691281e36247b08055147235941a08e010f7e0e3418b87a3066a2e9466c807319be07ac65285b5118e1ba46688cdb17aa32ca039c52519a501560148bfa809f0a7c056404b88fe03b2021c6c128fd006600c85e724e900de303817e8067181c09b402fa9ce00260219189048200bc0048033128a44cc01f8fb300aa0ad40068153048e43dc6df8029006e1a0c2eb881511c247bc8f680b7205e0a9c9e991ae808700241958043047a04ac017803300962ca412e825f0d0a0344004803f1f660cac021823d21ee025c6df8811112e187c49684e900ea47bc0278d2d00e603cc07a80f122ee479ca6a84d5079647a2039c32b008600bc019804b16520974004804f1a5a039c11e90f70c3e24b4342825f00ea47bc014908f11f228bc8f383db017d013e004802f00660cac021823d007e00c45ef404b80120cacb0b804380660024017803f0c3e0934a2587f91246573410d83b7128a04dc15282a314f646bc1288a4c807f356caf9402f809a00cc01f80030096090c6c4838d06560024017812b1af244cc87b8029012e084c40b884d077e0cbc7b0830b16de010a025c02f21ee00fc01480970426205c42683bf0656002412694ff06120cba01fc00323120d04586402f847a44cc019800304923ecc5868d8905520a8c817915501b23142004c003001200bc1a09188805f0cac019802f005252a43488f61071a1e2412490f704862dbc04b913325460c04109917710220c2c40e8202805f00cc001802f047a091c899918900120efc01f8823109a52a47b0832f071a2dbc184830b00870c048bb403f800600bc0198009047a44cc7d991cf13de45541518d8880130024586402f80060024019802f0146113407e82ae805f47b487b860100523ecc01b8215102a238440c87e710222074944881b03fe000c8e78057001200cc763902f005e0a9c8aa864513de44cc59991e9034647bc01f87490e9a1d2c02182b900963d8402786bd1611013e1ea880d0c2a023c46385ad20ae207a025d61903e900fe8f791ed00660a9c8aa86450c02) (ReplayFast.packedGroup 6 0x239443488c118fe53b422a80930a763e5c067800b0b5613842c0860f1e85011e0178f9b1f3a00d43a980491f26001c7cf85ff00d6018402380831f0a139412c828b12a634e47c48539166a3e5a035cf8f1f3a01247c9802f1f3600d47b7814500c7539c04140479f1e001c03080830216011a030c049005e11fc0d3844e80930124041805fa9ce3e3a024cf8f000e10fc023c0351f3e3e740178f9b08fe3d0c1508b8b0cd900be7c7844900e23dbc7a18f8f1f3a0954023402d800e3e7a00bc53127ed003e0168049001e2e8c58c8017014e2fe40518003161a2d6c124802f197e330c2938519062e3314020c347282500b6024800f008211545d18b19002e029c5fc80a300062c345ad824901b200bc6658ccf198615e4245805f02960224123802c80bf1b64b0c9689116d003e65f8003001e01245d18b19002e029c5fc8cbf00c60c5c02080031996018466185270146122c0e7858d08a21064582888901b221d420a83e72961005e65f8b190006005c02f858d00c60c5c064853100c231e202fc0410006332c58c80491746079c65f8ccf0f4e005c33480c508aa07ec0358a530f86271429a83470b06328c0dd805f198e2684397815b0452139c662406b8006332c58c8cbf199e0b845fc809700d6005c66183170db2586429380610a6249042239052812f32fc00b8cc31632000c66580410916527c66782e117f2415c18b86d92c32149c0308531246901ae65f8017198601245d18b19000615bc2bc8cc7199e1ed41f8806313a9018658c8041018a000c6658cbf198a4efc44488fd10ea122c22a85210112054c58640418006010409a8cbe808333040208003197e35540074041998201841958cbf009a0344001806b198a025ca3a83ff001e504c02089b4812f32fc001849d001d01ae65f804d000613a41b4800e80c3330465f8003001e000c65f804917460c5c04b8ccf1346330c58685790a4e5864a2582412339012611f802f997e005e001800f9996332405b8a5d104e2c6463c8b0d01c216d406088cb118e036447e88871162003c1f389452b4a096c6608cb1152a512c05f8ca3174619f46678063062e1ba438486b90009003e66480e1018201bc06b8cc5023a003c5d1802f0349003e58c8cc918f22c3407080c114ba03640248c09094a005c007404999962c646648b0d01c2030406b8cc5045204742f680b714ba209c2da88c91002231c458888701b232c433e8ccf019633042528b05001e1064004804900d6331c03085b080d73324acb8373089201aa065c0cb1991035e58c8cc918f22c3407080c1016e297441385b5118e22c406b8ccb1baa330454a8c09017e51d46518123174604b408a96ed198d03862918cc2817f00445868c79289608bc60480d1033200bc05f81ad080e04b44c89726819751d4795812d0832331c2b58d9e8183332405b8a5d104e16d44658875082d02de58c87af0f520c5c0318cce811b04e45474063868e018c29a806480c70234037800d0f721cac0018e430ed22b5c4ab801100c6053c588931318821bc43b68110811b00343dc8e430ed2038403185650e561bbc37a895703fa256c00186cf0992000c0468cf105c6330a046c011024a000c0258373001a1d1c48e81271676040c124878d167202dc060863d27aa03940788523175d01960148065001a03b4046804b0ebe198a046c00d2b3a18e4367801b161a1a140888063001101960088bfb180a2bbc24780650c7231e2032cb8d03d6012c00687b907222fdc4ad8c0317fe243407e8c0080973664006c04b001a4ecc07a400d811a032c36886d30e260194089875d001a1ee403c8b00811b1c4c079806480971b4436980ef011a081c025810d20ae04ba086c6d10da603bc103808d0221012e0d186d10da603bc103808d00960434088c58d09490436095892a81e7006c56140f1965a2e7c5d58bad175e0a0c2d740ef8eb6145a070c1c703a2074c0a6896f2665032e36886d3040e087a050c7990141021e294808681872a0459240ad86fa02b2055c1310219025e2c68096800f00340034023868e008a044c089163102863c4814080d30e6c034409586fa077a043c20101c1017e3c980f28083010408840338c02086405093d4805f00cc00181f300a60d1c12582470482089c99c93ef022e0464017812101de2c3402f9319147900ce0088033068e021c303818f00065c5c11f80530156025405e8176812b030c0f98053035e0dec04a844f2d0639ea055c4a5088a10dc1bd847c810f00cc1a38133000608fc0f98241048e030c04384a50442512ca2f80bd06cd021e055845280670d1c001823f010e1b3c019408780060c5ca4386c1201d00ce1a386d9028e04cc28a8003065607cc07880cb032a11242238087048200cc33040f18aca0dcc0d5819701e2150497c85ad1196232447e88f30e1a35646ae933d0e5e16246a840f1847e207c0688b25094a22da065c00318ce00ba055c0bd00f7000c017c1d5000633f4017817700f60f440fc8003158607440ec8117023a0b2c1668243029e00c417b859102ce04ba017c07b02ee07e41e88003005219dc0a88031048601f4065819b005d01ee0bb86910f0e1f2ca548ac300f6043c05582cb0486074c0ec89c9034a00c41d4958706e101ee0bb83d1005252a403d838f171a04ec1778f610f9614540148003062e)))) (q (q (ReplayFast.packedGroup 6 0x15d400381eb00460004b2b88cb11fa05d43d98035001e07e4057832b079100d6184802300020cb417181908067008c595802b85b63182011c0730046003c0148045000e00ac02d8033008e00fc1c6839900b206a40304033804600b66c4800e8057008c007802922c60112011c029008a0efc00e804d0046016c00b802b065602048a9811b045a57dc462825f010a22343cc86050142089c102937880570efc011805b002200a4022801700c6007418b80072c0e015200bc395002d008e1df8029008a00ac030802306e6005c02e402b877e013400e8047007e00a4003808b202a0cac0408059005e454a011c3bf009a0074003805303e6008c60f832b010251e454a803b0255008e2b9806c803b00a41df80230099005e0178014801300344ad4007803a01c4024800706562fc4684802b175e005c0048ce3164a3d84a548317071a32dc16d8c5b1652093c9f5884f121202b4677402b8ec2001a00bcb2503ce45a45d74009964a03140248669000e0cac0048cb71c022ebc5f88d0906ba1e9c00b8ca9066a00d200bc73102b20ec400b8311061e06d41aa40178e620ec40c0801710ae0c34a4e400998be00d2003c007068201c2003c0711ec201c40148c051c022ebc02483170f5a2c940f38009000e33bc01487cb2952301468480b3071a586465b80d9012900260378008804b3d8400fc2e3001d00760148c04802f079c075400180f21eb40948073000a2cac00b8b211636000cad58b230002148437387032c3215b425481bf295d005e0398531025201cc0028b2b08fe2c7c3d682250b9a2b6462185792c862c2c2c1878916464cec0ad84a70d1e26ea002c58d0009005601982b0800b001402587bd0ee24ecc4e040058f7a4fdc0d1949f000a1274a0781cf0f7a4fdc00b87692b3a1ed400e845113ce15646bf8015004a02641e589b3003e01a200ec23f0f7a073c002949f093a1da4ace940f27ee005c16f801d01760b24016801f00d9001611f802b01da001400e402b801a01aa00fc7690ca6269a00ec7bd0455006612182410032001c06c8067005208f431081c1006e08bc0288aef003e0abc002824f057e096c58b802b16b62b641e8807516490066014823d045a08bc120801d003e037c06a80dd00f60c5c02a862103820abc1598005049e0afc12d837300b6271c6578cbd07a238040fc83b31a122ed400c80d302b25b94469830d0311007e31081c115de0014595401d805208f411682410e8e00745778c7d055e0f447008c5f049e01cc005401d81b201ec11e8243006e3dcc1168077047a090c157825b0602188409b80372cda0c5c7c582790d821c1c6418fb7003e3d72009c013003a01f404840198a2a25ec980801912d1024e01c805a8007000ca80408d800633c202ec00300b9020600180808113000c66640238006008a041c003025901e6001898c80ef000c5b7407380061b3a038c003018501b6001900e80d7000c4ea406980062c22031c0032e4501860018bb080bf000c6554059800632e202bc00319c901460018b26809f000c67c404980063412023c00313ed00fe00189fa807b000c67f403380660ab201dc003094900c6001803080730b8c5954035800611b45924033848e000c12482a91b12069c4e48b0d054a0d4a018cc6116560b6c686402f80060ef200fc13f0062007c15f809a805b014c046400b96562c9456c82fb162d0026003802d006a00f400190d301c601ec01780b501fe039c005813d0346020ca698a6d088e1b3c004400b816a03fc02a8243225201f403f9191001600cc0048d6b123e45141538056806702f4252843b088e512c8c7803300f2088a019c0c7019a130c07b8072805f015412190d301c6464403d827920360acc15795651022205443488e1005e002c01c84a52ad2512c8c38b4f2a1a10e42148393006500e68c880091bd61a3c5c0852319e100be03d827921a6038c80d956510324cac01d82af056601f48c8813d0346050c0558083232600e407388f9020a00bc8c58175231e03e4027841d161a461c2338069127d00f601a802d000e00f4001803f00121274af9918500f6434c0d1824303f626dc89480590c32268c24e81a303f609e425d806d0872406c8c880e3230e00ec3218a21081100fe001847f007a068c4479057134500f61e88003161a00e68698d4f048644a403d8279056a00fcb319184806b092400340338446463a017c74d006500b6a6180079f3a00bc7ca8f8f008e00b401e8f930092020c01c80071ede00bc7ca8f8f0bfe278c01a84431f362ddc0be820d12523e12024cf8f000e55bc7b74007800e083c7cf80fb1e8600ec024802f1f2a3e3c221843716ee53e47c94049805e3e547c7844506d5011e2228f42807b00bc0288f94805f01240238f9d005e3dbc1518003013900be003803d1e86017c0178f9f16ee3e6c7ce808300671394019403d9f1e00bc0038f9f16ee3e74024804717a610fc0418f93007a00a4a7c40499f1e018c00380491ede00f47ce86011f0a00bc7cf8b7700ed01267ce8f8508fe012404181a71e862e2c347827f047a3e02024c02f00922ddc0164049805e3e6c7c78f9d00923e4c03088e50fe601ac21f8f4280d705f401c955a80c301840164049808e00bc23f8419009201847cf9559089d01867ce802f01523e6a024c419008e00bc7cd8f8f11ba) (q (ReplayFast.packedGroup 5 0x961718ad88023008c00780110071006e0038573001200a45c6801118150066570873900222eb2006c32905e1002e15a804d001200a40058aef22d22b62005c2db0045002600c831700123d8415a804c8013001c0f58023000215d4b2b88d310ca0024006800f0116219c17181770066024a004c32b004600040ba8029004a0024006801715de006c1d2800b049e005200dc019062e560c58a802915de096c6048b1d00362514114401b800e07ac01180010aea595c46588a71642212c02a4017801e0b8c011400d80322572004c019062e001c0f58023000215d4b2b88c7116200a402587b900ca00340048957002e006c1c88c031802242c5fb4017800e07ac01180010aea595c46388b1001e0b8c0bb801716462c844858b16804b008c5818019004a0c5a00cc037006a0cac00c80070a4a05d4011800100622c54015800f009a0f041169153270e093c01782ed2dca2c5a015c0070a4a1c0c5f8802b032500c601b80350656006400381eb004600042ba9657119223cc17182db001e2fc401d8031015a00ac627403b866a317c65780ad194100de00c802917ea00dc0bb40358032008c014803515de2fd4171800f006f0cd40874035806a00dc00c80070a4a07ac01180010aea595c46488f3119623f41a08d890d220dcc0808caf26da00c201bd163006b001c0f58023000215d4b2b88d310ca003c01a973105c600ca01ac0230002001c045809280331ba4003852503d6008c00085752cae232440088c71162232c47e88a70f6600d401b8019015e0a5419586c117e252a459581f90d220dcc1c682db197a31840ac86df030a040c26e808712c630fc67d8d03023a020c0a48107007611ac0b589b0806f001c0f58023000215d4b2b88cb11fa149401a86e90e06001c01187b3000200a4057829506561f2c0e4401980f600d48b1801900570e346c440198e0600ac01a86e90766001c292857502ea008c3d980010052064c16d803718c232f467481590cd203140aa8d8906824ab4b9587d906e65b94524830d0626028c00c912a806f14940f58042806b001c292870303d6008c00085752cae234c43288cb11fa003c1ab894305c605dc3578033802e0ddc58b402b8dd205d40198035001e00dc00381eb007e4f2c087838d0736001c2928703004605d40c9802b000e14940f580230002010e3608294807f001c2928023000200a4601839b052a1b046814033800e07ac01180010aea595c46488f3006e0dcc021800703d6008c00085752cae234c432803706e6250c00788c91002056c0c286e90a4a231c458803308f210642a184dd052900ce01480330736022201bc0070a4a) (ReplayFast.packedGroup 4 0x2c6579163002d002e006802300f6002c5cf9169003d002e03d800700464c7400689d7119223cc40088c7056a07bc3d9800105c6003c62f8f611b12328418b83730e62002c6c3875905f64bb437286e3259d0036011800d003d004698e88c911e62004463884f03de1ecc6c38759097e0beca4e80a501d20424aeb400b909e1ecc6c38731293a1d640de837d0015003603d8c5f000e008c98e88c911e6200446382b503de45a48b18f611b120c5c1b986e9109e002400380230f66000467a89e9175232d46c38731293a1d640de800b85f61afc99e869d013d0026014800b15de00245c68023000e00341b982e3001e0e7479a838f18160724a2b8bf6801b00b4011802900160b8c577400b8032163c00d8b2b00162c0c006800700460004008800f03e2595c46488f3118e213c1d787b3002a0dcc1c98c1f162e18b4398868b011e02f401292f101622c8a012c6e106560bb41878ce716290056005801b160600642c78b2b001a001c01180010022003c00a825b162e0de460f832b017a063200dc0230022007a00cc0090022003c01280228023002c0048023000e45a456c8b9903de317c5d08f6122c60c5c5da96f30e624dcc1b994a906560cdcb85400d8012001c2b285730ace006c0088019001a2ed2008c0070ae60024011800f0022))) (q (ReplayFast.packedGroup 3 0x26d2004c001000e294c2c180070002271458a86ed163e08fc56c96b1001e0ebc028800516561e9c5918d5511d219a458e40078002503c0bb800f062e00040028b2b000e2b6458f86d900120cec58a8a9d0a4e2c6a004c317000200145959619001e00040028c4315b201445958b1b0a4e2a7416c8b1516062a5461e802722a62d6c58e89f316420a9c1f491c0800f08fc000c009163e002c026802305b601ec005800122c63182000c07b22d236241c6800b000e0024011800105b62e6462785770021002e00b807b001645a42b2807b0012001c5d4856b0aee33b467a873915c1002e0058023066a007a005c07b001a) (q (ReplayFast.packedGroup 2 0x16c11f80610706002408f800b009e1484006800300ae10041f480050db20234b0c85790a8a4852006c001047e0184002805b2b5600f4573808c80170cec0fd8531255e504c3e08aa9002602e403f80db07750026000800500b608fc030831700be34cc0464007800e0d1c003800100122c840208dd70042) (ReplayFast.packedGroup 0 0x4001940f001d000e00382e3003a0c5c02a8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36728 : (runProg 6 (evenMask 217) (s36728,get4 s36728 0) p36728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z6912,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4414 u26 26) u90 90),(R Z7765 u34 34),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),(R (R Z5334 u26 26) u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2548 49),Z5995,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z194,Z3666,(R Z7118 u34 34),Z194⟩,⟨(R u24 Z1080 24),Z4628,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2035,(R (R Z5466 u100 100) u106 106),Z2035,Z2035⟩,⟨(R u127 Z2849 127),Z6250,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z3863,(R Z7256 u34 34),Z455⟩,⟨(R Z1283 u90 90),(R Z4798 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2223,(R (R Z5579 u26 26) u90 90),Z2223,Z2223⟩,⟨Z3068,Z6611,Z3068,Z3068⟩⟩,⟨⟨Z691,Z4172,Z7638,Z691⟩,⟨Z1515,(R Z4898 u72 72),Z1515,Z1515⟩,⟨(R Z2374 u38 38),(R Z5782 u100 100),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3239 63),Z6767,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R Z6980 u118 118),(R u65 Z26 65)⟩,⟨Z917,Z4458,Z7802,Z917⟩,⟨(R Z1893 u38 38),Z5371,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6062 u34 34),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨Z244,Z3710,Z7148,Z244⟩,⟨Z1096,(R Z4662 u106 106),Z1096,Z1096⟩,⟨Z2064,(R (R Z5509 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u49 Z2930 49),Z6423,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3951,(R Z7288 u118 118),(R u79 Z551 79)⟩,⟨Z1388,(R (R (R Z4820 u26 26) u72 72) u90 90),Z1388,Z1388⟩,⟨Z2250,Z5643,Z2250,Z2250⟩,⟨(R u116 Z3112 116),Z6659,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z712,(R Z4288 u106 106),Z7678,Z712⟩,⟨(R Z1547 u90 90),(R (R Z5103 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5831,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6829 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,Z7015,(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4502,Z7845,(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1959 102),Z5408,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2705 49),Z6124,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z300,Z3747,Z7190,Z300⟩,⟨Z1168,Z4706,Z1168,Z1168⟩,⟨Z2121,(R (R Z5534 u26 26) u90 90),Z2121,Z2121⟩,⟨Z2977,(R Z6538 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z608 76),(R Z4018 u72 72),(R Z7393 u118 118),(R u76 Z608 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z4851 u72 72),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2312,Z5730,Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6714,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4328,Z7704,(R u15 Z734 15)⟩,⟨(R u24 Z1617 24),Z5143,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2497,Z5853,Z2497,Z2497⟩,⟨(R u127 Z3295 127),Z6859,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7046,(R u65 Z118 65)⟩,⟨Z1057,(R Z4560 u100 100),Z1057,Z1057⟩,⟨Z2003,(R (R Z5430 u26 26) u90 90),Z2003,Z2003⟩,⟨(R Z2778 u38 38),(R Z6194 u34 34),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u24 Z370 24),Z3813,Z7237,(R u24 Z370 24)⟩,⟨(R u24 Z1198 24),(R Z4760 u72 72),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2149,(R (R Z5560 u26 26) u90 90),Z2149,Z2149⟩,⟨Z3018,(R Z6556 u34 34),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),Z4132,Z7467,(R u79 Z645 79)⟩,⟨Z1482,(R Z4878 u72 72),Z1482,Z1482⟩,⟨Z2345,(R Z5763 u100 100),Z2345,Z2345⟩,⟨Z3215,Z6740,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4381 u26 26) u90 90) u100 100),(R Z7744 u34 34),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5189,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z5895,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z6883 u118 118),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3460,Z6924,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4420 u26 26) u90 90),Z7776,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R (R Z5338 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6008,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3683,Z7124,(R u1 Z206 1)⟩,⟨Z1084,Z4636,Z1084,Z1084⟩,⟨Z2039,Z5486,Z2039,Z2039⟩,⟨Z2859,Z6278,Z2859,Z2859⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3873,Z7265,(R (R Z483 u12 12) u26 26)⟩,⟨Z1341,(R (R Z4806 u72 72) u106 106),Z1341,Z1341⟩,⟨Z2235,(R (R Z5583 u26 26) u90 90),Z2235,Z2235⟩,⟨(R Z3092 u52 52),Z6627,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z696,Z4186,(R Z7645 u34 34),Z696⟩,⟨(R Z1525 u26 26),(R Z4902 u72 72),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u102 Z2383 102),(R Z5817 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3249 127),Z6806,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z6988,(R u65 Z30 65)⟩,⟨(R Z940 u20 20),Z4470,(R Z7813 u118 118),(R Z940 u20 20)⟩,⟨(R u102 Z1899 102),(R Z5376 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2635 113),Z6071,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3721,Z7153,(R Z270 u38 38)⟩,⟨Z1119,Z4676,Z1119,Z1119⟩,⟨Z2084,(R (R Z5517 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R Z6456 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z3988 u72 72),(R Z7333 u34 34),(R u76 Z593 76)⟩,⟨Z1393,(R (R (R Z4824 u26 26) u72 72) u90 90),Z1393,Z1393⟩,⟨Z2259,Z5683,Z2259,Z2259⟩,⟨(R u116 Z3117 116),Z6676,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z716,Z4296,Z7684,Z716⟩,⟨(R Z1551 u90 90),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2454,(R Z5838 u106 106),Z2454,Z2454⟩,⟨(R u63 Z3267 63),Z6835,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7020 u118 118),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4516 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u102 Z1968 102),Z5414,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2738 113),Z6139,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7197,(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),Z4716,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5538 u26 26) u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2988 u26 26),(R Z6542 u34 34),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4026 u72 72),(R Z7432 u118 118),(R u76 Z612 76)⟩,⟨Z1447,(R Z4855 u72 72),Z1447,Z1447⟩,⟨Z2326,(R Z5737 u106 106),Z2326,Z2326⟩,⟨Z3182,Z6722,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),Z4348,Z7718,(R u79 Z743 79)⟩,⟨(R Z1653 u88 88),(R (R Z5150 u100 100) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2503,Z5857,Z2503,Z2503⟩,⟨(R u127 Z3299 127),Z6864,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7052,(R u65 Z129 65)⟩,⟨Z1064,(R Z4568 u100 100),Z1064,Z1064⟩,⟨Z2009,(R Z5436 u106 106),Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z6203,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3821,Z7241,(R u1 Z414 1)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z4764 u72 72),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2189,(R (R Z5565 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6566 u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4142,(R Z7481 u118 118),(R u79 Z656 79)⟩,⟨Z1494,(R Z4882 u72 72),Z1494,Z1494⟩,⟨Z2351,(R (R Z5768 u100 100) u106 106),Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z6746 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4395 u26 26) u90 90) u106 106),(R Z7749 u34 34),(R u15 Z761 15)⟩,⟨Z1770,Z5316,Z1770,Z1770⟩,⟨(R u113 Z2530 113),Z5931,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R Z6891 u34 34),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z6936 u34 34),(R u1 Z18 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4432 u100 100),Z7783,(R (R Z885 u20 20) u26 26)⟩,⟨Z1836,Z5344,Z1836,Z1836⟩,⟨Z2594,Z6016,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3690,(R Z7131 u34 34),(R u65 Z225 65)⟩,⟨(R u24 Z1088 24),Z4648,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2049,Z5496,Z2049,Z2049⟩,⟨(R Z2880 u52 52),(R Z6310 u34 34),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3878,Z7274,(R (R Z510 u90 90) u106 106)⟩,⟨Z1351,(R Z4811 u72 72),Z1351,Z1351⟩,⟨Z2240,Z5587,Z2240,Z2240⟩,⟨(R Z3097 u52 52),Z6636,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z704,Z4264,(R (R Z7650 u34 34) u118 118),Z704⟩,⟨Z1530,(R Z5081 u106 106),Z1530,Z1530⟩,⟨Z2390,(R Z5821 u106 106),Z2390,Z2390⟩,⟨(R u127 Z3253 127),Z6820,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3524,(R Z6995 u34 34),Z35⟩,⟨(R u84 Z950 84),Z4484,Z7822,(R u84 Z950 84)⟩,⟨(R u102 Z1907 102),(R Z5381 u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6087,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩⟩,⟨⟨Z281,Z3733,Z7163,Z281⟩,⟨(R (R Z1126 u88 88) u118 118),Z4688,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2093,(R (R Z5521 u26 26) u90 90),Z2093,Z2093⟩,⟨(R u113 Z2955 113),(R Z6495 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z600 76),(R Z3998 u72 72),(R Z7351 u118 118),(R u76 Z600 76)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R Z4828 u72 72) u100 100),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u76 Z2275 76),(R Z5709 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3128 63),Z6687,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z720,Z4304,(R Z7691 u34 34),Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5112 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,(R Z5844 u106 106),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R Z6840 u34 34),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z87,Z3591,(R Z7029 u118 118),Z87⟩,⟨Z1025,Z4532,Z1025,Z1025⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5420 u26 26) u90 90),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2745 113),Z6152,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,Z7227,(R u79 Z346 79)⟩,⟨(R u24 Z1184 24),Z4724,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2135,(R (R (R Z5543 u26 26) u90 90) u100 100),Z2135,Z2135⟩,⟨Z2992,(R Z6547 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z616 76),(R Z4034 u72 72),(R Z7444 u34 34),(R u76 Z616 76)⟩,⟨Z1468,(R (R Z4860 u72 72) u100 100),Z1468,Z1468⟩,⟨Z2330,Z5745,Z2330,Z2330⟩,⟨Z3196,Z6727,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),Z4360,(R Z7735 u34 34),(R u79 Z747 79)⟩,⟨(R Z1657 u88 88),(R Z5173 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2510 49),Z5864,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z6869,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z148,Z3649,Z7067,Z148⟩,⟨Z1071,(R Z4576 u100 100),Z1071,Z1071⟩,⟨Z2016,(R Z5454 u100 100),Z2016,Z2016⟩,⟨(R u63 Z2826 63),Z6216,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z7247,(R u65 Z437 65)⟩,⟨(R Z1256 u26 26),(R Z4786 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2198,(R (R (R Z5569 u26 26) u90 90) u106 106),Z2198,Z2198⟩,⟨(R u127 Z3049 127),Z6575,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4152 u100 100),Z7581,(R u79 Z660 79)⟩,⟨Z1499,(R (R Z4887 u72 72) u106 106),Z1499,Z1499⟩,⟨Z2358,(R (R Z5772 u100 100) u106 106),Z2358,Z2358⟩,⟨(R Z3228 u118 118),Z6753,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4404 u26 26) u90 90),(R Z7754 u34 34),(R u15 Z768 15)⟩,⟨Z1774,Z5325,Z1774,Z1774⟩,⟨(R u113 Z2534 113),Z5956,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,Z6900,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z6964,(R u65 Z22 65)⟩,⟨(R Z889 u26 26),(R Z4444 u106 106),Z7793,(R Z889 u26 26)⟩,⟨Z1871,Z5365,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6028,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R Z7136 u34 34),(R u65 Z233 65)⟩,⟨(R u24 Z1092 24),(R Z4656 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2053 u38 38),Z5504,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2912,Z6346,Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3882,Z7282,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R (R (R Z4815 u26 26) u72 72) u90 90),Z1363,Z1363⟩,⟨Z2244,Z5628,Z2244,Z2244⟩,⟨(R u116 Z3106 116),(R Z6647 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z708,(R Z4276 u100 100),Z7662,Z708⟩,⟨Z1540,(R (R Z5088 u26 26) u90 90),Z1540,Z1540⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5826,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z6824,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R Z7000 u34 34),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z4492,Z7829,(R u84 Z998 84)⟩,⟨(R u102 Z1952 102),(R Z5401 u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6098,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3742,Z7169,(R u102 Z291 102)⟩,⟨(R u24 Z1133 24),Z4696,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2105,(R (R Z5529 u26 26) u90 90),Z2105,Z2105⟩,⟨Z2965,Z6530,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z604 76),(R Z4006 u72 72),(R Z7361 u34 34),(R u76 Z604 76)⟩,⟨Z1427,(R Z4834 u72 72),Z1427,Z1427⟩,⟨Z2295,(R Z5714 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6699,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4315 u26 26) u90 90),(R Z7696 u34 34),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5131 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2492,(R Z5849 u106 106),Z2492,Z2492⟩,⟨(R u127 Z3291 127),(R Z6844 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3602,(R Z7036 u118 118),(R u1 Z104 1)⟩,⟨Z1048,Z4542,Z1048,Z1048⟩,⟨Z1980,(R (R Z5425 u26 26) u90 90),Z1980,Z1980⟩,⟨(R Z2774 u38 38),Z6166,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z365 24),Z3771,Z7231,(R u24 Z365 24)⟩,⟨(R u24 Z1191 24),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2142,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2142,Z2142⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6552 u34 34),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4044 u72 72),(R Z7448 u34 34),(R u15 Z621 15)⟩,⟨Z1478,(R (R Z4865 u72 72) u100 100),Z1478,Z1478⟩,⟨Z2341,Z5750,Z2341,Z2341⟩,⟨Z3201,Z6736,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4372 u26 26) u90 90),(R Z7740 u34 34),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),Z5869,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z6876 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3658,Z7111,(R (R Z166 u12 12) u20 20)⟩,⟨Z1076,(R Z4588 u100 100),Z1076,Z1076⟩,⟨Z2027,Z5461,Z2027,Z2027⟩,⟨(R u127 Z2840 127),Z6231,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R Z7251 u34 34),(R u65 Z447 65)⟩,⟨Z1274,(R Z4791 u72 72),Z1274,Z1274⟩,⟨Z2214,(R (R Z5574 u26 26) u90 90),Z2214,Z2214⟩,⟨(R u127 Z3057 127),Z6588,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z686,(R Z4164 u106 106),(R Z7591 u34 34),Z686⟩,⟨Z1504,(R Z4891 u72 72),Z1504,Z1504⟩,⟨Z2367,(R Z5777 u100 100),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z6757,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4410 u26 26) u90 90),(R Z7759 u34 34),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1788,(R (R Z5329 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u113 Z2538 113),Z5966,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R Z6907 u34 34),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z6913,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4415 u26 26) u90 90),(R (R Z7768 u34 34) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R (R Z5335 u26 26) u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2550 49),Z5996,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3668,Z7120,(R u1 Z195 1)⟩,⟨Z1081,Z4630,Z1081,Z1081⟩,⟨Z2036,(R Z5469 u100 100),Z2036,Z2036⟩,⟨(R u127 Z2850 127),(R Z6254 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z3864,Z7261,Z459⟩,⟨(R Z1285 u90 90),(R (R (R Z4799 u26 26) u72 72) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2224,(R (R Z5580 u26 26) u90 90),Z2224,Z2224⟩,⟨Z3071,Z6615,Z3071,Z3071⟩⟩,⟨⟨Z692,Z4176,(R Z7641 u118 118),Z692⟩,⟨Z1516,(R Z4899 u72 72),Z1516,Z1516⟩,⟨(R u102 Z2376 102),(R Z5783 u100 100),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3242 63),Z6768,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R Z6982 u34 34),(R u65 Z27 65)⟩,⟨Z935,Z4460,Z7804,Z935⟩,⟨(R Z1894 u38 38),Z5372,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6063 u34 34),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z247,Z3716,(R Z7150 u118 118),Z247⟩,⟨Z1107,(R Z4664 u106 106),Z1107,Z1107⟩,⟨(R u102 Z2070 102),(R (R Z5510 u26 26) u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2932 49),Z6436,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3955,Z7289,(R u79 Z555 79)⟩,⟨Z1389,(R (R (R Z4821 u26 26) u72 72) u90 90),Z1389,Z1389⟩,⟨Z2253,(R Z5656 u106 106),Z2253,Z2253⟩,⟨Z3113,Z6660,Z3113,Z3113⟩⟩,⟨⟨Z713,Z4290,(R Z7680 u118 118),Z713⟩,⟨(R Z1548 u90 90),(R (R Z5104 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5832,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6831,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,Z7016,(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4504,(R Z7848 u118 118),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1961 102),Z5411,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2706 49),(R Z6130 u34 34),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3749,Z7191,(R u15 Z308 15)⟩,⟨Z1171,Z4708,Z1171,Z1171⟩,⟨Z2122,(R (R (R Z5535 u26 26) u90 90) u106 106),Z2122,Z2122⟩,⟨Z2982,(R Z6539 u34 34),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z609 76),(R Z4020 u72 72),(R Z7397 u118 118),(R u76 Z609 76)⟩,⟨(R u84 Z1438 84),(R (R Z4852 u72 72) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2317,(R Z5734 u106 106),Z2317,Z2317⟩,⟨(R u127 Z3165 127),Z6719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4332 u100 100),Z7713,(R u15 Z737 15)⟩,⟨(R u24 Z1623 24),Z5144,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2498,Z5854,Z2498,Z2498⟩,⟨(R u127 Z3296 127),(R Z6861 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7047,(R u65 Z126 65)⟩,⟨Z1058,(R (R Z4561 u100 100) u106 106),Z1058,Z1058⟩,⟨Z2004,Z5431,Z2004,Z2004⟩,⟨(R Z2779 u38 38),(R Z6195 u34 34),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3814,(R Z7238 u34 34),(R u24 Z372 24)⟩,⟨(R u24 Z1202 24),(R (R Z4761 u72 72) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2152,(R (R Z5562 u26 26) u90 90),Z2152,Z2152⟩,⟨(R u63 Z3019 63),(R (R Z6562 u34 34) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4136 u26 26) u90 90),Z7469,(R u79 Z646 79)⟩,⟨Z1483,(R Z4879 u72 72),Z1483,Z1483⟩,⟨Z2347,(R Z5764 u100 100),Z2347,Z2347⟩,⟨Z3216,Z6741,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4382 u26 26) u90 90) u100 100),(R (R Z7746 u34 34) u118 118),(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),Z5190,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2527 113),Z5903,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6925,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4422,Z7778,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1823,(R (R Z5339 u26 26) u90 90),Z1823,Z1823⟩,⟨(R u113 Z2575 113),Z6011,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3684,(R Z7126 u118 118),(R u1 Z211 1)⟩,⟨Z1085,Z4638,Z1085,Z1085⟩,⟨Z2040,(R Z5490 u106 106),Z2040,Z2040⟩,⟨(R u24 Z2863 24),Z6280,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3874,Z7268,(R Z484 u26 26)⟩,⟨Z1343,(R Z4807 u72 72),Z1343,Z1343⟩,⟨Z2236,(R (R Z5584 u26 26) u90 90),Z2236,Z2236⟩,⟨Z3094,Z6631,Z3094,Z3094⟩⟩,⟨⟨Z697,Z4188,(R Z7646 u34 34),Z697⟩,⟨(R Z1526 u26 26),(R Z4903 u72 72),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2384,(R Z5818 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z6808 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R Z6990 u118 118),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4474 u100 100),Z7814,(R Z941 u20 20)⟩,⟨(R u102 Z1900 102),(R Z5378 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2636 113),Z6075,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3722,Z7154,(R Z271 u38 38)⟩,⟨(R Z1123 u88 88),Z4680,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2086,(R (R Z5518 u26 26) u90 90),Z2086,Z2086⟩,⟨(R u113 Z2947 113),(R Z6486 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3992 u72 72),Z7336,(R u76 Z594 76)⟩,⟨Z1394,(R (R (R Z4825 u26 26) u72 72) u90 90),Z1394,Z1394⟩,⟨(R Z2264 u12 12),(R Z5692 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3120,(R Z6683 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z717,Z4298,(R Z7688 u34 34),Z717⟩,⟨(R Z1552 u90 90),(R (R Z5109 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2465,(R Z5839 u106 106),Z2465,Z2465⟩,⟨(R u63 Z3268 63),(R Z6837 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,Z7021,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4524,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5415,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2739 113),Z6143,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R Z7200 u118 118),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),Z4718,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2131 u106 106),(R (R Z5539 u26 26) u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2989 u26 26),(R Z6543 u34 34),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4028 u72 72),(R Z7434 u34 34),(R u76 Z613 76)⟩,⟨Z1452,(R Z4856 u72 72),Z1452,Z1452⟩,⟨Z2327,Z5740,Z2327,Z2327⟩,⟨Z3188,Z6723,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z744 79),Z4352,Z7723,(R u79 Z744 79)⟩,⟨(R Z1654 u88 88),(R Z5152 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2504,Z5858,Z2504,Z2504⟩,⟨(R u127 Z3300 127),Z6865,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R Z7058 u34 34),(R u65 Z130 65)⟩,⟨Z1065,(R Z4570 u100 100),Z1065,Z1065⟩,⟨Z2010,Z5439,Z2010,Z2010⟩,⟨(R u63 Z2815 63),Z6207,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,Z7243,(R u1 Z415 1)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z4767 u72 72),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨Z2191,(R (R (R Z5566 u26 26) u90 90) u106 106),Z2191,Z2191⟩,⟨(R u63 Z3036 63),(R Z6567 u34 34),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4144,(R Z7484 u118 118),(R u79 Z657 79)⟩,⟨Z1495,(R (R Z4884 u72 72) u106 106),Z1495,Z1495⟩,⟨Z2352,(R (R Z5769 u100 100) u106 106),Z2352,Z2352⟩,⟨(R Z3225 u118 118),Z6747,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4396 u26 26) u90 90) u106 106),(R Z7750 u34 34),(R u15 Z762 15)⟩,⟨Z1771,(R Z5317 u100 100),Z1771,Z1771⟩,⟨(R u113 Z2531 113),Z5935,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z6894,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z6939,(R u65 Z19 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4438,Z7786,(R (R Z886 u20 20) u26 26)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z5345 u106 106),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u49 Z2607 49),(R Z6023 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R Z7132 u34 34),(R u65 Z226 65)⟩,⟨(R u24 Z1089 24),(R Z4650 u106 106),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2050,Z5497,Z2050,Z2050⟩,⟨(R u116 Z2891 116),(R Z6311 u34 34),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z512,Z3879,(R Z7276 u118 118),Z512⟩,⟨Z1355,(R Z4812 u72 72),Z1355,Z1355⟩,⟨Z2241,Z5606,Z2241,Z2241⟩,⟨(R u116 Z3099 116),Z6637,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z705,Z4268,(R Z7651 u34 34),Z705⟩,⟨Z1534,Z5083,Z1534,Z1534⟩,⟨(R u102 Z2394 102),(R Z5822 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3254 127),Z6821,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R Z6996 u34 34),(R u1 Z36 1)⟩,⟨(R u84 Z951 84),(R Z4486 u106 106),Z7823,(R u84 Z951 84)⟩,⟨Z1911,Z5393,Z1911,Z1911⟩,⟨(R u116 Z2684 116),Z6088,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3735,(R Z7165 u118 118),(R u102 Z282 102)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4690,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2095,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R Z6496 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4000 u72 72),(R Z7355 u34 34),(R u76 Z601 76)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z4831 u72 72) u106 106),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u76 Z2278 76),(R (R Z5710 u100 100) u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3140 63),(R Z6695 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z721,Z4310,(R Z7692 u34 34),Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5113 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R Z5846 u106 106),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R Z6841 u34 34),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3593,Z7030,Z88⟩,⟨Z1043,Z4536,Z1043,Z1043⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R (R Z5421 u26 26) u90 90) u100 100),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R Z2750 u118 118),Z6155,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z349 u72 72),Z3764,(R Z7228 u34 34),(R Z349 u72 72)⟩,⟨(R u24 Z1185 24),Z4726,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2137,(R (R (R (R Z5544 u26 26) u90 90) u100 100) u106 106),Z2137,Z2137⟩,⟨Z3002,(R Z6548 u34 34),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z617 76),(R Z4036 u72 72),(R Z7445 u34 34),(R u76 Z617 76)⟩,⟨Z1469,(R (R (R Z4861 u72 72) u100 100) u106 106),Z1469,Z1469⟩,⟨Z2338,Z5747,Z2338,Z2338⟩,⟨Z3197,(R Z6729 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),Z4364,(R Z7736 u34 34),(R u79 Z748 79)⟩,⟨Z1659,(R Z5174 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z5865,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z6870,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3651,(R Z7097 u34 34),(R (R Z162 u12 12) u20 20)⟩,⟨Z1072,(R Z4578 u100 100),Z1072,Z1072⟩,⟨Z2022,(R Z5457 u106 106),Z2022,Z2022⟩,⟨Z2829,Z6219,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R Z7248 u34 34),(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z4787 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2205,(R (R (R Z5570 u26 26) u90 90) u106 106),Z2205,Z2205⟩,⟨(R u127 Z3050 127),Z6576,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,Z4158,Z7583,Z669⟩,⟨Z1500,(R (R Z4888 u72 72) u106 106),Z1500,Z1500⟩,⟨Z2360,(R (R Z5773 u100 100) u106 106),Z2360,Z2360⟩,⟨(R Z3229 u118 118),(R Z6754 u34 34),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4406 u26 26) u90 90),(R Z7755 u34 34),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1782,Z5326,Z1782,Z1782⟩,⟨(R u113 Z2535 113),Z5959,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z6972 u34 34),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z4450,(R Z7796 u118 118),(R u84 Z902 84)⟩,⟨Z1885,(R Z5366 u106 106),Z1885,Z1885⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6031,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,Z7138,(R u65 Z237 65)⟩,⟨Z1093,(R Z4658 u106 106),Z1093,Z1093⟩,⟨(R Z2054 u38 38),Z5506,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6410 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3883,Z7283,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,(R (R (R (R Z4816 u26 26) u72 72) u90 90) u100 100),Z1364,Z1364⟩,⟨Z2245,(R Z5635 u106 106),Z2245,Z2245⟩,⟨(R u116 Z3108 116),Z6649,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z709,Z4282,Z7668,Z709⟩,⟨Z1541,Z5098,Z1541,Z1541⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5827,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z6825,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,Z7002,(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z4494,(R Z7832 u118 118),(R u84 Z999 84)⟩,⟨(R u102 Z1954 102),(R Z5402 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6099,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u102 Z292 102),Z3743,(R Z7172 u118 118),(R u102 Z292 102)⟩,⟨Z1141,Z4698,Z1141,Z1141⟩,⟨Z2107,(R (R Z5530 u26 26) u90 90),Z2107,Z2107⟩,⟨Z2968,(R Z6534 u34 34),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z605 76),(R Z4008 u72 72),Z7373,(R u76 Z605 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z4838 u72 72),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2300,(R Z5715 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6700,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4316 u26 26) u90 90),Z7699,(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2493,(R Z5850 u106 106),Z2493,Z2493⟩,⟨(R u127 Z3292 127),(R (R Z6846 u34 34) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7041,(R u65 Z115 65)⟩,⟨Z1051,Z4544,Z1051,Z1051⟩,⟨Z1989,(R (R Z5427 u26 26) u90 90),Z1989,Z1989⟩,⟨Z2775,Z6167,Z2775,Z2775⟩⟩,⟨⟨Z366,Z3774,Z7233,Z366⟩,⟨(R u24 Z1192 24),(R Z4755 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2143,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2143,Z2143⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6553 u34 34),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4046 u72 72),(R Z7449 u34 34),(R u15 Z622 15)⟩,⟨Z1479,(R (R Z4866 u72 72) u100 100),Z1479,Z1479⟩,⟨Z2342,Z5751,Z2342,Z2342⟩,⟨Z3209,Z6737,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4376 u26 26) u90 90),(R Z7741 u34 34),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z5870,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,Z6877,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3661,Z7114,(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1077 24),(R Z4622 u106 106),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2028,Z5462,Z2028,Z2028⟩,⟨(R u127 Z2841 127),Z6234,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R Z7252 u34 34),(R u65 Z449 65)⟩,⟨Z1277,(R Z4795 u72 72),Z1277,Z1277⟩,⟨Z2217,(R (R Z5576 u26 26) u90 90),Z2217,Z2217⟩,⟨(R u127 Z3061 127),Z6599,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4166,(R Z7592 u34 34),Z688⟩,⟨Z1509,(R Z4894 u72 72),Z1509,Z1509⟩,⟨(R Z2369 u38 38),(R Z5778 u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),Z6760,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4411 u26 26) u90 90),(R (R Z7761 u34 34) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1791,(R (R (R Z5330 u26 26) u90 90) u100 100),Z1791,Z1791⟩,⟨(R u113 Z2540 113),(R Z5990 u34 34),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,Z6908,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R Z6915 u118 118),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4416 u26 26) u90 90),Z7769,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R (R Z5336 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5999,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,Z7121,(R u1 Z200 1)⟩,⟨Z1082,Z4632,Z1082,Z1082⟩,⟨Z2037,(R Z5470 u100 100),Z2037,Z2037⟩,⟨(R u127 Z2852 127),(R Z6255 u34 34),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3866,(R Z7263 u118 118),(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1286 u90 90),(R Z4802 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2229,(R (R Z5581 u26 26) u90 90),Z2229,Z2229⟩,⟨Z3075,Z6616,Z3075,Z3075⟩⟩,⟨⟨Z694,Z4180,(R Z7643 u34 34),Z694⟩,⟨Z1520,(R Z4900 u72 72),Z1520,Z1520⟩,⟨Z2377,(R Z5784 u100 100),Z2377,Z2377⟩,⟨(R u63 Z3247 63),Z6781,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z6985,(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z4466,Z7807,(R Z938 u20 20)⟩,⟨(R Z1896 u38 38),(R Z5374 u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),(R Z6064 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z258,Z3718,Z7151,Z258⟩,⟨Z1108,(R Z4668 u106 106),Z1108,Z1108⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R (R Z5511 u26 26) u90 90) u100 100),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u113 Z2940 113),(R Z6454 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3980 u72 72),(R Z7292 u118 118),(R u79 Z556 79)⟩,⟨Z1390,(R (R (R Z4822 u26 26) u72 72) u90 90),Z1390,Z1390⟩,⟨Z2254,Z5659,Z2254,Z2254⟩,⟨(R u116 Z3114 116),Z6671,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z714,Z4292,Z7681,Z714⟩,⟨(R Z1549 u90 90),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5833,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6832,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7017,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z4510,(R Z7851 u118 118),(R u84 Z1010 84)⟩,⟨(R u102 Z1963 102),Z5412,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2707 49),(R Z6131 u34 34),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R Z7192 u34 34),(R u15 Z309 15)⟩,⟨Z1174,Z4710,Z1174,Z1174⟩,⟨Z2125,(R (R Z5536 u26 26) u90 90),Z2125,Z2125⟩,⟨Z2986,(R Z6540 u34 34),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4022 u72 72) u106 106),(R Z7424 u34 34),(R u76 Z610 76)⟩,⟨(R u76 Z1439 76),(R Z4853 u72 72),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2318,(R Z5735 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6720,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4340,Z7714,(R u15 Z741 15)⟩,⟨(R u24 Z1624 24),Z5146,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2501,Z5855,Z2501,Z2501⟩,⟨(R u127 Z3297 127),Z6862,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7048,(R u65 Z127 65)⟩,⟨Z1059,(R (R Z4562 u100 100) u106 106),Z1059,Z1059⟩,⟨Z2006,Z5432,Z2006,Z2006⟩,⟨Z2806,(R Z6196 u34 34),Z2806,Z2806⟩⟩,⟨⟨Z375,Z3816,Z7239,Z375⟩,⟨(R u24 (R Z1203 u20 20) 24),(R Z4762 u72 72),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2155,(R (R Z5563 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R (R Z6563 u34 34) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4138,(R Z7472 u118 118),(R u79 Z647 79)⟩,⟨Z1490,(R Z4880 u72 72),Z1490,Z1490⟩,⟨Z2348,(R Z5765 u100 100),Z2348,Z2348⟩,⟨Z3219,Z6742,Z3219,Z3219⟩⟩,⟨⟨Z758,(R (R (R Z4384 u26 26) u90 90) u100 100),(R Z7747 u34 34),Z758⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5313 u26 26) u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2528 113),Z5907,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3355,Z6889,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R Z6930 u118 118),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4428,(R Z7780 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1825,Z5341,Z1825,Z1825⟩,⟨(R u113 Z2576 113),Z6012,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3686,(R Z7128 u34 34),(R u1 Z213 1)⟩,⟨Z1086,Z4640,Z1086,Z1086⟩,⟨Z2047,(R Z5491 u106 106),Z2047,Z2047⟩,⟨(R u24 Z2874 24),(R Z6286 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u76 Z486 76),Z3875,Z7272,(R u76 Z486 76)⟩,⟨Z1344,(R Z4809 u72 72),Z1344,Z1344⟩,⟨Z2237,(R (R Z5585 u26 26) u90 90),Z2237,Z2237⟩,⟨(R Z3095 u52 52),Z6632,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z702,(R (R Z4260 u26 26) u90 90),(R Z7647 u34 34),Z702⟩,⟨Z1528,(R (R Z5074 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u102 Z2388 102),(R Z5819 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3251 127),Z6817,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z6992 u34 34),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z4476 u100 100),(R Z7817 u118 118),(R u84 Z948 84)⟩,⟨(R u102 Z1901 102),(R Z5379 u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2678 116),Z6083,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3726,(R Z7156 u118 118),(R Z272 u38 38)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4682,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2089,(R (R Z5519 u26 26) u90 90),Z2089,Z2089⟩,⟨(R u113 Z2952 113),Z6490,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z3994 u26 26) u72 72) u90 90),Z7346,(R u76 Z595 76)⟩,⟨Z1401,(R Z4826 u72 72),Z1401,Z1401⟩,⟨(R Z2265 u12 12),Z5700,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3124,(R Z6684 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z718,Z4300,(R Z7689 u34 34),Z718⟩,⟨Z1553,(R (R Z5110 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2475,(R Z5841 u106 106),Z2475,Z2475⟩,⟨(R u63 Z3269 63),Z6838,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R Z7025 u118 118),(R u65 Z70 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4528 u106 106),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5418 u26 26) u90 90),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2743 113),Z6148,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R Z7217 u34 34),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),Z4720,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5540 u26 26) u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u26 26),(R Z6544 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4030 u72 72),Z7437,(R u76 Z614 76)⟩,⟨Z1464,(R Z4857 u72 72),Z1464,Z1464⟩,⟨Z2328,Z5741,Z2328,Z2328⟩,⟨Z3194,Z6724,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),Z4354,(R Z7733 u34 34),(R u79 Z745 79)⟩,⟨Z1655,(R Z5153 u100 100),Z1655,Z1655⟩,⟨Z2505,Z5859,Z2505,Z2505⟩,⟨Z3317,(R Z6867 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z7060,Z139⟩,⟨Z1069,(R Z4572 u100 100),Z1069,Z1069⟩,⟨Z2013,Z5441,Z2013,Z2013⟩,⟨(R u63 Z2823 63),Z6211,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,Z7244,(R u1 Z426 1)⟩,⟨Z1235,(R Z4784 u72 72),Z1235,Z1235⟩,⟨Z2192,(R (R (R Z5567 u26 26) u90 90) u106 106),Z2192,Z2192⟩,⟨(R u63 Z3037 63),(R Z6568 u34 34),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4146,(R Z7568 u34 34),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z4885 u72 72) u106 106),Z1496,Z1496⟩,⟨Z2354,(R (R Z5770 u100 100) u106 106),Z2354,Z2354⟩,⟨Z3226,Z6748,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4398 u26 26) u90 90),(R (R Z7752 u34 34) u118 118),(R u15 Z766 15)⟩,⟨Z1772,Z5323,Z1772,Z1772⟩,⟨(R u113 Z2532 113),Z5939,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3373,Z6896,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z6944 u118 118),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4440,Z7790,(R Z887 u20 20)⟩,⟨(R Z1843 u52 52),Z5348,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2608 49),(R Z6024 u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3696,(R Z7133 u34 34),(R u65 Z227 65)⟩,⟨(R u24 Z1090 24),(R Z4652 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2051 u38 38),Z5499,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u116 Z2902 116),Z6336,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,Z7277,(R u15 Z531 15)⟩,⟨Z1356,(R (R (R Z4813 u26 26) u72 72) u90 90),Z1356,Z1356⟩,⟨Z2242,(R Z5609 u100 100),Z2242,Z2242⟩,⟨Z3100,Z6639,Z3100,Z3100⟩⟩,⟨⟨Z706,Z4270,Z7655,Z706⟩,⟨Z1535,Z5084,Z1535,Z1535⟩,⟨(R Z2397 u106 106),Z5823,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3255 127),Z6822,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z6997 u34 34),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z4488 u106 106),Z7826,(R u84 Z952 84)⟩,⟨Z1923,Z5395,Z1923,Z1923⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6094 u118 118),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩⟩,⟨⟨(R u102 Z283 102),Z3739,Z7166,(R u102 Z283 102)⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨Z2096,(R (R (R Z5525 u26 26) u90 90) u106 106),Z2096,Z2096⟩,⟨(R u113 Z2958 113),Z6518,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4002 u72 72),(R Z7356 u34 34),(R u76 Z602 76)⟩,⟨(R u84 Z1425 84),(R Z4832 u72 72),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2287 76),(R Z5712 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3151 127),(R Z6696 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z722,Z4312,(R Z7693 u34 34),Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5114 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,(R Z5847 u106 106),Z2479,Z2479⟩,⟨(R u63 Z3273 63),(R Z6842 u34 34),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7032 u118 118),(R u1 Z91 1)⟩,⟨Z1045,Z4538,Z1045,Z1045⟩,⟨Z1977,(R (R Z5423 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2764,Z6156,Z2764,Z2764⟩⟩,⟨⟨(R u24 Z356 24),Z3765,Z7229,(R u24 Z356 24)⟩,⟨(R u24 Z1186 24),Z4728,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2139,(R (R (R Z5545 u26 26) u90 90) u100 100),Z2139,Z2139⟩,⟨(R Z3012 u106 106),(R Z6550 u34 34),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z618,(R Z4038 u72 72),(R Z7446 u34 34),Z618⟩,⟨Z1470,(R (R Z4863 u72 72) u100 100),Z1470,Z1470⟩,⟨Z2339,Z5748,Z2339,Z2339⟩,⟨Z3198,Z6730,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z749 79),Z4368,(R Z7737 u34 34),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2513 49),Z5866,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3324,Z6873,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3654,(R Z7108 u34 34),(R Z164 u20 20)⟩,⟨Z1074,(R Z4580 u100 100),Z1074,Z1074⟩,⟨Z2024,Z5458,Z2024,Z2024⟩,⟨(R u127 Z2834 127),Z6220,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3848,(R Z7249 u34 34),(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),(R Z4788 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2209,(R (R (R Z5571 u26 26) u90 90) u106 106),Z2209,Z2209⟩,⟨(R u127 Z3051 127),Z6583,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4160,(R Z7588 u34 34),Z671⟩,⟨Z1502,(R Z4889 u72 72),Z1502,Z1502⟩,⟨Z2361,(R Z5774 u100 100),Z2361,Z2361⟩,⟨(R u63 Z3232 63),Z6755,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4408 u26 26) u90 90),(R (R Z7757 u34 34) u118 118),(R u79 Z787 79)⟩,⟨Z1785,(R (R Z5327 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u113 Z2536 113),Z5963,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,Z6905,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z6975,(R u65 Z24 65)⟩,⟨(R u84 Z903 84),Z4452,Z7798,(R u84 Z903 84)⟩,⟨Z1891,Z5369,Z1891,Z1891⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6035,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7143 u118 118),(R u65 Z238 65)⟩,⟨Z1094,(R Z4660 u106 106),Z1094,Z1094⟩,⟨(R u102 Z2058 102),Z5507,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2921 49),(R Z6411 u34 34),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3885,(R Z7285 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,(R (R (R Z4818 u26 26) u72 72) u90 90),Z1366,Z1366⟩,⟨Z2247,Z5640,Z2247,Z2247⟩,⟨Z3109,Z6651,Z3109,Z3109⟩⟩,⟨⟨Z710,Z4284,Z7672,Z710⟩,⟨Z1542,Z5100,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5828,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6827 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R Z7007 u118 118),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4496,(R Z7838 u118 118),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u102 Z1955 102),Z5404,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2700,Z6103,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z293 102),Z3745,Z7177,(R u102 Z293 102)⟩,⟨Z1142,Z4700,Z1142,Z1142⟩,⟨Z2108,(R (R Z5531 u26 26) u90 90),Z2108,Z2108⟩,⟨Z2971,(R Z6535 u34 34),Z2971,Z2971⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4010 u72 72) u100 100),Z7378,(R u76 Z606 76)⟩,⟨(R u84 Z1429 84),(R Z4847 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2303,(R Z5716 u100 100),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R Z6711 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4320,Z7700,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5138 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2495,(R Z5851 u106 106),Z2495,Z2495⟩,⟨(R u127 Z3293 127),(R Z6847 u34 34),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7042,(R u65 Z116 65)⟩,⟨Z1052,Z4548,Z1052,Z1052⟩,⟨Z2001,(R (R Z5428 u26 26) u90 90),Z2001,Z2001⟩,⟨(R Z2776 u38 38),Z6170,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u24 Z367 24),Z3810,Z7234,(R u24 Z367 24)⟩,⟨(R u24 Z1196 24),(R Z4757 u72 72),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2146,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2146,Z2146⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6554 u34 34),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4048 u72 72),(R (R Z7451 u34 34) u118 118),(R u15 Z632 15)⟩,⟨Z1480,(R (R Z4867 u72 72) u100 100),Z1480,Z1480⟩,⟨Z2343,Z5752,Z2343,Z2343⟩,⟨Z3210,(R Z6738 u34 34),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4378 u26 26) u90 90),(R Z7742 u34 34),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z6879 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3663,(R Z7116 u118 118),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1078 24),(R Z4624 u106 106),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z5463,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6242,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R Z7253 u34 34),(R u65 Z450 65)⟩,⟨Z1280,(R Z4796 u72 72),Z1280,Z1280⟩,⟨Z2218,(R (R Z5577 u26 26) u90 90),Z2218,Z2218⟩,⟨(R u127 Z3062 127),Z6603,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4168,(R Z7625 u118 118),Z689⟩,⟨Z1510,(R Z4896 u72 72),Z1510,Z1510⟩,⟨(R Z2370 u38 38),(R Z5779 u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),(R Z6762 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4412 u26 26) u90 90),(R Z7762 u34 34),(R u79 Z794 79)⟩,⟨Z1808,(R (R Z5332 u26 26) u90 90),Z1808,Z1808⟩,⟨Z2541,(R Z5991 u34 34),Z2541,Z2541⟩,⟨Z3418,Z6910,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,Z6916,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4418 u26 26) u90 90),(R Z7774 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1815 u100 100),(R (R Z5337 u26 26) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6004,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,Z7123,(R u1 Z201 1)⟩,⟨Z1083,Z4634,Z1083,Z1083⟩,⟨Z2038,(R Z5471 u100 100),Z2038,Z2038⟩,⟨Z2855,Z6267,Z2855,Z2855⟩⟩,⟨⟨(R Z481 u12 12),Z3868,Z7264,(R Z481 u12 12)⟩,⟨Z1287,(R (R Z4803 u72 72) u100 100),Z1287,Z1287⟩,⟨Z2230,(R (R Z5582 u26 26) u90 90),Z2230,Z2230⟩,⟨Z3087,(R Z6623 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z695,Z4184,(R Z7644 u34 34),Z695⟩,⟨(R Z1522 u26 26),(R Z4901 u72 72),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u102 Z2382 102),(R Z5785 u100 100),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3248 127),Z6792,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z6987,(R u65 Z29 65)⟩,⟨(R Z939 u20 20),Z4468,Z7811,(R Z939 u20 20)⟩,⟨Z1897,(R (R Z5375 u100 100) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6067,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z261,Z3719,Z7152,Z261⟩,⟨Z1110,(R Z4672 u106 106),Z1110,Z1110⟩,⟨Z2083,(R (R (R Z5514 u26 26) u90 90) u106 106),Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z6455 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3986 u72 72),Z7296,(R u79 Z557 79)⟩,⟨Z1392,(R (R (R Z4823 u26 26) u72 72) u90 90),Z1392,Z1392⟩,⟨Z2256,Z5661,Z2256,Z2256⟩,⟨(R u116 Z3115 116),Z6675,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z715,Z4294,(R Z7683 u118 118),Z715⟩,⟨Z1550,(R (R Z5107 u26 26) u90 90),Z1550,Z1550⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6834,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7018,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4512,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u102 Z1965 102),Z5413,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2719 49),(R Z6132 u34 34),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3758,Z7195,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z4712,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2128,(R (R Z5537 u26 26) u90 90),Z2128,Z2128⟩,⟨(R Z2987 u26 26),(R Z6541 u34 34),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4024 u72 72) u106 106),Z7429,(R u76 Z611 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z4854 u72 72),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2319,(R Z5736 u106 106),Z2319,Z2319⟩,⟨Z3177,(R Z6721 u34 34),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),(R Z4344 u106 106),(R Z7716 u118 118),(R u79 Z742 79)⟩,⟨Z1629,(R Z5149 u100 100),Z1629,Z1629⟩,⟨Z2502,Z5856,Z2502,Z2502⟩,⟨(R u127 Z3298 127),Z6863,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7049,(R u65 Z128 65)⟩,⟨Z1063,(R (R Z4564 u100 100) u106 106),Z1063,Z1063⟩,⟨Z2007,(R Z5433 u100 100),Z2007,Z2007⟩,⟨(R u63 Z2811 63),Z6199,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z3817,Z7240,Z406⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z4763 u72 72),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2159,(R (R Z5564 u26 26) u90 90),Z2159,Z2159⟩,⟨(R u63 Z3024 63),(R (R Z6564 u34 34) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4140,Z7479,(R u79 Z648 79)⟩,⟨Z1492,(R Z4881 u72 72),Z1492,Z1492⟩,⟨Z2349,(R Z5766 u100 100),Z2349,Z2349⟩,⟨Z3222,Z6744,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4392 u26 26) u90 90),(R Z7748 u34 34),(R u15 Z760 15)⟩,⟨Z1765,Z5314,Z1765,Z1765⟩,⟨(R u113 Z2529 113),(R Z5915 u34 34),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z6890,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z6935,(R u1 Z12 1)⟩,⟨Z864,(R Z4430 u100 100),Z7781,Z864⟩,⟨Z1827,(R Z5342 u100 100),Z1827,Z1827⟩,⟨(R u113 Z2577 113),Z6015,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R Z7130 u34 34),(R u65 Z221 65)⟩,⟨(R u24 Z1087 24),Z4646,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2048,(R Z5492 u106 106),Z2048,Z2048⟩,⟨(R u24 Z2875 24),Z6290,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 Z496 76),Z3876,Z7273,(R u76 Z496 76)⟩,⟨Z1345,(R Z4810 u72 72),Z1345,Z1345⟩,⟨Z2238,(R (R Z5586 u26 26) u90 90),Z2238,Z2238⟩,⟨(R Z3096 u52 52),Z6635,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z703,Z4262,(R Z7648 u34 34),Z703⟩,⟨Z1529,(R Z5078 u100 100),Z1529,Z1529⟩,⟨(R u102 Z2389 102),(R Z5820 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3252 127),(R Z6819 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R Z6994 u34 34),(R u65 Z34 65)⟩,⟨(R u84 Z949 84),Z4482,Z7819,(R u84 Z949 84)⟩,⟨(R u102 Z1905 102),(R Z5380 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6084,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3729,Z7157,(R Z273 u38 38)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4684,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2090,(R (R Z5520 u26 26) u90 90),Z2090,Z2090⟩,⟨(R u113 Z2953 113),(R Z6494 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R Z3996 u26 26) u72 72) u90 90),Z7348,(R u76 Z599 76)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R Z4827 u72 72),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨Z2274,Z5704,Z2274,Z2274⟩,⟨(R u63 Z3127 63),Z6685,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z719,Z4302,(R Z7690 u34 34),Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5111 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2476,(R Z5843 u106 106),Z2476,Z2476⟩,⟨(R u63 Z3270 63),(R Z6839 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7027,(R u65 Z71 65)⟩,⟨Z1023,Z4530,Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z5419 u26 26) u90 90),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2744 113),Z6151,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,Z7222,(R u79 Z344 79)⟩,⟨Z1181,Z4722,Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R (R Z5541 u26 26) u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2991 u26 26),(R Z6546 u34 34),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4032 u72 72),(R Z7442 u118 118),(R u76 Z615 76)⟩,⟨Z1465,(R Z4858 u72 72),Z1465,Z1465⟩,⟨Z2329,Z5743,Z2329,Z2329⟩,⟨Z3195,Z6726,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),Z4356,(R Z7734 u34 34),(R u79 Z746 79)⟩,⟨(R Z1656 u88 88),Z5168,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2509 49),Z5863,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z6868,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z7066 u118 118),Z141⟩,⟨Z1070,(R Z4574 u100 100),Z1070,Z1070⟩,⟨Z2015,Z5442,Z2015,Z2015⟩,⟨(R u63 Z2824 63),Z6215,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R Z7246 u118 118),(R u65 Z434 65)⟩,⟨Z1248,(R (R (R Z4785 u26 26) u72 72) u90 90),Z1248,Z1248⟩,⟨Z2193,(R (R (R Z5568 u26 26) u90 90) u106 106),Z2193,Z2193⟩,⟨(R u127 Z3045 127),Z6571,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4150 u100 100),Z7573,(R u79 Z659 79)⟩,⟨Z1497,(R (R Z4886 u72 72) u106 106),Z1497,Z1497⟩,⟨Z2355,(R (R Z5771 u100 100) u106 106),Z2355,Z2355⟩,⟨(R Z3227 u118 118),Z6752,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4400 u26 26) u90 90),(R Z7753 u34 34),(R u15 Z767 15)⟩,⟨Z1773,Z5324,Z1773,Z1773⟩,⟨(R u113 Z2533 113),Z5955,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z6897,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z6961 u34 34),(R u65 Z21 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4442 u106 106),(R Z7792 u118 118),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z5363 u100 100),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u49 Z2609 49),Z6027,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R (R Z7135 u34 34) u118 118),(R u65 Z232 65)⟩,⟨(R u24 Z1091 24),(R Z4654 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2052 u38 38),Z5503,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6342 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3881,Z7279,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1357,(R (R (R Z4814 u26 26) u72 72) u90 90),Z1357,Z1357⟩,⟨Z2243,(R Z5613 u100 100),Z2243,Z2243⟩,⟨(R u116 Z3105 116),Z6640,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z707,(R Z4274 u100 100),(R Z7658 u118 118),Z707⟩,⟨Z1536,Z5087,Z1536,Z1536⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6823,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R (R Z6999 u34 34) u118 118),(R u1 Z38 1)⟩,⟨Z969,Z4490,(R Z7828 u118 118),Z969⟩,⟨(R u102 Z1951 102),(R Z5399 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6095 u118 118),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩⟩,⟨⟨Z290,Z3741,(R Z7168 u118 118),Z290⟩,⟨(R u24 Z1130 24),Z4694,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2104,(R (R Z5528 u26 26) u90 90),Z2104,Z2104⟩,⟨Z2961,(R Z6526 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z603 76),(R Z4004 u72 72),(R Z7357 u34 34),(R u76 Z603 76)⟩,⟨(R u76 Z1426 76),(R Z4833 u72 72),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5713 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3152 127),Z6697,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z723,(R (R Z4314 u26 26) u90 90),(R (R Z7695 u34 34) u118 118),Z723⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5116,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2491,(R Z5848 u106 106),Z2491,Z2491⟩,⟨(R u63 Z3274 63),(R Z6843 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7033,(R u1 Z92 1)⟩,⟨Z1046,Z4540,Z1046,Z1046⟩,⟨Z1978,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1978,Z1978⟩,⟨Z2768,(R Z6163 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z359 24),Z3769,Z7230,(R u24 Z359 24)⟩,⟨(R u24 Z1190 24),Z4732,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2140,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2140,Z2140⟩,⟨(R Z3013 u90 90),(R Z6551 u34 34),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4040 u72 72),(R Z7447 u34 34),(R u15 Z620 15)⟩,⟨Z1471,(R (R Z4864 u72 72) u100 100),Z1471,Z1471⟩,⟨Z2340,Z5749,Z2340,Z2340⟩,⟨Z3200,Z6731,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4371 u26 26) u90 90),(R (R Z7739 u34 34) u118 118),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),Z5867,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6874,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3656,Z7110,(R (R Z165 u12 12) u20 20)⟩,⟨Z1075,(R Z4584 u100 100),Z1075,Z1075⟩,⟨Z2025,Z5460,Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z6226 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R Z7250 u34 34),(R u65 Z446 65)⟩,⟨Z1273,(R (R Z4789 u72 72) u100 100),Z1273,Z1273⟩,⟨Z2212,(R (R Z5573 u26 26) u90 90),Z2212,Z2212⟩,⟨(R u127 Z3056 127),Z6584,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z683,(R Z4162 u106 106),(R Z7590 u34 34),Z683⟩,⟨Z1503,(R Z4890 u72 72),Z1503,Z1503⟩,⟨Z2364,(R Z5775 u100 100),Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z6756,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4409 u26 26) u90 90),(R Z7758 u34 34),(R u79 Z788 79)⟩,⟨Z1787,(R (R Z5328 u26 26) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2537 113),Z5964,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z6906,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z6977,(R u65 Z25 65)⟩,⟨(R Z915 u90 90),Z4456,Z7799,(R Z915 u90 90)⟩,⟨(R Z1892 u38 38),Z5370,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6038,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,Z7144,(R u65 Z239 65)⟩,⟨Z1095,(R Z4661 u106 106),Z1095,Z1095⟩,⟨(R u102 Z2059 102),Z5508,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2927 49),(R Z6412 u34 34),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3886,Z7286,(R u79 Z550 79)⟩,⟨Z1371,(R (R (R (R Z4819 u26 26) u72 72) u90 90) u106 106),Z1371,Z1371⟩,⟨Z2248,Z5642,Z2248,Z2248⟩,⟨(R u116 Z3111 116),Z6656,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z711,(R Z4286 u106 106),Z7674,Z711⟩,⟨Z1546,(R (R Z5102 u26 26) u90 90),Z1546,Z1546⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5830,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6828,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,Z7009,(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z4500,(R Z7844 u118 118),(R u84 Z1004 84)⟩,⟨(R u102 Z1957 102),Z5406,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2701 49),Z6104,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3746,(R Z7178 u34 34),(R Z294 u72 72)⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨Z2109,(R (R (R Z5532 u26 26) u90 90) u100 100),Z2109,Z2109⟩,⟨Z2976,(R Z6536 u34 34),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4012 u72 72) u100 100),(R Z7386 u118 118),(R u76 Z607 76)⟩,⟨(R u76 Z1430 76),(R (R Z4849 u72 72) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2304,Z5728,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4324,(R Z7703 u118 118),(R u15 Z731 15)⟩,⟨Z1606,(R Z5141 u106 106),Z1606,Z1606⟩,⟨Z2496,(R Z5852 u106 106),Z2496,Z2496⟩,⟨(R u127 Z3294 127),Z6856,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7043 u34 34),(R u65 Z117 65)⟩,⟨Z1053,Z4550,Z1053,Z1053⟩,⟨Z2002,(R (R Z5429 u26 26) u90 90),Z2002,Z2002⟩,⟨(R Z2777 u38 38),Z6190,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 Z369 24),Z3811,(R Z7236 u118 118),(R u24 Z369 24)⟩,⟨(R u24 Z1197 24),(R (R Z4758 u72 72) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2148,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2148,Z2148⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6555 u34 34),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z634 15),Z4128,(R Z7452 u34 34),(R u15 Z634 15)⟩,⟨Z1481,(R (R Z4876 u72 72) u106 106),Z1481,Z1481⟩,⟨Z2344,(R (R Z5761 u100 100) u106 106),Z2344,Z2344⟩,⟨Z3213,Z6739,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4380 u26 26) u90 90),(R Z7743 u34 34),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z5883,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6880,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3665,Z7117,(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 Z1079 24),Z4626,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,(R Z5465 u100 100),Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6246,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R (R Z7255 u34 34) u118 118),(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),(R Z4797 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2219,(R (R Z5578 u26 26) u90 90),Z2219,Z2219⟩,⟨(R u127 Z3063 127),Z6607,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4170,(R Z7633 u34 34),Z690⟩,⟨Z1514,(R Z4897 u72 72),Z1514,Z1514⟩,⟨(R Z2372 u38 38),(R Z5781 u100 100),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3238 63),Z6763,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4413 u26 26) u90 90),(R (R Z7764 u34 34) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R Z5992 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3451,Z6911,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36728 ok36728)
