import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s33172 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260747) (lf 936846584397053988) (lf 90117)) (node (lf 29140078370853) (lf 864776894657298448) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832771275) (lf 100061195714612) (lf 14832771275) (lf 14832771275)) (node (lf 7584210991) (lf 16376127604) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3187075) (lf 127555295051826) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 1135039055815114768) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020455122562727954) (lf 1080969471202066496) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798679) (lf 1004417079669555274) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 8117459206319666413624) (lf 12013707411)) (node (lf 65424633159703) (lf 8043555127638289121320) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353181) (lf 1004423672310235144) (lf 16980353181) (lf 16980353181)) (node (lf 1056863) (lf 7305739390291907379208) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 1080958476085526572) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 1564708) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 7748380189865518874644) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1044949469739221028) (lf 1335435)) (node (lf 100617059377319) (lf 1134999473395925008) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672909) (lf 1080977167783411764) (lf 14832672909) (lf 14832672909)) (node (lf 111225898279995991999184976) (lf 1062954527366152242) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944059559941) (lf 10939293748) (lf 120959433146436) (lf 15944059559941)) (node (lf 1433647) (lf 774704903452196892) (lf 1433647) (lf 1433647)) (node (lf 64327672045589) (lf 981897974907617358) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007273) (lf 1062963868517261392) (lf 2007273) (lf 2007273))) (node (node (lf 10182981059645553156114) (lf 1135014319756378152) (lf 8560181070686570725444) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 92365419610152) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 1004400582834143244) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 81373255860236) (lf 2023663) (lf 2023663))) (node (node (lf 10805813397) (lf 981890277923381312) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 8855301941074556616748) (lf 1630403) (lf 1630403)) (node (lf 1080992019110461608) (lf 129749620613156) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326247) (lf 7674647256766074994708) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3342685) (lf 127554489745446) (lf 9463472261)) (node (lf 31338833174537) (lf 6442876944) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300559) (lf 864791190456238134) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731804368) (lf 1099000916973879352) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973575) (lf 102265520603152) (lf 134153975529546) (lf 1140973575)) (node (lf 32439150206995) (lf 819740900531290140) (lf 32439150206995) (lf 32439150206995)) (node (lf 104576584825608357357895706) (lf 138546787385430) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 95668450787374) (lf 9003002014245277368400) (lf 10134659209)) (node (lf 67623924949035) (lf 9298023796645367906344) (lf 67623924949035) (lf 67623924949035)) (node (lf 8929278100447367282850) (lf 122605478903828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105537) (lf 111060070252556) (lf 2105537) (lf 2105537))) (node (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 1080958476085887020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772246187) (lf 1004413778987139114) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 7748569341049868779540) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 107763548586026) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1135012667535654928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 53331750412305) (lf 927843784262795322) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 138549404860432) (lf 7453313365971596410930) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 85768350105628) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555816989) (lf 860285394489851912) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599029) (lf 6789149491433807593480) (lf 16980599029) (lf 16980599029))) (node (node (lf 828750302433935496) (lf 10939433012) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12550774941) (lf 9298239969427482083368) (lf 12550774941) (lf 12550774941)) (node (lf 15906676933) (lf 936853735786283028) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 8560280119092047478796) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 131952334995542) (lf 2214830097) (lf 2214830097)) (node (lf 1477237857751433224) (lf 8855301942174068244526) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16980484331) (lf 14966931530) (lf 16980484331) (lf 16980484331)) (node (lf 3473729) (lf 1098969576328445988) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3408207) (lf 891813885987192868) (lf 286739)) (node (lf 88255274378863047984037892) (lf 774711497837576208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463941) (lf 102260219002932) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 882810542271004722) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3416479) (lf 108863999754296) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 756690504942682140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119860928987282) (lf 1135012667535835200) (lf 119860928987282) (lf 119860928987282)) (node (lf 2023655) (lf 1004423676739420234) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 8117504242315940200504) (lf 12013756563)) (node (lf 101717107957927) (lf 783718697629237288) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 1099000913752653832) (lf 778331) (lf 778331)) (node (lf 974959) (lf 8560117987306438590472) (lf 974959) (lf 974959))) (node (node (lf 51129505521677) (lf 102265520914490) (lf 51129505521677) (lf 51129505521677)) (node (lf 1581121) (lf 819749695819005996) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 107758515421220) (lf 7584161895) (lf 7584161895)) (node (lf 3359007) (lf 101165002326036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 1044956066809085988) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 864785690750451728) (lf 127005875314855) (lf 127005875314855)) (node (lf 990906280788394124) (lf 138546787287092) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13577380161132323209296) (lf 1004410481391730744) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652997286160605194) (lf 113260637044803) (lf 111063962566726) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 8855211860285916020764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509764628) (lf 9298239990318203011150) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105529) (lf 990907373118521426) (lf 2105529) (lf 2105529))) (node (node (lf 10537312403) (lf 864785697394393132) (lf 8560235113882099269700) (lf 10537312403)) (node (lf 106115288719529) (lf 819747496795750440) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925349) (lf 1004411577950584844) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 828739301008506892) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 1080969471201902627) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 8855364991469339918380) (lf 6778691653) (lf 6778691653)) (node (lf 7449960523) (lf 14966636582) (lf 7449960523) (lf 7449960523)) (node (lf 3326251) (lf 7453313349478921994260) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 7305739406784581795878) (lf 13221601413)) (node (lf 57728185999397) (lf 100061195714576) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 1080963973643927606) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 107215269134352) (lf 129756331606096) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 7600923335263932383260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 105013293342740) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 81372987424776) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237129) (lf 927848737299611694) (lf 1237129) (lf 1237129)) (node (lf 11585104751532957843482) (lf 92364748783656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 860285395295158292) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 127552744914956) (lf 3195139) (lf 3195139))) (node (node (lf 1564833) (lf 13086933076) (lf 1564833) (lf 1564833)) (node (lf 7047012421) (lf 864786790262145070) (lf 7047012421) (lf 7047012421)) (node (lf 68726792478765) (lf 1099000916034355242) (lf 68726792478765) (lf 68726792478765)) (node (lf 3506487) (lf 8560235087493820203028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 115460130095146) (lf 13355901063)) (node (lf 58827026571307) (lf 1080977167783411728) (lf 58827026571307) (lf 58827026571307)) (node (lf 7583965201) (lf 102261024538682) (lf 7583965201) (lf 7583965201)) (node (lf 68727329415221) (lf 936857586962661446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10035389081661512728584) (lf 89620667072540) (lf 9002893911361545863218) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 981870487116922908) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057749) (lf 882810539452432392) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 101164197019656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107144219) (lf 13087014964) (lf 6107144219) (lf 6107144219)) (node (lf 16980123821) (lf 7084333445201925619756) (lf 16980123821) (lf 16980123821)) (node (lf 7047274567) (lf 1004418175557320724) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 9932406804) (lf 3375377) (lf 3375377))) (node (node (lf 6509830161) (lf 119859854442586) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 8043708253324154880046) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507057823917) (lf 14966980688) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178821) (lf 12348489764) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1044936275599491108) (lf 1204357)) (node (lf 30239724216359) (lf 837761893560287248) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463885) (lf 105558753935412) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 1004411580500721714) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3359103) (lf 120958627840056) (lf 11476787339)) (node (lf 59926403964941) (lf 8855193845887406506012) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 1080969471202164800) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896681) (lf 1062972121162809418) (lf 16577896681) (lf 16577896681))) (node (node (lf 1220629) (lf 927848736896958504) (lf 8560235107285029503032) (lf 1220629)) (node (lf 7010591510958326464662) (lf 783718700582027304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 1004393985764278284) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 8560172030501967134728) (lf 2105591) (lf 2105591))) (node (node (lf 10478164982626875818004) (lf 927848738507571264) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 7084387488397454164012) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282160193960349040680) (lf 111057050353700) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178789) (lf 114359142055956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 1099005860212703268) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 819750793317302288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970472298741900) (lf 131948912312372) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507192074449) (lf 1004413779926663224) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11610988683) (lf 107212852920336) (lf 127556637229126) (lf 11610988683)) (node (lf 131403384938639) (lf 864776894657495068) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 1080983764853276756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615723) (lf 1099000918718709842) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838659603) (lf 107213927120940) (lf 9003056050843736145988) (lf 5838659603)) (node (lf 12416639145) (lf 837761896110571560) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 1004417075508805644) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 1044912086343516172) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 1135014321366990912) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1080958476085788716) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1044926379995160614) (lf 16040960235) (lf 16040960235)) (node (lf 3408175) (lf 8560117993903508357140) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 7748515307749944885286) (lf 2617319431)) (node (lf 101716168335497) (lf 102260219002896) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297806) (lf 9298140897932261146678) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 13086916624) (lf 129756465823826) (lf 11745222791)) (node (lf 133602945163411) (lf 864776896805077020) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 666607518017028104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 747672307484622856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319061) (lf 1135014320159031342) (lf 1319061) (lf 1319061)) (node (lf 12550758555) (lf 1134999473396285480) (lf 12550758555) (lf 12550758555)) (node (lf 7315693605) (lf 1004403881905946644) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 7305739392490930634764) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 10939531348) (lf 1564827) (lf 1564827)) (node (lf 7047012361) (lf 819750795330633774) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314408036) (lf 14966784056) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391803) (lf 11140382756) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924423) (lf 3482023) (lf 134151828045866) (lf 1140924423)) (node (lf 58827831894059) (lf 131948912214032) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 927847081992372288) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781667380) (lf 990900776048754758) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1812111379) (lf 878307490923020316) (lf 7305793459875714990136) (lf 1812111379)) (node (lf 64324987297813) (lf 6420241649148895789096) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861204) (lf 909801897895477256) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050845) (lf 114358336749576) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361555) (lf 138549404860468) (lf 10537361555) (lf 10537361555)) (node (lf 138551351525548) (lf 819749693805723692) (lf 138551351525548) (lf 138551351525548)) (node (lf 6912794663) (lf 1044916484390510612) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 891794094777729044) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 131954482479200) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 95663954755630) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 14764728412) (lf 16980484325) (lf 16980484325)) (node (lf 3342661) (lf 13959299108) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 1062957271447273508) (lf 1204359)) (node (lf 30239724199943) (lf 92364748423184) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906611409) (lf 1080969471201902644) (lf 15906611409) (lf 15906611409)) (node (lf 16040714415) (lf 1004417078058942514) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3539327) (lf 108864805060676) (lf 13624500363)) (node (lf 15906218155) (lf 6715389547731715719196) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 113256140800078) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577798329) (lf 1004418179583852624) (lf 16577798329) (lf 16577798329))) (node (node (lf 46731190509573) (lf 107213658783784) (lf 9003002001051137835064) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 927833887449972776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 12818939916) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 8560226073697495678984) (lf 2056439) (lf 2056439))) (node (node (lf 10537361557) (lf 105564055715904) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 864785692092792876) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 115455096930340) (lf 16175145189) (lf 16175145189)) (node (lf 3309861) (lf 129752305074196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3178845) (lf 107763280150566) (lf 4630618117)) (node (lf 1384489) (lf 105557411659792) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 837769592691966006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 1004418177973239864) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11611119757) (lf 95668450738192) (lf 115462277578826) (lf 11611119757)) (node (lf 1071961176664227982) (lf 1080949679992504348) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 1135039055815114836) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 1099008066416705644) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237127) (lf 107213927219244) (lf 8560280153176907939914) (lf 1237127)) (node (lf 1581241) (lf 864783493203755048) (lf 1581241) (lf 1581241)) (node (lf 1990891) (lf 1062926485121916940) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 97865930522636) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 113262784593998) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 1080958476085805100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 14966669354) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 8117450179329202356244) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 9002956955159259398182) (lf 4765048839)) (node (lf 101166412513416) (lf 105558888153104) (lf 101166412513416) (lf 101166412513416)) (node (lf 6510223439) (lf 8043645209526441345082) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1044942872669577284) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 10939531280) (lf 134155183489116) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 8043708243428550230044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956382669815962) (lf 1004393985495842824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619436) (lf 990866690986508296) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12416458889) (lf 105564055535668) (lf 12416458889) (lf 12416458889)) (node (lf 9224227823600260169882) (lf 8855419032465845207080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 1004411578487455764) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 131954482479188) (lf 1826967) (lf 1826967)) (node (lf 7047094281) (lf 7600923345159537033262) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314358828) (lf 13289119814) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 891803990382395428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520455) (lf 3277173) (lf 107764085456946) (lf 11342520455)) (node (lf 96218878664843) (lf 1080983764853276688) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026216531) (lf 9298086860234290741312) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549875) (lf 1062972120894373958) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 85768349704220) (lf 8560172056890246201400) (lf 5570256915)) (node (lf 31339772796967) (lf 7084324435803647606824) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441811996) (lf 1004417075240370184) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445872513900345131228) (lf 129751499767816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627475) (lf 100066497658934) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 94563637559340) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 1098983322371915796) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 1044916484390027284) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 15772246155) (lf 981880382721572910) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 15571083368) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 15838576676) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 990889780730806308) (lf 155653)) (node (lf 55528357437477) (lf 85767544340496) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906513099) (lf 100062001020980) (lf 15906513099) (lf 15906513099)) (node (lf 7449960527) (lf 16375513183) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 3219847) (lf 129754318340146) (lf 5033271307)) (node (lf 8633913991695816810658) (lf 6346436651858344083484) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222074355730) (lf 1135012667535818816) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 945866978798223434) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 774711505823563816) (lf 8560181064089500958776) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 774711501327269928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944732) (lf 1044909887320743944) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 7674674271766769500168) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 927843788759089210) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1135001672419278892) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 778276) (lf 15503777959) (lf 15503777959)) (node (lf 3473693) (lf 9002758786880050085908) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1098992666072973348) (lf 1597579)) (node (lf 96218610196615) (lf 94561490010128) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906414733) (lf 119852807913524) (lf 15906414733) (lf 15906414733)) (node (lf 13577380161132323242088) (lf 1062947375842844722) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 102265520676922) (lf 127556503011396) (lf 24740957921293)) (node (lf 61026049810471) (lf 774704903586414620) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 9298140911126400680014) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443580601) (lf 1062972121565462608) (lf 16443580601) (lf 16443580601))) (node (node (lf 10182981059645083369476) (lf 94568939159596) (lf 8560226106682844512324) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 1080956277062271016) (lf 35737953542185) (lf 35737953542185)) (node (lf 942187) (lf 1004403881369075724) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 7231790286609372577804) (lf 2023647) (lf 2023647))) (node (node (lf 10805813389) (lf 981891934036115520) (lf 10805813389) (lf 10805813389)) (node (lf 1663171) (lf 927836086876094508) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 129757338239012) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 8560090972305744085012) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 129753513033766) (lf 10000343173)) (node (lf 57728185999399) (lf 131948911951888) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967751) (lf 927841584434233398) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011597586640) (lf 891820491177246788) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3154255887) (lf 105557411520528) (lf 115462680232016) (lf 3154255887)) (node (lf 63225878454323) (lf 7084387479601361141788) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439179) (lf 1080983764853325914) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 7305541231908302716936) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416376981) (lf 819750800632234030) (lf 9003002015344788996178) (lf 12416376981)) (node (lf 11584834533905444192282) (lf 927833887852838952) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 12819005460) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 114358605185036) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 126457193447558) (lf 1135001672419639340) (lf 126457193447558) (lf 126457193447558)) (node (lf 9224444023324234301610) (lf 1004418177033715754) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8117504222524730900500) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 108863060230186) (lf 11208351879)) (node (lf 127555698237576) (lf 113255335444496) (lf 127555698237576) (lf 127555698237576)) (node (lf 62127843434513) (lf 981886979388637242) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 909835989198389318) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907356971112272592904) (lf 138551552344080) (lf 7674674294856513683506) (lf 82209907356971112272592904)) (node (lf 64325255864371) (lf 1080949679992766492) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605909) (lf 801715506838388744) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180253) (lf 8560036922513145774088) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 10939449396) (lf 1269787) (lf 1269787)) (node (lf 16980074669) (lf 783720896652492844) (lf 16980074669) (lf 16980074669)) (node (lf 16443547845) (lf 936830092729516052) (lf 16443547845) (lf 16443547845)) (node (lf 3260685) (lf 8707854071681992327180) (lf 3260685) (lf 3260685))) (node (node (lf 4362346525) (lf 131954482479190) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 13959299135) (lf 15906726061) (lf 15906726061)) (node (lf 3506497) (lf 11408850980) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 909828284765110308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 783718697226534928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713357) (lf 102261024309300) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 882803389875388466) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3473789) (lf 111063023042616) (lf 10403029131)) (node (lf 1417261) (lf 756690505076899868) (lf 1417261) (lf 1417261)) (node (lf 133055068520594) (lf 981890278326222912) (lf 133055068520594) (lf 133055068520594)) (node (lf 2023607) (lf 1044946171204460618) (lf 2023607) (lf 2023607))) (node (node (lf 14161240211) (lf 864783498371137576) (lf 8560226100085774745656) (lf 14161240211)) (node (lf 135802102669491) (lf 7084333443002902364200) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 666609717040283660) (lf 778327) (lf 778327)) (node (lf 909407) (lf 9002839845076273135624) (lf 909407) (lf 909407))) (node (node (lf 51129237020685) (lf 1080966176089964602) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669792) (lf 8043600165833586163756) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 62129454227497) (lf 122608700391460) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408159) (lf 107762072190996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1062970465587003428) (lf 1089541)) (node (lf 100617059360903) (lf 927836086473162768) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062963874826322060) (lf 6443155508) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13577380161132188991568) (lf 891813887665029176) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887652997285959254020) (lf 10939531331) (lf 114362497499206) (lf 9887652997285959254020)) (node (lf 96218744414351) (lf 9297933718055750565916) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 119852807929940) (lf 65426781003847) (lf 65426781003847)) (node (lf 1908921) (lf 1044950569250971730) (lf 1908921) (lf 1908921))) (node (node (lf 10537312389) (lf 878307491996762156) (lf 9002956971651933814852) (lf 10537312389)) (node (lf 12953526455) (lf 819747496929968168) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 891789696731217932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832345237) (lf 1080969474624847936) (lf 14832345237) (lf 14832345237)) (node (lf 11953940565910645915652) (lf 94563772039212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255266891) (lf 1004403883113906214) (lf 8255266891) (lf 8255266891)) (node (lf 3375405) (lf 7674674278363839266836) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 7674674288259443916838) (lf 13221666949)) (node (lf 57727112224777) (lf 100062001020944) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 1135007169977679926) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 1004413780731969604) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 113260637044752) (lf 134154378182736) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 864776895999770652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 122607492390962) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 6567707497755597504520) (lf 16846250203) (lf 16846250203))) (node (node (lf 1515671) (lf 107214061338670) (lf 1515671) (lf 1515671)) (node (lf 12550824107) (lf 981877083783987240) (lf 12550824107) (lf 12550824107)) (node (lf 7047258149) (lf 801722103908155412) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 129751768203276) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 119852807913507) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 95663149187118) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930661) (lf 12819251250) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211577) (lf 9002956945263654748180) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3375473) (lf 120957688315946) (lf 13356032135)) (node (lf 32438613270539) (lf 1135020364117164048) (lf 32438613270539) (lf 32438613270539)) (node (lf 62128917192721) (lf 981886979791339578) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329300533) (lf 936857580520210502) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10035389081661512712200) (lf 819744752848519196) (lf 9002902918560800620594) (lf 10035389081661512712200)) (node (lf 31339638464533) (lf 9298140883638609985564) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555767837) (lf 882780300131205128) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050869) (lf 107761266884616) (lf 17249050869) (lf 17249050869))) (node (node (lf 3959644179) (lf 131948911951907) (lf 3959644179) (lf 3959644179)) (node (lf 16980123805) (lf 783720898799976492) (lf 16980123805) (lf 16980123805)) (node (lf 7047274535) (lf 990873288258060308) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 801722100888141844) (lf 3408145) (lf 3408145))) (node (node (lf 6510092321) (lf 1080983770423492698) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 927837187193028654) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980517101) (lf 14094426194) (lf 16980517101) (lf 16980517101)) (node (lf 3227973) (lf 13153894436) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 1062950674377408548) (lf 1335429)) (node (lf 56628003282983) (lf 864783491727163408) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832771269) (lf 105558888153140) (lf 14832771269) (lf 14832771269)) (node (lf 16040943791) (lf 909832140035276850) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3383707) (lf 127555697705016) (lf 13624270987)) (node (lf 59926403915789) (lf 9297915703657241051164) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327672045651) (lf 1135012667535917120) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023669) (lf 1099000918181838922) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 107213658701864) (lf 9002956965054864048184) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 819747494782468136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450695248) (lf 860280996711710732) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 7674737322161552801800) (lf 2105583) (lf 2105583))) (node (node (lf 10478164982626875817996) (lf 105558753935395) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1153027620231119008) (lf 837764094328520748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175145191) (lf 122609103093796) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 115458653700116) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 93469628776486) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 864786790262095888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 138546787385396) (lf 1695823) (lf 1695823)) (node (lf 141303419347177) (lf 936849883938816056) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95118293049477) (lf 92369915805712) (lf 129755660517446) (lf 95118293049477)) (node (lf 855780147877691534) (lf 85767544537116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 1135026961187029076) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1044956066809110620) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659591) (lf 94568939438124) (lf 8117504250012521594950) (lf 5838659591)) (node (lf 1515703) (lf 8855274917277769089064) (lf 1515703) (lf 1515703)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 91268860657676) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 113260637093966) (lf 270351) (lf 270351)) (node (lf 5839118407) (lf 1135001672419541036) (lf 5839118407) (lf 5839118407)) (node (lf 16846266603) (lf 1062940778773078054) (lf 16846266603) (lf 16846266603)) (node (lf 3457327) (lf 8707691946493453205524) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 8560172046994641551398) (lf 4764803079)) (node (lf 128105521160359) (lf 102261024309264) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125265038) (lf 1080963973644025910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 1004418178778546244) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 13086933008) (lf 134154512400466) (lf 13892706439)) (node (lf 133603213598867) (lf 8855301932278463594524) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 9127100424) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 100066497314868) (lf 12416360585) (lf 12416360585)) (node (lf 16845856939) (lf 92365419888680) (lf 16845856939) (lf 16845856939)) (node (lf 7852564549) (lf 882786897200971796) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 8117396131735627300876) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 6443139139) (lf 1826971) (lf 1826971)) (node (lf 7047094341) (lf 819750796135940142) (lf 7047094341) (lf 7047094341)) (node (lf 13429734148749317144620) (lf 13154902084) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440955) (lf 801731996492808228) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1140924421) (lf 3506545) (lf 8117396148228301717546) (lf 1140924421)) (node (lf 90068884478223274941366282) (lf 138546787287056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 8043708263219759530048) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724904574675183108148) (lf 1044943972181205062) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 7674728341350577111096) (lf 3422724115)) (node (lf 11363716797751741530132) (lf 774711498374479912) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839366271999406669852) (lf 1004413776705437704) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549869) (lf 115457848393736) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361547) (lf 138551552344116) (lf 10537361547) (lf 10537361547)) (node (lf 138551351525532) (lf 837764092583641132) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040927463) (lf 1062954525352886292) (lf 16040927463) (lf 16040927463)) (node (lf 3178773) (lf 936830091722522644) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 138549404860512) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 1080959575597416494) (lf 15772278987) (lf 15772278987)) (node (lf 15906676909) (lf 14967079004) (lf 15906676909) (lf 15906676909)) (node (lf 3162439) (lf 14093533220) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1098986069003108388) (lf 1335431)) (node (lf 56628540203047) (lf 981877083783626768) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771213) (lf 1135012667535654964) (lf 14832771213) (lf 14832771213)) (node (lf 8855513644349823500462) (lf 1004418177570586674) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 10939293712) (lf 111063828348996) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 6862963500321660567580) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135158293) (lf 1080977167783460942) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023609) (lf 990906280049344592) (lf 2023609) (lf 2023609))) (node (node (lf 46732801187861) (lf 1080956280485314600) (lf 9003056044246666379320) (lf 46732801187861)) (node (lf 1515577) (lf 92364614303784) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450596896) (lf 9396019212) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 8707800026287440527368) (lf 2056431) (lf 2056431))) (node (node (lf 10537361549) (lf 107215269314624) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 864785692227010604) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 122609640030244) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326245) (lf 134150351650836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 111061815083046) (lf 2483200005)) (node (lf 31338833174565) (lf 113254932578320) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 7600923349557583544374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 990893079467360312) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774704907278172292) (lf 107214061027344) (lf 120959835799626) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 1134992876326256668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398212635) (lf 119853210615894) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266875) (lf 5460866824533992112136) (lf 8255266875) (lf 8255266875))) (node (node (lf 1499287) (lf 1080958479508570156) (lf 8117513262709334491216) (lf 1499287)) (node (lf 1515689) (lf 8043645199630836695080) (lf 1515689) (lf 1515689)) (node (lf 1925315) (lf 1062972117002059788) (lf 1925315) (lf 1925315)) (node (lf 2105597) (lf 101164465455116) (lf 2105597) (lf 2105597))) (node (node (lf 778267) (lf 981897979403911246) (lf 778267) (lf 778267)) (node (lf 127007486173319) (lf 981879283209945132) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943787) (lf 1004410480452206634) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 8560172037099036901396) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 8560280133385698639910) (lf 9597689991)) (node (lf 127555698237606) (lf 981890277923356688) (lf 127555698237606) (lf 127555698237606)) (node (lf 7583965263) (lf 864793389479493690) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 1062957271447494724) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361898505) (lf 13087014928) (lf 129757942218856) (lf 44531361898505)) (node (lf 1089973376418857106) (lf 927827291588378652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1810525) (lf 860280996443275272) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 1044909887320260616) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319049) (lf 105557613084724) (lf 1319049) (lf 1319049)) (node (lf 12953542829) (lf 9298140890235679752232) (lf 12953542829) (lf 12953542829)) (node (lf 16443580645) (lf 909832138022010900) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 7305793435686459179020) (lf 3211529) (lf 3211529))) (node (node (lf 1564815) (lf 138549404860500) (lf 1564815) (lf 1564815)) (node (lf 1477237857751449668) (lf 864786791604420654) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 139104396091627) (lf 14966898758) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 936839987327189028) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342520453) (lf 3309941) (lf 108863597101106) (lf 11342520453)) (node (lf 129204361732267) (lf 1135026961187029008) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618214931) (lf 105558888316992) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 1099000917913403462) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 89620667432988) (lf 9002893914660080746552) (lf 5570453523)) (node (lf 65424767508519) (lf 7600833269868454576168) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353243) (lf 945830694914506760) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 134149546344456) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 107214598307894) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 94563771777068) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 1099000914557960212) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 1098959680723779604) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 756690501989793808) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 9298140893534214635566) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 15839256684) (lf 7584211051) (lf 7584211051)) (node (lf 3162443) (lf 16375513124) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90119) (lf 3342667) (lf 1044932977064558628) (lf 90119)) (node (lf 29139809902597) (lf 85768349646864) (lf 29139809902597) (lf 29139809902597)) (node (lf 14027415693) (lf 1080963973643681844) (lf 14027415693) (lf 14027415693)) (node (lf 7449927727) (lf 16376389748) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885902347) (lf 3375485) (lf 134152364916786) (lf 2885902347)) (node (lf 8633859947400709554314) (lf 756690502795198492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361344659) (lf 105559559422016) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 1004418179181199434) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 92369915904040) (lf 9002902921859335503928) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8855211866882985787432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1062924286098661384) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 7748461248061741924360) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 102265520816186) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 7084369473998944649260) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 1826852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 93468420816916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3408215) (lf 990907372917112868) (lf 1335443)) (node (lf 127005338443943) (lf 819749693805658128) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611341) (lf 6443139124) (lf 15906611341) (lf 15906611341)) (node (lf 13577312605488510992464) (lf 1099000916571226162) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887580933094851559428) (lf 107215269134371) (lf 129755526299716) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 8043555121041219354652) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509879364) (lf 1080977167783559246) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007225) (lf 1098992671106433104) (lf 2007225) (lf 2007225))) (node (node (lf 83418980840616371454885892) (lf 819749701120606252) (lf 8707800059272789360708) (lf 83418980840616371454885892)) (node (lf 1405154423445291048) (lf 1134999473396023336) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 106994141370981130044981282) (lf 882782499154460684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 7674512144379207122956) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 105564055797824) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 8043708252224643252268) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 134155384815652) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 7231952420594004721684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 134151559610406) (lf 13221568645)) (node (lf 57727112241161) (lf 138546787024912) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858267791) (lf 981884780365381686) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 105564055535632) (lf 120960238452816) (lf 5301739535)) (node (lf 63225878470707) (lf 837755298235498524) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 1135026961187078234) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 8559919828922833928200) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237141) (lf 864786796906020910) (lf 9003056058540317540434) (lf 1237141)) (node (lf 11585104751532957909034) (lf 927833888658145320) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315726437) (lf 9932890132) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 115458116829196) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 9298239971626505338924) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 1062942977796333610) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 9002947938064399990804) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3260781) (lf 111062083518506) (lf 13355835527)) (node (lf 1400875) (lf 981897974504865808) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 102261024522298) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 909835982755938374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 756694358065217564) (lf 8117396152626348228658) (lf 10035389073414974177288)) (node (lf 29140480991253) (lf 1134992876326518812) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398294557) (lf 828737104602660872) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599021) (lf 93467615510536) (lf 16980599021) (lf 16980599021))) (node (node (lf 1946378259) (lf 119857706909748) (lf 1946378259) (lf 1946378259)) (node (lf 16980074653) (lf 6715398563727063498796) (lf 16980074653) (lf 16980074653)) (node (lf 1099008067021611204) (lf 1004417076045676564) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 9003001976861882023948) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 138551552344150) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 927837186387722286) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 13960208464) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 990885382684229668) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 936849882931986468) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 92362466721808) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15906611403) (lf 1080966172666970164) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3506557) (lf 114361557975096) (lf 11476770955)) (node (lf 24741897609229) (lf 8043537106642709839900) (lf 24741897609229) (lf 24741897609229)) (node (lf 1089990970752647314) (lf 8855419045659984740416) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 1062960575552520266) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 878307491728326696) (lf 9002947957855609290808) (lf 14161436819)) (node (lf 101717107859607) (lf 7600842277067709333544) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 7305793433487435923464) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10477894764999764770828) (lf 1135009371618508858) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320504) (lf 819749696624312364) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258153) (lf 108858027065380) (lf 7047258153) (lf 7047258153)) (node (lf 3473695) (lf 108861583835156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3539287) (lf 1098999263142838308) (lf 872488965)) (node (lf 127005875364007) (lf 94564442800144) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472298791052) (lf 119853210615860) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 132507192107241) (lf 1004411580903374904) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652997286160605188) (lf 138549404860483) (lf 115462009143366) (lf 9887652997286160605188)) (node (lf 131403384971431) (lf 7084333436405832597532) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672326) (lf 6443155540) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153056760913526968) (lf 1062964968028889170) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 85771907383428) (lf 927836092177694764) (lf 9003002007648207601732) (lf 85771907383428)) (node (lf 12953526455) (lf 819747497601056808) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 1004413776973873164) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 936825693676011532) (lf 2105473) (lf 2105473))) (node (node (lf 14832345229) (lf 1080971125838446656) (lf 14832345229) (lf 14832345229)) (node (lf 15369543813) (lf 981879282807242796) (lf 15369543813) (lf 15369543813)) (node (lf 7181262891) (lf 882796792805621798) (lf 7181262891) (lf 7181262891)) (node (lf 3457325) (lf 7748461254658811691028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 8117396146029278461990) (lf 882786900221427845)) (node (lf 57728185999369) (lf 1080963973643681808) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 100062001283126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896979) (lf 936856481008582724) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 113262784528400) (lf 120960372670546) (lf 11745222795)) (node (lf 102816619585683) (lf 864776896133988380) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 860264503768612872) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 6789068426640514777096) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805747849) (lf 95668451147822) (lf 10805747849) (lf 10805747849)) (node (lf 12550824091) (lf 92365419872296) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 860288693830090772) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 134149814779916) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 119857706909780) (lf 1269911) (lf 1269911)) (node (lf 7047094343) (lf 95663954493486) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930605) (lf 12819300408) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277113) (lf 9003001981259928535060) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122313) (lf 3408241) (lf 127554758180906) (lf 1122313)) (node (lf 58827831877675) (lf 119852807913488) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174948559) (lf 1080966172667281466) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 1004417079401119814) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 837759151358033948) (lf 9002947954557074407474) (lf 1204243)) (node (lf 64325255864357) (lf 1080949679992864796) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057693) (lf 1004410478170505224) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 108860778528776) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959644171) (lf 131952334995508) (lf 3959644171) (lf 3959644171)) (node (lf 16979959965) (lf 8043564137036567134252) (lf 16979959965) (lf 16979959965)) (node (lf 7986798663) (lf 1004423673115541524) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 828743699055018004) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 1135026963804553306) (lf 1319069) (lf 1319069)) (node (lf 12175328519691862294538) (lf 95663283666990) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091565) (lf 14966997074) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260741) (lf 13288128548) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 945863679390810148) (lf 1597573)) (node (lf 30239321546759) (lf 927833887449874448) (lf 30239321546759) (lf 30239321546759)) (node (lf 15906513093) (lf 981890277923356724) (lf 15906513093) (lf 15906513093)) (node (lf 16040911055) (lf 909824987639660594) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3408255) (lf 129754720993336) (lf 11476885643)) (node (lf 1351139264859291660) (lf 6420241642551826022428) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51132995624981) (lf 9298239982621621616704) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896633) (lf 945870283775557712) (lf 16577896633) (lf 16577896633))) (node (node (lf 46731190509587) (lf 981877088682983464) (lf 8560280143281303289912) (lf 46731190509587)) (node (lf 9076653869361651925142) (lf 837761893560385576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600452128) (lf 765688908842614796) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 8560181037701221892104) (lf 2105567) (lf 2105567))) (node (node (lf 10478164980977407000588) (lf 105564055699520) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 8855274919476792344620) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 114355585286180) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 120956211920916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 97867675353126) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 95663149137936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 1135039055815114804) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057856721) (lf 1004417078461595704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10537246853) (lf 107213658325008) (lf 134153707094086) (lf 10537246853)) (node (lf 1071961176664260774) (lf 981870486713958428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 131948912312404) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1062970465587028060) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 981879287706239020) (lf 8560226107782356140102) (lf 5838921751)) (node (lf 12953526441) (lf 7600923341861002149928) (lf 12953526441) (lf 12953526441)) (node (lf 1892547) (lf 990868890211549196) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 93467883945996) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 113262784577614) (lf 778273) (lf 778273)) (node (lf 5302181895) (lf 981879282807259180) (lf 5302181895) (lf 5302181895)) (node (lf 15906726091) (lf 1099000915765919782) (lf 15906726091) (lf 15906726091)) (node (lf 3506479) (lf 9002839851673342902292) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3228003) (lf 9002893904764476096550) (lf 2617434119)) (node (lf 128104447402121) (lf 927847081589604368) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 1135007169977778230) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 990899676537126980) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 119857706909712) (lf 127558113624156) (lf 13892968591)) (node (lf 837769598262853778) (lf 9298023790048298139676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675162) (lf 74773166325768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 801715503818375176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220745) (lf 102265520603188) (lf 1220745) (lf 1220745)) (node (lf 16845856923) (lf 1080956277062549544) (lf 16845856923) (lf 16845856923)) (node (lf 7852564517) (lf 1004410478975811604) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8560117989505461846028) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 13087014996) (lf 1237135) (lf 1237135)) (node (lf 5436383241) (lf 7600896323561772761134) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314407980) (lf 13154115652) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506491) (lf 828753594659684388) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2751602697) (lf 3539313) (lf 8707854088174666743850) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 6443155472) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834460741651) (lf 927847082797678656) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676543674628493180980) (lf 1062958376529264710) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 89620667334684) (lf 7748515317645549535288) (lf 5570207763)) (node (lf 11363716797751741415444) (lf 6715389554328785485864) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12839492374438441861148) (lf 936853734980976648) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980549853) (lf 120955406614536) (lf 16980549853) (lf 16980549853))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 138550948757660) (lf 864785690750517292) (lf 138550948757660) (lf 138550948757660)) (node (lf 16577798375) (lf 1062930883168428052) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 945837291111481364) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 138551552344160) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1135002771931168814) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 15570821224) (lf 16980484269) (lf 16980484269)) (node (lf 3211591) (lf 14764703780) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1098987168514752548) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 92365419511824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906513037) (lf 113255335444532) (lf 15906513037) (lf 15906513037)) (node (lf 1974385) (lf 1044940128856637490) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 92369916026920) (lf 114362363281476) (lf 1155085)) (node (lf 15906218125) (lf 7084324429206577840156) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045637) (lf 1135020364117213262) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248985321) (lf 990906273606893648) (lf 17248985321) (lf 17248985321))) (node (node (lf 10182836931262867980292) (lf 1080971124227833896) (lf 9003074058645175894072) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 92364748521512) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 14966423564) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 8560280116893024223240) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230797) (lf 981890277923356707) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 8043645201829859950636) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 120952655151140) (lf 15638241449) (lf 15638241449)) (node (lf 3162407) (lf 7231925398996240449556) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 114360350015526) (lf 4630683653)) (node (lf 22542605918217) (lf 5637570576) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 864791189650931766) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 1044936275599810616) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 10939170832) (lf 127556905664586) (lf 1171471)) (node (lf 1466419) (lf 7084369465202851627036) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 1135026961187029078) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 630578717038575624) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 1135001675037114412) (lf 9002956978249003581520) (lf 12282159251)) (node (lf 1531963) (lf 864783493874843688) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 107761535320076) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 113260637192270) (lf 188431) (lf 188431)) (node (lf 126457663250626) (lf 8855419034664868462636) (lf 126457663250626) (lf 126457663250626)) (node (lf 16846250187) (lf 891817740988891178) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 9002893894868871446548) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 97867943788586) (lf 10134560903)) (node (lf 127554691580040) (lf 105559559241744) (lf 127554691580040) (lf 127554691580040)) (node (lf 5436465169) (lf 8855301948771138011194) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 1062972120760156228) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 131952334995472) (lf 134155988795496) (lf 18143082815497)) (node (lf 8929061901273685835922) (lf 85767679016988) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 12818907144) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025499227553884) (lf 1098953083654012936) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1515681) (lf 107215269134388) (lf 1515681) (lf 1515681)) (node (lf 12953542813) (lf 1080956277062631464) (lf 12953542813) (lf 12953542813)) (node (lf 15638241477) (lf 909808494965243924) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 8560172032700990390284) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 10939531350) (lf 1826959) (lf 1826959)) (node (lf 1477224662940811272) (lf 864786791738638382) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175177963) (lf 13557555274) (lf 16175177963) (lf 16175177963)) (node (lf 3408193) (lf 990883183660941348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 3252619) (lf 114361155321906) (lf 92368171745412)) (node (lf 102816082649227) (lf 131948912312336) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 981890277923520576) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554908754148) (lf 936859785985917002) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 107212853477404) (lf 7674737348549831868472) (lf 10134659219)) (node (lf 30239992635415) (lf 774711500521963560) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 1004418174752014344) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 9002812823478508863496) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 981879282806980652) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 122606686879780) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 91269397528596) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 774704900767711248) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1080959575597514798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 15838576735) (lf 7584211047) (lf 7584211047)) (node (lf 3195211) (lf 882803388063301668) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 882806686598234148) (lf 155659)) (node (lf 88255274414894044227608610) (lf 1080949679992307728) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14832722117) (lf 864793387331960884) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 860288695843356722) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 3391869) (lf 107764488110136) (lf 5033517067)) (node (lf 8633913990596238000266) (lf 7084306414808068325404) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133055538421954) (lf 1080969471202082880) (lf 133055538421954) (lf 133055538421954)) (node (lf 2023667) (lf 990902975072010314) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 819747502097350696) (lf 8707773031077955321912) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9297933724652820332584) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794719) (lf 1062972116733624328) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 8117396129536604045320) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 102265520832570) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 7600878308063751618604) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 122607492284452) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 97866467393556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1098993765584617508) (lf 1597587)) (node (lf 100616656707719) (lf 837764092583575568) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970472298791108) (lf 131948912214068) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577380161132323242064) (lf 882806688410271800) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652990688889487364) (lf 105564055560256) (lf 134153572876356) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 774704904257503260) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509879316) (lf 1135020364117311566) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105577) (lf 1099000918584492112) (lf 2105577) (lf 2105577))) (node (node (lf 10182981059645553156100) (lf 837764099630121004) (lf 8117513256112264724548) (lf 10182981059645553156100)) (node (lf 1405158271937314856) (lf 7084369471799921393704) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1892581) (lf 1004410478438940684) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 9395535884) (lf 1958111) (lf 1958111))) (node (node (lf 10537312397) (lf 107215269396544) (lf 10537312397) (lf 10537312397)) (node (lf 1613893) (lf 927836087681400876) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 12819152934) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 7305739396888977145876) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 7231952430489609371686) (lf 10000375941)) (node (lf 31338833158153) (lf 864791188308672528) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967695) (lf 100062001266742) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986913395) (lf 1004411581708681284) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723147) (lf 105557613084688) (lf 127557308317776) (lf 5301723147)) (node (lf 92487031319406406334308386) (lf 837755299040804892) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733439131) (lf 1135039055815114848) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 666607514057605128) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376969) (lf 878307492130979886) (lf 8707908158857985982556) (lf 12416376969)) (node (lf 11585104751532957909018) (lf 8855364989270316662824) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 14966489108) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 120955675049996) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 5436399685) (lf 819750793317351470) (lf 5436399685) (lf 5436399685)) (node (lf 68727060930667) (lf 1062972119015325738) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 8117513229723985657876) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 114360618450986) (lf 11208417415)) (node (lf 32438747504683) (lf 113256140750864) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223377) (lf 1080966172667183162) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728588) (lf 774708756574732316) (lf 8707691962986127622194) (lf 10035389081661512728588)) (node (lf 64324987412517) (lf 85768350122012) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 1004403881100640264) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 97865662087176) (lf 16980599005) (lf 16980599005))) (node (node (lf 3959660571) (lf 10939531316) (lf 3959660571) (lf 3959660571)) (node (lf 12953428125) (lf 6862972516317008347180) (lf 12953428125) (lf 12953428125)) (node (lf 1892455) (lf 945837291984273428) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 747678904554389524) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 119857706958938) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 927837186521940014) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 13959422032) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 11945787428) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 990893079265738788) (lf 1138821)) (node (lf 1368103) (lf 819747494782369808) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 927847081589604404) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 891817741525762098) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3539325) (lf 115461069619256) (lf 13624254603)) (node (lf 59926403964965) (lf 756690505747988508) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089990970752647314) (lf 9298140903429819285568) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 1062960569982378058) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 927833893154439208) (lf 8117513249515194957880) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 783718699776720936) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 122604942032908) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 7674728314962298044424) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 927847087293972544) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 8855256905078282829868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161833) (lf 122608834625572) (lf 7584161833) (lf 7584161833)) (node (lf 3490079) (lf 111060607123476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1062977062656868388) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 1080958476085461008) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970471896088716) (lf 1135026961187029044) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507192107217) (lf 909828286174543928) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537246859) (lf 89620666875920) (lf 120959567364166) (lf 10537246859)) (node (lf 131403384971407) (lf 783712103512260636) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 119853210615892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 1062972121699680338) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 94568939421740) (lf 8707908145663846449220) (lf 1237015)) (node (lf 12416639145) (lf 7084387486198430908456) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 936825694683004940) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 990868890009763852) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 1135012670153392192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125357547602052) (lf 94564443127852) (lf 125357547602052) (lf 125357547602052)) (node (lf 109412288176133265261412394) (lf 1004417077253636134) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359023) (lf 8117396136133673811988) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3514795) (lf 8560118003799113007142) (lf 1105927)) (node (lf 10920940896786378440712) (lf 864793387331960848) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8191291231262545068174) (lf 981884780768084022) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896947) (lf 1004417079266902084) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 10939432976) (lf 127557442535506) (lf 13892706443)) (node (lf 133603213631667) (lf 8043645193033766928412) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407790235) (lf 630578720997998600) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 9002677715489687502856) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458901) (lf 107214061436974) (lf 12416458901) (lf 12416458901)) (node (lf 16845856947) (lf 1080956277062533160) (lf 16845856947) (lf 16845856947)) (node (lf 7315693637) (lf 828743701672427540) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 7231952416195958210572) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 6443139107) (lf 1269903) (lf 1269903)) (node (lf 5436399625) (lf 7600878309163263246382) (lf 5436399625) (lf 5436399625)) (node (lf 68726792429613) (lf 12348809272) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359035) (lf 9003056024455457079316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541129293831) (lf 3457393) (lf 129753781469226) (lf 22541129293831)) (node (lf 32438747488267) (lf 6443139088) (lf 32438747488267) (lf 32438747488267)) (node (lf 16107839694) (lf 1135009369001033786) (lf 16107839694) (lf 16107839694)) (node (lf 13724936101522781798452) (lf 1004418178912763974) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 9003056040948131495986) (lf 1543675923)) (node (lf 64325255864341) (lf 1134992876326617116) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556701) (lf 891817738707189768) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050861) (lf 111059801817096) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107389979) (lf 131948912074804) (lf 6107389979) (lf 6107389979)) (node (lf 105565599924380) (lf 783720899605282860) (lf 105565599924380) (lf 105565599924380)) (node (lf 7986798631) (lf 1044940126843371540) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 882786895388770324) (lf 3490065) (lf 3490065))) (node (node (lf 1581217) (lf 131952334995552) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385788735498) (lf 981880382318870574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 14765514844) (lf 16175177901) (lf 16175177901)) (node (lf 3293509) (lf 13556596772) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1044942872669356068) (lf 1138823)) (node (lf 56628540153895) (lf 92364614205456) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027366541) (lf 105559559241780) (lf 14027366541) (lf 14027366541)) (node (lf 16040911023) (lf 1004413779524010034) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3506559) (lf 134152767569976) (lf 13624369291)) (node (lf 11611234445) (lf 774704901304713244) (lf 11611234445) (lf 11611234445)) (node (lf 64327135158341) (lf 981897974504915022) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023657) (lf 945870277333106768) (lf 2023657) (lf 2023657))) (node (node (lf 29139004465157) (lf 92369916264488) (lf 8707854095871248138296) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 864783491727261736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1004396184787566604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 8117504215927661133832) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875768844) (lf 107215269298240) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 565315) (lf 7600923344060025405484) (lf 565315) (lf 565315)) (node (lf 15638257833) (lf 122609505796132) (lf 15638257833) (lf 15638257833)) (node (lf 3260709) (lf 127553281785876) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 101166210285606) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1080959575597105168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 837769591886659638) (lf 61028331806791) (lf 61028331806791)) (node (lf 141303419347153) (lf 945857083193573432) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11610988677) (lf 94568939094032) (lf 114362765934666) (lf 11610988677)) (node (lf 1071961176664260750) (lf 85768349843484) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978131) (lf 138546787385428) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332443) (lf 1062977062656868447) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237139) (lf 94568939520044) (lf 8707800060372300988486) (lf 1237139)) (node (lf 12953526441) (lf 864783493069537320) (lf 12953526441) (lf 12953526441)) (node (lf 1892515) (lf 1044912086343999500) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 8117333081340843999244) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 113260637110350) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 94564443144236) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 12819185706) (lf 15906726059) (lf 15906726059)) (node (lf 3522863) (lf 7748515297854340235284) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 8560226090190170095654) (lf 4764917767)) (node (lf 128105521160329) (lf 105558753935376) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 864793388674187322) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1004423676336767044) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837190347636870) (lf 119859854393360) (lf 129757136912476) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 927827290783072284) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029609626) (lf 122604673597448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 828737101985251336) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1515669) (lf 105557411659811) (lf 1515669) (lf 1515669)) (node (lf 138001260109979) (lf 981877084186689576) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 891794096455729172) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 8707691942095406694412) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 131952334995540) (lf 1564823) (lf 1564823)) (node (lf 7046995977) (lf 837765193840148526) (lf 7046995977) (lf 7046995977)) (node (lf 13429788191944845590572) (lf 14966882372) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522875) (lf 882796790993436708) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3178869) (lf 101167015591986) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 119853210615824) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026200147) (lf 8855365002464456196160) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936101521842143284) (lf 1062958370959122502) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5570224147) (lf 981874339434151964) (lf 8117450199120411656248) (lf 5570224147)) (node (lf 1499191) (lf 6862963506918730334248) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 936823495659749384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980484317) (lf 127552476479496) (lf 16980484317) (lf 16980484317))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 14698127515) (lf 14698127515)) (node (lf 138551351410844) (lf 927836086473228332) (lf 138551351410844) (lf 138551351410844)) (node (lf 15638257863) (lf 1062972117538930708) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 990873288056274964) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 95663954772014) (lf 14698504331) (lf 14698504331)) (node (lf 9298240007368016167084) (lf 15570108511) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424585) (lf 15570108452) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 990906273405468708) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 1080956277062172688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 113256140750900) (lf 15906611397) (lf 15906611397)) (node (lf 62129722695761) (lf 1044932977064927282) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559947) (lf 94568939282476) (lf 115461874925636) (lf 15944059559947)) (node (lf 129753983303820) (lf 7600833263271384809500) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995510293) (lf 113256140816462) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 1044949469739343952) (lf 2105589) (lf 2105589))) (node (node (lf 10182981046450943836164) (lf 1134999476013858856) (lf 7674737355146901635140) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 981877083783725096) (lf 31339772813353) (lf 31339772813353)) (node (lf 942181) (lf 801717705861644300) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 666609713080860684) (lf 2056383) (lf 2056383))) (node (node (lf 14832345243) (lf 981890282822516800) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 864785692898099244) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 127550328922148) (lf 16175145129) (lf 16175145129)) (node (lf 3211559) (lf 7305712375291212873748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 120957419880486) (lf 4630814725)) (node (lf 57727112241189) (lf 119852807651344) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967755) (lf 864791189785149494) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 1062950674377728056) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973579) (lf 100066497314832) (lf 129755928952906) (lf 1140973579)) (node (lf 32439284441139) (lf 819740899725983772) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 131948912312406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 76974940848136) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 1135014320024813612) (lf 8560280156475442823248) (lf 12282159239)) (node (lf 32439015923739) (lf 8855301938875533361192) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 81370236092436) (lf 1990819) (lf 1990819)) (node (lf 2105585) (lf 108861046964236) (lf 2105585) (lf 2105585))) (node (node (lf 778255) (lf 113262784675918) (lf 778255) (lf 778255)) (node (lf 113263053914246) (lf 9298140892434703007788) (lf 113263053914246) (lf 113263053914246)) (node (lf 16846250155) (lf 1004411579963850794) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 9002902902068126203924) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3506539) (lf 101166478721066) (lf 11208302727)) (node (lf 1044936279962468488) (lf 1080969471201902608) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192783) (lf 927843783457488954) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 1098986074036666436) (lf 16846315731) (lf 16846315731))) (node (node (lf 44531361882121) (lf 131954482479120) (lf 134156257230956) (lf 44531361882121)) (node (lf 31339638579237) (lf 981870486714220572) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 14966390792) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 91268592222216) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1515657) (lf 113260637044788) (lf 1515657) (lf 1515657)) (node (lf 16980123835) (lf 1134999473396383784) (lf 16980123835) (lf 16980123835)) (node (lf 16443613413) (lf 1004413777510744084) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 8560181039900245147660) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627507527822) (lf 13087014998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857751449608) (lf 864786792409727022) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 132507057873069) (lf 13556768842) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440961) (lf 1044926379994693668) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3449251) (lf 120958225186866) (lf 1138699)) (node (lf 129205167055019) (lf 138546787385360) (lf 129205167055019) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 105559559405632) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 936859779543466058) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 7748524324844804292664) (lf 10403094675)) (node (lf 65424633258023) (lf 774711500656181288) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 990866691188293640) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 7231952413996934955016) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 864793393975787578) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 94564442865708) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 122606955348004) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 7231871355800711905300) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 85765396856848) (lf 1466531) (lf 1466531)) (node (lf 14027415749) (lf 864791188308672564) (lf 14027415749) (lf 14027415749)) (node (lf 7584211023) (lf 15839518828) (lf 7584211023) (lf 7584211023)) (node (lf 3244363) (lf 891810587452260388) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p33172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x123a8cdc397233546ae2a891aaa39b0dec8e65183870e460a92fc55d22d9458627f9160856b0e1c15a42bb870e0aea22ac51108a90a060fe8280850b07f4142428383fa0a0a268c50f09a10ff61d183fca2b307fc8ac444f8a22113a226c5110899114e288845286270e141894317870a0c5a18cc3850631121e1d2848686b30e0c1ac423583f608d2118c1fb046108de0fd8236850f07f414351558122455216ac1ff05a90b660ff82d889130e94244422f83f608ba1e1c3a107850c461c28310862b0e1418a42dd83fe0b7216bc1ff05ad0b6e0ff82da851307f414443c187420f021dec3a107790efe1d083be891b0e94246515b8c1a456a26cc50f09b1135628784d489a7143c26944d78a1e135a1e2c3a1078941461999050a4570e94915521b83fa486a8e2c1ff238949762ad8f82a4b7183c32052599ff61b547fa478b8f16070292bc19903bd1de6421877902451e8e43f87a290571f24427882a8f8b21fc3e24f838c1e18ea7bfcf7f1f054956903887aa4a7018c9248232a4a316042bc86aca49f176c2f28540a49b1cac15881de878b01ac2c183c4a49707fc36286bf05b9492606880cd0051491e29a801d046541461c2868b02760c527c0c5070e72145a245c3a509153dfe7bf8f81094641427bfc49b092e3dfa922c4eb246d490e0f1924182ce0642893c49b224d44a6251849b225148fe0f2885103221e1e3f38786a46f07ac91b523d82de1af423984bea47747640c7451b8a0e146a1d7c045075d450e30586090a8144b61c2813b0621321e6408c8708e6323282ccfcd225a12648a150558e221c6437c448b8cc6122a7c1cf8320b2126482a5239a14e3e6c24c90d28917043424552378a0e1ce428b91d1072148d61d185c10a81070e0e181cd02c11ea63ec87a8a467072c0ec8160a463040c246522fa45248b602f8234a457143c24352298b0215f439542c983f20b22913c1ed02c148961d281030915488e24f84992049472639e91c8a4430e94245475d90861d7290fc13b062d48761d08577078145be0fd857904611ebe8b787ae8c9f030c154456f8ade193c17f8525043e1d6442d521b8b82026414342b9870e0ae290cc2b5242f185c3098540a42b07dc04082748f4b0a443d2443f87fa10fc21851fb8b4e07dc04091fb04ea45f43af52138706195432c8358a2ef0e6c2d69177241d484601c920ca41f07dc0438274a41b153c1d547a58a9e169c1cb81f7010200e413a87a507551fbe42187eea41703d401d82f10936465c904d18f0245481e4218778a3830e5c0c5919b23821fc43bdc7d90ef545762c1915ca40b046c0c852038c020dfc06182a690db221c444886ca40318042e68626a3ff1ccc1c751fd8a0e1cd42358518a3f702048d851f9a2fa1e428fbc7b90ee547d68f0873b0e5547ce1d08511078947c604382728f7322043dc448f821a123a181c37d060545261bc9148a3df00a48b282d1062947b63ed91eb91261eba8f4cf69047a3df28f3c84723cb22243bf51e3a2de201a8f0c6c10d7e15028efcff1207a08f477851dd8b72186a119c1fb046545760fd915c87270e043a0832d0725476e1c08392a3b306e407351d782d213028eac6010c51114628880d508a1474e28381eb229214648e8c7e3109b213c42651cf86fa0c848a451cd8d7a05bc1a351cb87061b348e4c6090e55471e28783830d9e1caa8e2c663021a0b628e1c6530d1215028d6c525235a175a8e0c2e9094603cc09251bf8a96082a3adc79311061d6a8dec60f0c7d46ee362872aa3731cf437c51b790c61e528dac24b041146ce36a85d6a36300b406f80a6a35f14948d6c8611102214a8d5c1f3006e0a4c10651a98b4a174a8d3c5a70522174a8d2c35103bd468e3f5886390fa218a8d0c1a301751e968d087a48ea31d4443c86748ff71fec8d0c8810fd1467e3fd88810f2146760a6814103bd466e2a9803d09460eaa319c6330c5a1caa8ccc49b01ea04928cbc55505e208328cac1e50382145c3c488931089464e074888711121daa8c8c125231f1e5c3bbc8690eed4636055918b8ff622043af51898d221a74395518788da4616306863ea307183c15c51818d8613528bfc08d0175176634b86a70e5517562ec851d0ba9190e0a181de8c7b18f4389864281ff16942eb40fd81fe03f40ef517b8f72220443b44518c32114215bc387056d45e6288861908a945460ff91508f43144422847598eb21e828b7c89310d51fce44087fa8e8f1d1c3f940dba2f645e406d803122dd45f644087a4a2f300b40188f2690bb169c8bc48178ea2205a3a5c74b10b91fd63a587f4a2f700cc0188feaa2f321842eb517787d645d63aa87a6a2e7175c8b8c7fb11022182401c1011d791e7e441879e85670e1c15947558eaa200a8b7c4171fe11e76440879ca2db0e7c1d7516b820604b28b4c0eb22cf212c3b6c8710ed9459609f813d0051458e09c813700514586361817709a9457e06180e8a2bb01ac11a515b8a1e11b41f8845087230de41c8515982020b62837cf35052641ba8abcf271ff20a447f1515583f60aac140515385263d328a8c1010cb20b628a7c1fb003a14d411b514d893a1244889420983e608228a5c1fb0a660b3c11b4f1f80c6019c0ef4ebd808e04b275dcebd1d7600b40188f1e9d773af476380371d753af6017803500763af28a4c1eb071d) (ReplayFast.packedGroup 6 0x48f407547898eda1e22404c83110114d1e4358626a68b163c03a9278a67b18040618845109647ac3b6886f24064cf407353438ece219a9a0c6070871197632e872aa67f181c153533d8522189a99dc74b0f254ce63f1884d0a354cde3aa878ca66b00e405553338e8a1e4410653318e660e42997c1e10c0a4ca2996c0c301cd4cae30c92daa65313b43988518a64f212c437876d108a47ac061860123aa193c12280e8a64b1ad41a453238b6e0a0a990c56322d94c7e399931aa63b1d0c320531b87221b7498cc8690fb91fe63fc884aa62f04ac0948028a62b1cf494f531384ce0d22988c82709614c3e361930d82ee4ada946d28d0c4d4c2e2e2842ea4db1cd493691fca6130f8c21c530181464c0296cc73725b14c1e15982b90c260a1a982c79b0fe14c0e8b3851aa603030c13380e724064bfe8f58768a5fb07540b052fb84f6170a97cd165062d4bde18d8160a5eb032c21d52f389da4a82978c1e309da4b9a977c74325a54bb636784d8a5a707bc969416582ca0642950c1e508d6028c8fe92a1109606e43b680e6a5d717a42a052e98766474e342813509611a0e2f7863c8c0b1ad40b3837b09da1cc40f28507108a211c3e791e510d20d241a3819103261b7436d91d30102169c32580f30ba621848be87b910a609cc16486830c0a215a973c46b25394b9609d8314a53717fc94d52e3818a10ec1e88628a5c3030c96fc391254a039a169c6c902f20b4c1ac52dd8c024b6296dc277056d4b6695492d7a51e189a96ac82f0ef94b4e19a91daa5a31b743c3c787111d4b3e0b786bd06914b360c9927501cd4b2e0b784c0a59349b428c52c7a3b2064a962c60f0c714b0e2bc8232a5834a941c852bf82ee135a95ec5ff08714aee03a80e8a57305a427386b309814ade1f884d6a56b154414991ab256746dc2eb52a183ca4a82958c3f501354abe1f88450a5171ad48cb860104ce21ac8f587cf25160a9a956c8730c514aae1f8862b83021b3c26b46258c561bfc31252a983c64a9e39b8390a54b1dbc3f152a38e720e42950d1fd23ce064a94fc5eb230d4a7639c839123a2146294dc0c508714a660629266a52f21bc31452958d86135a949c5ff25230ecc21d528f8fca21d2946d2810a354a2e0dc8348a513017403e528782d21acc942c473097d4a0e28c9281909a21ca93fc60f056d49f630c82b6a4f7181c154527981d248f4314527781d649d63b68782a4e7205c3f652718d6612fa436c86d0db949be28b926d8dba49ae4348846a4d347f4933d16701d149961228ff68f531ea43c7405d80b601740ef52638ea61e32930c1ef23b545a6235916923f9494e0e08858a49b039c313923d8ee221d2917c60d0c71487e06280e8a4331834320520d9fd6154c7fd520b8e6213b428b5201892e3e2a8ffc86f0c4d47ee30782b4a3e31f5c42851ef821a198c16d51d7801a006409651d38db6153436e51cf870e493221fc3a3087d47261c291eea32b141c8ca51c1870a487a2b7c1f50add46fe1c39218a36707ec91751a183f6494a8cbc72f240145de2a691b291330de48e948978a1248f244ac29123f5224e36091c89123021c8bb464f86fe193a444c37923fd221e0f9920a91070e5c9064881807a470243fc5ad23e121f628491d690f300ec8cb487183e646fa427c739239d210e02091a0906b010403e42a786fe0a9a13ac1f704e909ce0fb827287df0e6c1f747e783ce457a28cc5070a310c161be8304843f07d410f421d83ea0872154c37f05510a961bf82a487d70e6c1f5430786fa0c1a1a2c37b0689082e0f9820a840f07cc103420d83e60832165c1f905950b1e0fc82c6871f0de41c7438d86f20e321c5c37907150eae1cb83aa87730e641dc447d873a11f2241c39d090511fe1ce847e8983142426044398a1a10e225ec50909791f963f387e48faf1f9c3eb47b78fce1eda3b8c7e70ee1070642781c08f0b213c3c2480f909e203a3ecc84f10691dbe427876e80171f64005479b8fb21e6a3b3c7d90ecd1ef63ec87bc8ea7210c3a9483f908620fa3b2c8430ec92066421881890df21c4437480d90e220323fcc8710ff11ece43887b28f5b21c43d6482190fe20823e0c87f0f81209e43f88268fef21fc3fb48699112221a418c8891061207e444881e8fa322243e847bf91121efa42bc89310ad1d5e4498756905f224c41748239126208a403c893100d1f3e44987ce8f87224c3e1485f90d221e241ec86910791f3643487cc907721f441d47ff90fa1ffa3b0c87d0ec11f2e44187ca90a72204429474591021d12409c88110251c3644c870c90b722543864859912e1c3242bc8910e1916be42f85ae8a4b215c292485590aa1492429c8530a491e3e42d85248f1b216429241c18f1e07023c4c78d03811d5e3c481c080171d5c00547538ea6002a3a7c74f00151d363a6800a8e931d2400547458e8a002a3bfc1e50a0e146442388890efe059c0c888870d6a1b6c42288930f9e0ba41a3434386f60d0a1a3c37b068d0d261bd8348897f142425f44ad8a1612b2257c50b095d12c628584b08877143421d43e987360fa21f6c39b07d90f9e1cd83e689030e7424045178a0e145a289c5070a25145628385149f0307ac7c043af873e0eba8c0c50f230148b60fd922ca46b07f491a5231874a48c28fec1e923f9452639c9148a41f16b4907448f8cc6)) (q (ReplayFast.packedGroup 6 0xe141c3914f03f6074466d940500be011411c82090f221e643f987651a26026c0148db7010250a46de8e691cfa35842d6810307da3a541f54dbd8102369ca2b8dd928d23772689cda705321d2a66dd47f082a33a46668d8119ea152c1c1838719ba092ca2e82090f321d94a3580a719b601fca3a4cdb99ea369ca2b8dbd07a2336a674d47f074e36046d3948b19d2344aa45cda705161d2c6c0828d1b6d5226a028cdca8ff374c67a8da728ae0f246ec54698b5a10d41f54d139b4e0a2c3a58d811a260a3ca3f4ce98846102ca34947e999b369c6c0803f00560e141c38ccd00be08dc293916d1ba533366c08031006e00fc67a8da728ae33346748ceea8f3020c1f54cf5a8f237d2674cda728ae33a41e883cd082e33d2a43cdd3290b108c6fd548381564d0c07f4e438ebe1fcc1f54ce999d20f4472154818f4e1d94a14547f9b4e0a2c3a58dd31bf636dc211828d1a3151f632b9220a8f703d40915479870a369c1c3916f04aa3374a3c8da728ae514ea298dd2a8f3369c1c283870af208dc006925ea8ef0bb410554758b6e0a22a29c3cb1bb11ea62d687a9241d1d2e1c18385070e0a0ca2982808b231d2c2c85473846e017c13154718fda192c42f8672a8df195c912546d8de619f299dd33b0b21516e1c18385070e08bc118801928b5397e16b82d50a66006411b4e0987060e1472f942d1c1151ae04080a6a8d31c7c1c18729070a0e1c14594690a62170c11b8017050151a61c1838705160a3c1418db6a8cf0e0c1c394658b820264144546380620b9c43854618b5a0faaa2fc7450f22082a74ac4351d3612d474a4d619d36062c6b0545d81be3792a2dc53305b9516640c8798a8af0e141c394558b0601ac11b54538a62005c11b54518aa208348db80fea787020c9e180aaa89f1e443cc87950fe61d9443183eb014e118c2e9534fa69e0642a21c0832885513630f85d2a89701841e15449810e16b41f65447810602aaa22c7ef0755510e3cc8765015551063cb885f0cdd50fe1c18385287b043433182dca877012c92f5439a84e029a3dbc7b70e1950de320841d0c75507e1c18387283d50d61c18387264550ce32580f32863048c92a8672a5ef075c0e492f6a85f075c0e48160a85b196416b542ba68602aaa14c0810155509e3b08794a84b012c990542383523af2a10c6f706e5507e0468280a83703d4a0d541980765062a0ec5770785506e01d8555283348241055417841a19cca0ac85f0f2d504e36987bb830a0dca3bcc2c90ef21eeaa08c04b22d9503e2b183aea81b192c339540b96360c8460854098aba0ebaa03c657246150161c283872807017c11754018c02189a9ffc37b0d6a215a444c1350d0a0afc18e830311121f0c3ed53fd8e6e4fee0f392dea7f307f40fd82b4a7ef1cfc2cf863a8cbb198432e46dd8d6a1b729facfab221a0bc480653f38c0211a4314534181964d029f8c7110e4218ea9cac4df0d661cc40f29385265120a604980890855208e0f480c5272a146a406c0c51052208c406884508761bfc9f2475b8eb6082a9f7c1810d9e13529c3c731270d4a96952838ea7db059c9f5c6b5068d4fa639884df0a314f9e39c93e4a69b07a4230934ca7cb07a4233851aa7c71a1409a8304a7c30cdc9ea53df8f8a1f4a42dc7d110b54f763cd878ea7b742c41e590a2a7b313b45a853d7848e3fda9eac74123b54f4e774909304963fa29e8c86f0f054f3e27384e5196d4f367a482931fed4f2e79d82931fd14f2635992c8a2a73fec8a990dea78f042c08381dea78b163c1ef53c389ce0fb29e0c38302ea077a9dfc61901aa114a9dec28d1b014ac60b980cf25610fde09a83f6a777099c96753b9a76a0e42951c2670d7a05bc95193b786924ed63e887dca76716dc142530fa3da0a9a965c1eb25451eb635e92ca8f5713ec987429584ce0a543d587ad23d61f8415386ff07214ec60aa825ea75f079c901873723d61f6c1c753ad81463c9a9d5c16909ca48129d4c6bd26f54d1e42b9346a58f07843b78785258d4e9e06281e108c24e9699493a3a2ce039a3a7c1350d0a07043e4830285870b0c160874f102e12023c4c78901cd4e8602080baa4ef49dc0c65397a72e05ec16a537d8c324df29cfc2b303aa0c629cbd1c5272e0b5a9cec5bf050d4e6e35986dca7330b9c77d53978cc21352188c13d06214e5621c9393901a212a9c8c0b906e14e3e188868d05b54e3615f91cca7170afc1a3538982020b529c3c517270b49ac36d538384ca49f2964c73125914e0692482b8a6ff0e941d184d2a6fb035415c537b84ce480c968834887ef1a14181417f87ee05fc26b537587e24dd29bcc66d02363f329bbc72f03c21734051924ca6234c4440553758e1e1c4c26b81cf0f414dce388871326d14dc63c38192a5a31f443d8526d82ce1ad49688192a3ff1734235873123fa49b4425870523fd4dbe02380ba8eff13b43bf536d857a0c529b5c1cf09ad4cde21d84390ad24cdc1f6536984420ae40ea8316a6cf160c03583c2a6cb084418f9036a6c709dc93ec0d524f94d863b387f0a6bf1d4c3d34165822605929aec7ff0e994d6e036820f0b0e09829acc55b22d94d5e021805d00514d562bf83c2a56f1b0c95b529d83d64a729a9c831108d4d461c88193269f1e143f1534d818a039a992c16726494d2e0b8817300514d262c780750c4a) (ReplayFast.packedGroup 6 0xf4c73694ad19f1159e6be83c51b1d0ede0f58739071e47447c0404f8c3a11ba004cdf9009e0edc6b68d5f001235542b38d59295a0f5c669456787923552004cd7b1bf2151c3018d690c92124c3aa85671ab215a400445678a220ef42b38009801210542d28d768eab35941e68d59295a0f6466946038a1e52d22d7d45f1bd90ede02783b68b57118406281e9260603a2004c4b5073633a44008755102e1e3400484808b5314446da83c51cf50ede38a8723294d062602580c78ac245b2027cdf91a8e50940278e5702aa0f5c680404f809e031c07cc4911bad031ea2e8dec809f031ca2e804f096a37b207bc5b70bed013ea2e8ded013a10bc06380f70a1e32ac4e58511192e157c041839b0de6362c33e80370a66196470694c301f6206c005804f076e47cc72340f78a22143c64b8caf013a10bc2af85c5018e020c33385050a9200e41d587e90fe21fb43f988130ece20f467494c30a4616ac24080f701f2062427b80a50da61cc406281e90db219f44468659199607020c4c0c70b52143c657809d0852115c21785c5030a06242768ae50bd632c425bc7352519031ea2e809d1d0a3a247258549007212441d587e910264c2c748855f0852031c6048e170cb251b2063c4571d12517474284911d2200e42a483ab0fd20e7428884b71c6232b464c89cf08f211ec0638cf31cce15a41db88530e8a180c0408439101e16ba679c511077e01841eb8cf29c633a242af84df0de6364c614867d0cb2385c16f86a51c614c2e04e930a8ec31d8405254c3896a3022a60c65902020b6a6a6c6591a9952fe14894bda8524d8444154bb8c9252448cc54b98e9a1ffc6a454b78ff6220a40ac5a5102a205c3ff87ed07da0004441518da31a0fb2a5ac489245652ce00894b18a5645b2a57c3af284a1a9491954ad8a224f0aa55c7510fd952a622f8cb0a94f055c35654a58a660b6274dce9b0fe12b962878ae51966138465b54a3867a0dcaa50c50f0a22527e04c85c107f9527637a8502a937196416d40c9802e02ea063c0c701921d12a4cc50f091d525e2878511077a0efc298801707f952561a5836e9cc700fc73154938246524692a8674a5bf11840f480c525bd4cfe065933ea91f107437c548d83ca51fc28c548b8bd618ea987c0cb0c0e4c3aa44d297071d521639a846b23fa51fe9408628a8eb1d843a65297a52e1f82a34d3190db5517e2879456a8bb195c915545782061222247c3a5091d513e37b944d8356140aa22c2f10415344669483c51a214f0e03083bea6a32b9498dc4df15bd49ce39986b3263539a62d2854f1cd147de0f7833923b546ee0fd825aa35f1cf48dd5173865e0c5a765c0f30c960ba409191f705953a369e392209cfb0a4c43c4e219c420b9c1748ec69c433b2c1788ed49c3b148c2404e1381061694a2747638eee1d8a703c7210c7135e68d7944c9ae71b0c2684d6f8a6608d2053c083014d356e0ae814b03bd35361a582da9a93020c2d283ea99eb169c1489214986f020c2d2917307d52f5e93983aa84db1e643f7826b807e155c1d54215842a374a10dc5550c96082c16487b90f2108566c08dbd042a346210bc7570fb5085610a8d43093e128c10b421983c64d4210bce01278637ba10ac2151b6e0a5ca0f42159b9608646a1821b042a0864700421581e6155c01f8397199a07d41c183870c9633d443c820b051630dc10a821704222f5c135826d24c5086e17382e51af108662ab803f07060e046ad82191a920eac3f8879b1a9a0a2c14783710de635ca10cc087199a0e1c7038d6f05ca03cc10d8c371796155c01f839703ea084410c945e986f0e0c1c28387186e2f441338b889adf0e0c1c08e7d1c41356e6b78557007e384c6ad82e51c3a3a34147914e9c3b0e0c1c08e7c9adf35bc2088dfa8437155c01f83970516086a6b7c557007e0a3c7038d4919ea3532604c0fb181135362ab803f199a083410482df047e35343518d6e9c0f0a3c2ab803f072e381c172821b841a086c3c84e078aae00fc66683ab0fe21e6c106820905d608fc70386a31c394f0e1c18381035a1bd41b94c098ca21202162c55f0cf9086e66681f507060e141c38c0118122f2c162821aa4130be4192514f99ea08323dec5a70bad1e3e3de878e9d4b154c01e8ea50fe20eaa752c0f31d371dec091487ba88a21ea74ac1031d791de6079803d0ef139f6379829d06e139d62bb944a9b7b36f46c04e098e8a1dca6dec2bd1b7a155c2aa8e089b7b374c6b08d43287e36f425182f123361fb442f86730c9237aa734c3ab2346174a6decdbd1c01398e67a82089b7b0e0c1c2942c9b4f126c07a92089ac30e0c1c293888437086c13888529a2712641d54cf5a88a1e62677c293041133a604184b507d9336e8db85d2999b360467a854b199a51fc6748cdb0092105c205842119de344c104879510c635841e68e7d1d3603fc36a93211d493586a3f948519b533bea3f8cdb0816105c2118ce9199a360467a854b1b4e515c73a8e691cc6187c2d285d310ce1e6c1048239049650146774cdb9b4e515c6898cdb1bb1344e67a8d811b4e08e4125948899b733d46748ccd1b02152c10487910f321e543f9876510c60f3466d8ce928fe33346c08cf50a9634646f283ff082637746f780ff0b4a4f0a66dcdfb1a32076ca3f84150812107c6748ccd1b0233d42a58da728ae))) (q (q (ReplayFast.packedGroup 6 0x442c87e83c921e54afe27f92bea8eb51d4055554186960a0aa9fc76f0fa954f68f38514aa773e8c7cf83d11c41542e09a84aea47f48fc28c4fff88d63ffa802c32d0d593ffe22f8a2a9f473e8c7ff900520613efe7df90231ee60ba480054a7a3ce529a710ce212a1554e6030844ea00b0ba41789004a6234c4421d553789ae13440bd9220aa6b1cd428d55338e6a144a7ffcfa31ef13e7e7cf8ffeaa6353fc0ef475b8eb601daa97c45929f5449601f83aa9e37449478d54f38e6a53cc28d54bb8a5e14b4a5d552d8ae20ee2a95c465145944de01f820a9843290c22e8c20a24b44941e59136aa53459c0715527835a531aa92d0f31e060f2c87e55078212541aa35c8310fb94dc601b946b233f509c1044ecf82d24dc49cd4e219c423b3c1728efc832f467c1f64195832a06c40cb5523835610baa90c2f10946453a3bfc7310efd547e1e080d1056553b6a87806b29d9547650f8a152a37117c50e501d80ce08d27ffd01d1ee20ba47ff55038116540aa8cc1ad084d545e2258426aa2b53241ae917eaa2713ec37c551183020d62a87c06b0465543638992d2aa17388476e54ff839e53fc159550980d20f0aa83c34d05b54de66188aed196a4de466340c9801a0322a82c34b29913d9e7b38fd385d23f4aa81c19b017553ee0f594faaa033b741e5901c8ff31fe428d54ff86a2025498354fd86a20a1aa7dc73926734ce48a454f9803e02ea056d3c7091902a61109172800302b400080a8a9ef018490e4ba988c22ea2a7ac88323465382a79c84b10de1882a78ce09024953be08282d88597192c07982caa9db186478c54eb88863c62a27c0f3289d53a61568282a9cf05c408752e388d24b8a746d45d1d191ea61cd87a8a8670bbca19474f8a161d3a21fc5b9087d472629e91c8a9cb151c3394f0f83ce3c3aa57c4dd295d344e01e8d1284370b9c10d53c989be4f22406c45d1019208e2308822a79b4f3486d52dd8e6e4b72970c1e725c14de62779378a36750148d950eb8ae643aaa6bc10929ad53360f494cca29f155c8a754b589c252d272bc54b1cad33be01b8cee9c3b00ec70e51af870646ba73ec1f31cf9538e01c83aaa9c3153c07f53cf89c24f3aa6fc1e726594a4e22d9292a5cf07a4973528789ca4a1a9ebc29127ad53763a191da844f04fc1134c09806230228b9c13b22e54cc60f19330a653079499452b789f64ada986c4fd261948461cb921090f307cc43c51618a1e4582a6dc37106ee05d41ac54978936525a9ebc0810b4e09ca904c0fd025947b61fa80cf089d15d62b985750e5544d611d82df2411448e28c939308752996532846708ba3282532ca7708b22992890c2eb05de3b7288fc7210e3619948a150ef80d20efa652c1cd038a06ba534ca6921de11742348ca4a1df29a4533845b14f943b62dc83fca1d716c42ac854094d3119c232845914d13c662bd83c09e2b01940ef4227844e0c5a789c24d27ad3c4622e8c749e1f0e2c8f6864e9e1b3c347878f1907a23c52787cf0d1e263c3c1e68f109e1b3c3478c90eb1e293c367898f0ca1d73c641ec911e9e2b3c548914f1987aa3c627dfcfbf05ca0bc48764fbf9f8a0b9c7d04f9f9f3e0b9c1728fbe9f3f3e7c17890ea9f47448487782f11f45448617382e51f9d3c661eb83cb22693c561ec83cf22413c4e78a8f1907923c4a78ac3d3078e3c52a6ccccd047a3372a6bc1d303a2535632e82da905704d4342831d057e12bc41583f6a9a70afc17952e38bfe03143f187e10ede203c43792e301d153467e1901f05e24502a67c6110a815336061846b274647f244cc7391131532e2e6872f0c4d174e06284630bfe10ea027cd490b4a10cc02785d2a29f00fc8a754c9811a0a1aa63c7130e361be28fbc74123ed53162ff9484a977458c0b054b582d2529aa57c89726a61452a56c1e50321529e0f28192a92f00ec17894baa8c73a4ca508dc8a89f192c164541585e20ba46c3540b834e023414b936ea32300ec8c8820a9b5336a49b0cdd726a3158ca57530ba822351a8fcd35115c13876175820a9937326c65a846114e13006a058c0099d312d470e8ce890ff07cc43c91f910fd36a61e48da8a60751746cd45678a22159a6d4c5111bb60f146d4528d820204b28f9c3bf236b00348b65169841a3af63cc920702393a2624d86729caf092c1054e3182ae351a6e3d415041536e628883bc9b57144471683c51b5535f612594629a2314446884cd9847e092c66c4d79811a0a126bbc1011a2f069c75e4d07992e13a4651408f8a1e144404783fc977b345ca508d2c8eab07a48b445af9d2212d47574009801236122b4c4e708f313b46574009801237e43aa84791aee525c73c83d102aa341a23ccd471afa0024a50875519e637e404e87270e2a18ec14f85af03e6152c23c94971bb511e62d3856908f237a41ff83c91bad11e61ce850f0c3e35e45dc8479177935f60048d6da94236e2679c293051a371a3aac009080637e43aa80090812375a004c0091a8e36146be80371bf2152c6f08dff052635b42d2808319e535b66778c09049235b466f4d7d883e35f46eb4db58a1e513a6becdf908321d526b6c1531ba1356603f881b010602046e04d0187564d840554cf38a1e1e643ca876510c602ac2eb8cd3830a332e36985029813152c8da49cb8356143ca4e481b8b6e0a1a3aac3d70792) (ReplayFast.packedGroup 6 0x14341bf86070f6e0aa2b2ac13b02c1594e01d8ebd04155946293964fac861132b26c807252144c632b84869f9f3f3c89852c1a58203aaabec5332af9586eb0d90a121b2128c7ca564b893e427ab24c5270a6217dab23c07d00b60184229564588c64ff2885d09322163fa2b21c3c300ca1e82b20c06100f958fe85083d71de958f686790a309323e5ab1dd0a1219a12647ca4ecf83c2028c76755af8b6617da181c7df0fb61f143e795af060558e638d870f0c7558de38d870f0c7d58d62cc859323c158ce09d83188b374cfc9a0880f0f6916562ca859b23c136a66d48df8a5af1cdc96b838cac63167c093c73f0c8104862ab849901ea5062001c12700060482b17c5770b41523639a948cac5b3fdc7f883cd1fd958ae1569144ac531cd43988c94ac4f13ac26e8aceac4b2d5c5af84e7151d58162759604ac47435485783c9214158862c78624ab933d24146906caa87550cae490f9078e440aa4bc555292d4a8e0f592a2a05f155c81752f58c0e4bd2a74c5bb29d1395e0188e5699df154467752bf8d864afaa87c5832a1d0b0e1ce82c2a68b11a49a24f4f9eaa3d441e48f4eabcf424c84383c921115736ae69534a083410411d8ff6a9db15f4a7651578c5a579a885c23f206d412e885904b047e40327eec24304923f72826d04d222a08fc807506fa2ae584c837828d1e9515ce2b9855d0b411e8e5c4821116d5093e12787a30fbd27ae4f189eb08e62762b0fc0611e3158762b9861aabff31fc56584e118f9451602f9602907713c43f5c83b0fd53f3e8a284991f9d57ceaf995ff1ef557ce24b84a31ee948e60c58125000e0292900d5f3240248e2b0dd61b1f3612747c5561b8942127c853487f851a21fab0ccff1218e08fc81e561790ce1752b0ac57d04614a0e39a92830c4d5826b0495c6ac27455c147906eac2315ec221861aac1f5824953560da126421c1eb8ee8ac17110caef4ec595f253ec5814ec39d860f247625609a51e570aa30c08728c1581e7938f6903163fd2b02c4dd1519498e02c92629fbf40947bb849b20593eb67d28fb5092e3eb276fc2471dbd3b8e21086f89db7155486f4ed19fbe3b8476d8ed104863b5a770cee1049208ec7714ee19dc23c227efd605049a09041238fdeac0b413c7ea82452021413e125823d209d40be2a78549205d44be2a585510aae44bab01c57d0465580686f84a31f313b8611f8ee0a41b48342aa8557214d444eb0084a30932444ab00d0fb093643d2affc499204d57f630f8ef8abf7192c33a55f9851e3e12af8d2651dee57c47695265abf249947e855f9849608f482055f79dee092476955f58fd21fcc1f655f3a472126c251909eabe3092c11f8edeabdf192433a5015a02a3dbc24d901aabdb3be4af5ced3051e3b92aedd5db213a57ac77555dbabb657ac1e38eecabb7576c77855eb879e0f5484c55e9a1920a3c83354a783ca529aaf3c5732bcb15642d055e1abc2578e77890c707ae4272af0d5e107a60f6477555e19dee0f5485155dfa7b63bdc77683c91dd54f6e9ed83d107ae4262aeec2932565506e24d941aabb70f2c85555d9a10e42241e58ee8abaf429485983cb1df157567f882931e85574e7fb906d051e436aae8d061051e3faaae0cfed051e418a858d5cf2b82428c1e390b0ab9f427485583c9218d573639a947eab330794acc52978e6e4a5c95455cb82ce0862ae4d54307a60f348784fc7a78e12227dccfc7092e3ee2a56c16909c252b2ae3c737071d5716079821aab871cdc3135201a4023e4aae0c3cd07a64262adfd533250218927afc3cb1ebd56f623294f2ab7707acadcc7390a36474496555b787e2113a311c7370c4656d694792a68e071c0c1a45371851a4dc2992c6b302d2139c25f51f1a65247c499255b388ae18f2ad8c7290e4e16ec14495950122077aad7c1b7068d56b622c8a3aab5717bcac54beb80b2087a3e3c0c501862faa3d9c7b30f8d56a626f8aceab4f07ac28d55a590d21b5aad1c26304b601e411b5529aa521462ad0d27501c5567e78583cb21f554b602c952cab3b1cc4891559b88b229aa788cf1114b956660b394a6ab2b0254aca47f98ff20f7a609cc13180e305444b8c10ab2f196416c55958b760a22ac9c4e5191556462bd83bcab1f2b542708c8e8f7f1efc3ee51c9844e4722ac6c29f06c20a22ac5c1fd053d55d6394871b0e4e1c4caba55898e521c9cac3c08b0112077aac2c049017554c63948727055a0abca9851a58e521c9cab795472349560e006800f01ad560650e8459142955fe084834d05a955f603283c0aaf716ec1425579857e0fdaabbc09503bd55d69148236aae7073c1ac557183fa07fc4cf951112fd55be2dd8282a60f005c0689306a73f07f40fd81ff273d55ae22c83b32ad6146aab6c5730b4155ae9c992f4aad3119c515556781961164988556583f60962ab1c1e908c2146aab0c5330a72186aaafc5010bd6531aaaec5eb084d04fe18a8313027e08caaadc5eb0df11e1e2778786aab3059c902555783f607fc18955558b7635e2a67c615299d554e33c86f8927324dc49c8540aaa31af40b784beaa9f05dc0d7554d81ae077aaa5c1e51401552627d84d6894f19b408d84a69457116451554a7a94e1452aa3c091050955160659311826a4c423c3c6db0f0e06423c5c7d10f150d1635a8344a6230ecc3429310aa87)) (q (ReplayFast.packedGroup 6 0x25c1fe572d8afe512ab95c5bf06a60a22b94c419053d43a6306961e9f3b3e7487445b38b6216cc395554dab0e5532b93c55f0cae19f2b92c5f30bc61502b91c3b714392ea65178ba9178144be5a3846116b940be32b848ca03344bc81790190a8a405ab90c6790cf61502b8fc46b0efd5c7629883fcae371a2c18c4f798b6e3de2b8cc73d0c815c5e38887210c813de640d828301220ae2798cf3103163de2b8ac60d1e315a0e0b49682a52703149499393a72659d2b89c1e509c2146214dc5b7053653229e2c4652a6a21243fb846527895c4639e8f82a03b04ec80e5481a10a0b947cd50e9a1d2406a9efd48119e90fde15f938d27be0fdab87c43d07895c362cc9684ae1708d48b78063056d5c262b1867cae0f1a8490056818d165a02960c1e701464b02b82c16703254d262349348ad07079427096a326a612faa18c5290a7219f2a10c49d29c54c260d59420a4af00f474d43438fc6203c23185ff018a4c2406284630fc61f843b7886f01ce5a0c04e85c5085906ce0b3834281fb192407a943081d703f4096814524ad039607281b301d5207e40f8846ae071ccc0b484e7043159160629644ae0314649a984c0a76f4aa40b393b6adff1834b7ec46d0c815bee1748ffaa82b3504a0a8da4adf317e415355778a4e14cc33e428185020244abb56f7847608f47744edf9dbe40daa3fc6010e6a59d4235947eadeb1cd4b3a846b26794c060f09300898b13142434e138aa2384a7d6d1131f595bce298853905b604fa164c0fb05915bc63909145062d5bbe2cf863caddb165c2ce8540add710a4b378430a1d33e7487482e51f79384e01b82931c25597e0fe965eadd31a2c18a56e7a28618eab72c55119b633bab71c299286955163039544adc30c841089036810307dc0408744a4c707d493155ef8a22388a6e3c5551b8e57bab6fc0f5093612063248480ad871d0c31d538789da07949c35673acea4744ae352d589c6225a418c4e527564b5444b48259062209298cc3870c2e1caa95bd1430c81388e2bb83bc9bef07b40d743fb87f6327a664caed08d228121fdc3fb0d3e4ada27fd31907210fee2858507195a4adc33387070a1214140dd81b50e02142c2838cbb13be277427f8ae71856046c3c38cc10d865a8433c867b0dea388ca9b946f07f633246fb4e238d865a8433c867b0dea4604a9b81d107f637de8e1872a989b0fc497644ff8a0e142c28292b70a1232ec4ef89dd03da13fc6268df70cfa1954283850b0a124c3465d4df7a56e142c28384570ac6157c2ad8e232d8632fc6fb8ead0932396a626c1ed0a12141c2858cbb02ee4adc28284570cae122c910867d20a2041c294855f0ab65b0c65f8c4d0d9e0d649e0836101aa551a27fc1770d865a8433d92bf22c213fc1fd946f238606bc395840b2ce5388e95b850b0a0e115c2b1855f0ab65b0c65f8df71cb635d4a3781ab1d5a124475a4df78c3e37da626c50b0a0e31a46158c4d05ae0afc70f861f1c455b7621396c708595b661f887a0a56f142428392b70a1632ea95bd6cf193e5b7495b860d0a16141cb6c52b78a16141c22b87a1039e4adc66056ddadaa5b6e701850b0a0e19b461556d994ea11a465f536b889a113c38d936a9c27384c8d552ed83024bb2b6bc4fb09a15b56285850719591b2e36386cb0a815b4e30687a0993f142c283850d193d556e39e955aada31424285850719755b3e284850b0a0e32ec286850b0a0e0fc464f56cdad565b2e0c588012d9320f427956c7809245b21f7c50d0a12021c2d683eead8b0bbca7256b9ad72335213ad6af04ea5ad2b61c50d0a16141c64f860d2d831cfc31c5477849251dab5fc2f11cad5aae28685092d555af625182f100050b1e32582e7058d5aee0aa8d70ad73055469f56b58a12141cb5a447d8a12142c324847cad6f05546a956b58daa13c2b59c1551aad5ac6293944aad5f143428485a507cd5ab61248e1cad57020c1f456a9831613cab53c5090a1603d423f483987d209d63f98838810b45f4042827502d61d12164c65105915a962d283ecad471cd428c56a18cf219eca67569f870a1a2c39552eb8bbe4baab4ec7372ce13ff62cc85930a813c7e78f82369f3b3ff417882e71f3954ee0af81572a754e761a9939c9ffb3dbc1748ffcad2f183c8c1969705695a6e32e82d6a82f1554a0b56998cbe196c3955697819a0a1ab4ac57904695a4e32a86530e555a460f080a303255a3e3628358ad1b079c22e92baad171cfc8de56898e6213a433686b5270a144a93dc0cb24f55a1e30382110c9d4ce639b81eb08ca4ce2b42c6890d0e150291ec4690e6e1f9c91e93f2a49f1cfc92786870cf21ab2b41c5ff08c6189ab3ec1e72cf949e60f380c50e6e17fc2319278ad030ccc8e0567f814e462c6a4567da54a03a2b3dc33b04b559e634580a8aceb1cd4b3a56778e761be2b3ac1e908d6146ab39c09d034e0852242c48509b159c630080c32689442e024925ea083442c820824904863f42b37c5b507f959b61de95912cd715fc395566981be3d32b33c42d018e10a2acfd59f220959961e590a6acc7424484a86d5212d59869b382b90c3256420b9c12b02520e1c92481df02e64c5ab2fc1fb05753086009801b00f928ee610846908b628eab2ec1e72c1d596e1d1839f085d5966293916cacaf079c1c852e383ce1cdc97183908f6f) (q (ReplayFast.packedGroup 6 0x23349ee8f831175008e4ae81e72eca008c4f884672b71008e1cf83a10b3e5d6c2f5802308ae21f4aef533392ba1da43b6880710964f9c4ef9333129d21f6036859f0e7625747c1887d0ed21db48f5884b2cf64f9c107894f24f626fabb2d76508d225740f395b92ed11ade22a846e8047008c1cf801507461adabb4d12308d225740f387372dae27a4bb4806d01d21db43f09656aed3277c4ea84732ecf0e7c1d083a51de642b41e5909eaecb5d9423288daaecb236cbb1d5bb12b95d862759558aebf36a4356575d8e7e167c356575588ca56e2b7ac6012de9499e062846124ce558ab7bc0a304ce3cd276fd6f71dbd5d363f392ff0c9d1f2e3e58792ae8b459c3f356f5841e0aa2b2dc68b062d585e3988516ac271fa48cd52d5abea209496a55f588e6542aad2c46b0c4d270e22c8465138556861e48f8aaad7417c7f4828f212954a60f496f4a987530c23289f8a3a3417c7f4828d1e75271e398965723a2558a4a8c9c72e9e2542a61c45708b25d4c4e353dd8c0e55aa9cdc58f08ca4752891c0c50186448a9c2d5a5108d4d3e39c873313e94cf6399967ca66726fc95ec3b325e947f639b8628a26f17fc3009123937e5d3c4a74f1ba69e595a731d1e50fba0e2a5f5c6b30e661b6a10cc0a304312f5e0e9872a936300fc2ab8bd7298526b62ab9136934f1fec6a444838a16142424149a3832a0784ad0499b83e600dc0419332932f07cc2a885a527ba08324c8c5571cc52606191914e92bb47dc0054949a3ee0dca4a3c33305b124ae018855119b60822489c91307662442486c6f50cf923c62ab8208919312d4a2448b18ae22faa452c0870b5a57d243ec1e710fa03a405e974c90fb1f9c90f89488d6f109c215850101750ed626d84ed09be22c21cac09d031f1714b09411981464cb2005c9a712ba26c40c792bd1346046404e890d001626b44a388c9018607a4ba294cd01ce13843b488f123d602e4901892b04ce0ed20c7c119013a002c4d688c9121a251c26d94cd134d04664d3800b135a23244868947031e136ca66895d1362046427d89a282332324486800b135a5d140f489470c02136c94181190e6a47f499e895d290a151461b884523d6193c2b592030b4e20bc4d888a5072a14048d688f10d6e21f21dac3651301063e464974503d224344a3800b135a1804b2d85c5096d0466464974503d2002c4d68735121a251c30080c309b6038e8fe94852246212c3b683d101d1002e48689471192030c4ae89b1073e0e8ca9485eb270a140447889a703c25d14005842b08da26444cd9760801723244ae89b1002a008c9c28501132e17ac30e809d083602ecba9828b132225744d889a72e8a13ec4d185090a0223c40b481e109b654a4486894701860dfc4528395073e0e84bb08845108e212c403875723ca1db421d8439031e038c1da83e501de0464036800b2c2e3c6a9c2c99712ba26c42f59529121a251c46480c3073e0e8c95e84271346269c22b846d03d213744c8851513372114403843b0766266a4aed75527364e144ae8996aeb711b4ba9539b934e4e6c47884db09be5d8abaac9a711925d1622b846b08c226b4ba98990a70b269c3989745119207a49c28518a74707a49d18518aea70e841d1974692bb19b44ae574587460e9435a9754aa5324344a383a1074617e43008607135a5d144c8539b934e079439883a3074a265c9cd92ed1302059c35a878712b94e6e4cb89a71346266c9a9c4ed03ca1cc494393530a2d4dfe2e2939aa59302ec837527583de4f8246bd27529691b762e686dc916322c49bf88d6921b47dc4865003a05a400c171900ea57b0e8c1d28d72a533071c93f4605a6521dfc302505da0ba3ce41468fe6921b2434307975a90134af4404887ca3e309948f8490daeb62324ba78991018a0e7c1d189a703d2118494c92c9085e0274baf892b017223c4ba989b10e6213b44869528aea70e8c1d2975309c25d72bafd75b134e0e8c1cf929911925d3c4c88461259210bc04e8023002a0a2c05d937f1346265c26e975388c207a4baf8514a59307a42e285ef0bd624ac4d887312ea6211c43492c911e24dfc4d184df27354b2627692c8aea74ca49f49752aec74dfc4d15299ae9e2644464975b134e11840f484db253217142f785eb125626c43988519108e21a496488f109fa4e6c4d152c983d21cc428c884723ca0e8c1d296911d9e4b240b189a30d5e136294cd75b11924a64486c07527ee243294cc9a7119207a4ba7899108c24a64bb0c4db0a295d7e425876d26991e1e08d866d0f0d5d766b989a2aeb726b4ba789911192269c949899a88eb04c423a84aeaeb307a4074876d109659d2b6bc3a3074a1b0cb6b575789fa4dfaba7c6192e9d5d564c086b325da268aba9c9a326fe23c2ba8c3b3101a4ba2ba7c3a10746035422a574d87420e8c3068454ae97099cba157498e724f9c8e89656ae8f1834226537f82ee4dfaba2c46d08995d0e9a692ff267d45e606a9178ae834ed48e6573fa93647bc0849180ae7b0cb43458315038a0e4ab9dc5270a66164cb7357398d160c4c928813eae6f197c2435625a2ba4df2b02c4fd035d1d0e0f693c0865707bc3a1832b23b5553e0f6954e9e335814b1246eda6fa3c6415c46e38dda1b8c3955735a8ca10bab99c32b22595cc61758120a47f0794270923ea59313b40f292c8ae5f) (ReplayFast.packedGroup 6 0x4fe4390939f12fa5d444f0434391720bfc1a181ff03f607f49fc91fb05661c6cab9898a93e3250c0fd81fd23f627021a1c73903d2250c94e92cb0682260c01189bb09c2137c479836513890d0626d834285ff22e44a189bd13c6245c4f589ef0bfe14340ff81fb03fa4fe415988d913921c84389871b017a073c9cf835912f2262417e92d313490bf61be81ff03f607f439b81e720fa419c81e833f06820bf417f925293d707ec0fe91fa93c722e40fd81fd23f6278a4f4d68f06dd2796399965693c722e44a189e313ca272446e8461138127962978537047207ec2d0961893c722e44a181fb137a27bc46c89c923be3fc481e806d047e47dc93c89a493bf0314b3e49c99172250c4ef89c911b1277e45c894308d6118c4de49d1a00240341708f72939b4b9c94e89c988be232a4a6c94d13ce23ec27289d0929b253447b84dd11e9253627084eb139925162c780149287035430c965e904b209444b49418d0a4b5245cc9c923ee25144a0894307161f8c426894d23ee25149f388b893b33d0c1468ff093ab17fc22f95c2939347dc4a281eb1299270e233929c937f0b940c649b98b8a562a4a1d1f7128a07ec18e968112851b7604e958a83031cbc36e40238302008a4dac52f0a7e19f24bdc17506e125ceba293e692d315e412a922c92bb00f42a9943292a31a4c34f872a929718bc31b9692927f4d9cb9691c09263127c24c910e923b183cb7849198aae15247fb491185e221e401d8ebc910f430c8658f91110e3fc22c2c6890b0923f62338a3c8167071c0e781af01660dc2471c04500f90e3639994690719234e23688d291bf002c36486cd1ff9236e48480751181234e30688bb8e7e1aac3204875923e01d4470453d85ce505a296c4e509de13ac66243a58c1a049a1d1c73f2df90e8639f863a873f07940f181e114b9008e0ff81fd0d9e0d6200ec1e303c2231200ac7372911002e005801512d1002e4ae800b00464ce200ac015001611941d14015802a007445d8023073e0e840aa815f2a861a849fa43a388d2236a00ec023073e0e840368f0d0d5624c41e590f2802b00544ea80230a7a14b41cf83a107460e9443a811b11fa277c00e815f22261a8433e92bf13d211cc87f88df21e921d64ef8023073e0e841d2801d02be05547d68fa71f4a1a841e48fb0803b0e7c1d0801d004614f4296839f074221d423989e92dae27d433e866d2b3d14d61e890f0802b257422b894a8017005429a9275001522d62cf825a8a6b14d400a8023073e0e8419d95d88a6b057c29a88e311a627c229ac15f002a008c1cf83a10b3e579a013c73f1f05007635595de802b005400e807d116a009c29a8235127e005400e807d00460e7c1d095d89177008c1cf83a11e1a1aac77f88bb1e0122d648e88b51232115c22e975312212466bb18918929f181cab3494b804653ea49fc6ab2be124e614b939c9263008c1cf83a121e20f5487e49219e020f2478448d187960f5c88148bb878e3c0a013c8bb11a2007400a807d12425a0446892470c1e1cfc345833320a20e1429e802724661cac1a782da92430ccc0aa88752d022344923860f2e9e1a2c828895d041e0e84011853d004e0e7c16d89212b3e24c424b90869263008c4ea952f1369248629e852d0d4236a48d7867c9227055413148d180460e841cf859f0666579a45dc8d1066622ec471c023073e0e841d2815513b227ac7d690ff21ea1a8446fc3c9222122ee828853d004e0e8c1d288ba91a7008c1d083a329f60edc22b89c309b64daa468d05106660e9429e8027074621d44f588bba5da0b6a43ac023073e0e841d290ff21ea0f2c782453b8d0a57d2011c02312ba0e7c1d0853b13e21cdc89b88db08d221d431485872162577c237806d2e9e253cba6820f2d0225ec18e896890eb14ec46d9123004627c4234895d03ce27544ef887310ea1dbc4f480e908e601b4bb3487590ea1f9401189f112ba4aa4bab88fc8a7725740f5839f074214ecaed84572b7114ee29d974f00460e7c1d281551176161c350920113b22344a3f894a917725741cf83a12162115cadd453b92ba1ce4011839f0742270cad3884b10de14ec4f189b90bfe18a42c3887d88de42c229dc39f07420e9429d89b510fa576c85881552e0d21f6011846e8a77008c4e183a1076611bc8554023874a0e7c1d080232ea6576c85881550d4248044ea89b513920ecc22c90aa8047115c39f8023074a25741cf83a10bde5d6cbb189df13aa26fc46d83b3018a079c84c90ad0a76125c99990b50d423e0a29dc39f074203a403680752bbe5d9c2cf86a1122642d424b9098876b18d4aef4023876a008c43e895c876b14ec1da895d03d60e7c1d195b9246e115c26d955c876b257401183b512420c8c4b943b592ba07acadc923708ce0ed243ec919064625a229dc52d004614d42d0801d073e00541d0807d2bbd008e29d887d12ba008c9a788bb13ea238c4f289f9252654a44a848bb92ba22ec46f88db119b07acbaa48bb92ba595c3f187e1109a21bc9f389f1226e11a4a65453b8046257429e852d0a7614d44988939127e13a491b487d8046257443e89f503d6530cadc487d92ba21f446d83b5246d21f62cf895d00464d3c1cf83a103ce595c3f1884d0ede4f9c891975b137e11749ed80e88047008cbb2873b12ba237c46d859f2eb617ac0f5873911a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc4426956283630bf446588d9116e230439886b504ce4cfc3da87b1109a1f4498981b10a35021e4e082fd010e232c46c88c525964a743f1880f26820f8c2cd890f11c1166e17e836506da4afc46088b725462352043c2fd010e0bfcadd89f3137a0d941b68989126e099c2cd933f07c61ec495f87d12776279a17fc2fd131e26bc1b2836d12fe24a4133859b267e0f8c3d892bf0fa24eec4cf408785fa0bfc4fb81e90e62021c4c793dd1331021e398818505fa4b2c94e92e10fc61f6c27484df0ede203c8f587e7136600b4036809d05fa07ec0fe934125ea4cfc93d8087289220143ac8767116202ac93291df0c6a41ba4fbc2fd134a26f4399965713bb27743f1880f25790bfe17e82ff134a26f439996570fc61f6c3b791eb0fce5a1c036891703f6167c12e42ffab7607a417e898f05fe25fc1b080231252267c9f493c9108a212c8f5876d267e0a449a642ff867a1b4c1b885ef05fd2706ae388ff05fa27044f7930f13ee1cc4af489ab06ce0d7449d898b12da1ad4133933f0f6221a493c89d6abd327bc4e0930f13ee4a7427489d6a61f0bf41b5836506da26ac4c5893b2596099c98755c791ba27bc4e095c713ee57a4add89aaabd30bf41b4835f1276262c051974aab8f4e9c27680a3253a24ec4d5835b12da1dfc4c542c182ce078428682fd01860dfc0f880e70f121da43b591eb0f9e201c8f2933f24f64fb49a09705031a09bc02a82c109ce045c3a6c74d0ffe51224dfcf27137e3ce2ad5c09d2b55191e17e86070a1a23a40f0897106fe0ddc1b9895905160cf40118733266225943f187db0fba1acc27392730fb2203c8f5885710d21b6c2a692b925ea4cfc2b686470e9d570ead3825cab73097448155a783f659ec610528ba5162302acfd28b13113af617e88c5133e3af44bf546d8abe51b2ab9c55b0cf93c562ac85f680d301a478a4ecf89ce3b3aab3c0a327f5557699c81aeaa934d2c0d745c181321704142554381a600a24bbc6b512ed54c6a8784510789546e03088e2aa2b05a40f29700a4d311ac0f49268aa1b118ca8d54d98b32237c3658182a99f18eca61c7210e261ab2a44c5bf0a8115ee2bd966a904b209429d400b80165c82a3bc00b2e4951a6005973aa703002c9c0542180165c329edc00b2dd91b2e00586caa753002cb7352b780164ada9a5c00b269516560058594a73f002cb1a524f8016493a9b5c00b2d0905ce0058172a5f3002c97c535780165a827fec00b1ff94bae00592eaa69f002ca67511f8016447a875c00b21d54c5e0059316a42f002c90b533980164d5a8d0c00b2341450e0059142a37f002c8df51f5801647d28e1c00b2385478600591e0a2cb002c8b251638016458a014c00b0051150600585408bab1b542ea5333adf63f9a96ac1fb25a757c40af9040a5930d8c1b688eca3ab00ec29ec64b0a793f4e0ff81fb05e23f4a3d7c7af23a949e633684e90db53f5617e81fb04220c7c7ea50f1a1e210aa929c96709be25925ebc71b0c8107460e88bd6a4930794bb049b1892226c28fec60123f9491e0f59672a473152ca3b51c983ce5a72827c0c52d193b868278ee0a1ff54c487f50fd8a7e43f2478c03f11e146be39c95a6898b197c26251a5a9b236028b3c6c32a9144de2a99420a247152cb56448583ce571a0bdc17b0909444e39c96289273023449c4d6387f6358a6f3c3fb1bcd39361fd8e4c99ef0fec67b4e9f87f63a7a74ec3fb1d3938ce1fd8e329b2b0fec6ca4d2f87f634ba750c3fb1d4139fe1fd8e7e9d2f0fec74b4e6b87f639aa881c00b05420bf492442c3806a48e20fcc1f9058543fe2dd91a4a1fb1a348e44e8d852e54523d4c6571d191d3e0fb87a886fb0df43a7504f848e413a879c1e3275543c621884fd07f942b676f8fd11fd20904769500d83fa4006af48ff093b327648334fb185ca41fa780c1fb2d01236e1b683651e023c241b582fd11b624a445b81e706460e2c3f1876f1f6201d43f34fb186da1cf449b8461253e24b246dc36d05fa08e41b583651e023c24133897f1182079c19180c307161f8c3b78fa7013a236c0704fa783fa17ac83745d18a9e1742784c2fd12aa099c4914f018472006c0fd81fd00263f8c819823d00fa3b9275ec16f275127e60128013025927d60ff81fb025e5c6a4f8c38b063644b24f5c97f02ce23ba4dcc6010e6a480c3d795a491eb26e447a88f693c71abc35986b52ae10c0618081c084e30d1c138834893c3459ca6f49c9807250a247ac4e311e926e627684e713cd25de0b3878691d723ac2b7c1ff03f65cca138c2710add250e18d838a917302744dc4343851600840fe801325910bfe05c958a85fb22e44a182fd13d611ba17ec8b905fe0bf44e489f108c227ac46e42fd85fe278c45c82fd03f607f49fc91fb11661c842fc871311ba4e7c96981fd118a07ac1a188b720ce3fc4147960e8687231445f834311c222f418e8899121f13a4467434386da22f4457831d11320d0627588ce85fb278c45c81ff03f607f49fc82b30e421c6c0e7939f06b20bf44848907120a0afc83e42fd91720bf49fc8721273e1c4c1a092d312e90d0645c82fd05fe0d0c4f183412ea226621a1d50d27f10d069fc87131286263c969890e85fb0bfc0f485071172250c0fd81fd0e720d0c4f089cd25960d049fc82b30e4217e405e939f05fa25da4f0c9f113d6) (ReplayFast.packedGroup 6 0x30c30081e905821ed415492030b8e172c2e687350a0e07ec2c382ff10221dc407480e700da0914028808504ba227217fc5d307a207a439a9266810b1f5417e837f03e200b412293df28521ad43af8859010a09c2160c5c70b9a07a4426876f101e4fa407480e7005a4a6c041918c854b23cc4c78367125907e64269674832756ec00ec2fd00aa180446c80c3032600744d289f32cba4ff42e285cd013a562c49b401d8326007402a81b785fa27cc47d836706ba567c49b4193803a064c1b588fa83270bf446c80c300aa007430081fd032623cc4c7836d2cba4ff41ca892c83630bf4061860103fa269447d965d27fa0db42e2809d20de24da0c9c8d900aa00740c992e311dd064e369805525c60bfa08bc2fd06ce0d7494588b6803b236402a801d022e24dc17e93011311045e08b836900aa061400d8537010e263c4ac89f903260f044cc83b31f19064e08d8994810f0bf40618601010d045e8fb811682db3e6c7c382e71ed1045e00e87ba810f597445c93fc803b015400e8059010e0d6c1b189af25c62712043c055003a0164043892d127a0d7c9718928810f015400e805903c20bf4061802301464cb49fe876b23ca021c4f689712756276a043c021030a004c05d81ff03fa0d7cb478163137e256202cc18505fa00840fe801311c20d8c1af80bb116e23140c792dc803b007445e801d0da6061417e80550c02030c9bb892306b6191c4af401d80aa1cbc011833d05fa180400e8059018607849bb81f902d21acc3c3892e80b31cbc17e88d5116e1acc27385cd10da465a00ec0550e5e008c19e82fd0c020dfc145835b003a016446588d5118a143406581690d66139c93983911012172c3f187db0fb2203c8f5885724e24bd499f856d010d0166011805909ce267c97189ba80b31cbc011833d00b2267c4f181690f0e2652043c64d0e9d016617e80c30e5e18040f8965d27fa595c2e3809f01421f8c3ed87850ede203c8f581650fce480c1548051242a1e9c3a983990ba622a202ac08700aa05b40c9805913120d6c1b189f713e5016614582fd018607a40d881b7022e0da41ad89551306263430384ed26525674422884723d6201c8f2934102ca4e9c93d809f0142228c17e81f100b21d4c3d3920f267d045e0f4850705fa030c1bf88a7131e25fc303802306c6267c4d7864702d21384994873113c6045c9e441b7a53a13b427084eb130a008c1b189ec836323b4964802306b6240447788f52539064e0b68055010e06dc0c981b12b7623ba0d8c1e905fa06c40fc80a3265a1db442587e126524b2c4d7897f0d8a55c20d8c4e103624a74494419385fa24dc4c488fb0146008c0f0932d13ce1dac0b491e5129a064a0dbc16d00aa021c17e81b7126e262447d80a300460d7c0f0932d13ce27cc3b5816911ea09be8f29690836f00840438013017605b402a81fd03d206dc47388ed00460d7c47b8901031e4f220dbc1e905fa06dc0fc80a3265a1dac3b691e510964ca413789832e863c2415284eb13090a960ca811b130909be011835f13d907e64938023126906de0f4850705fa030c1bf816909c206c4493892d113e0d7c303893d12464ca439893c90d66045eace9395108a545491f85a510ae19ac08b41b183d20bf405188d7265905b602a808705fa0dfc45788cb1136236446081e50a1a032c303802311aa05a42708057116e05b41af88e1117a4ca439893c90d6656749ca88452a2a48fc2e785c910ae045e3348fd307ca045c089856d24c505b694e88c480af008c46a84e102d20d6c1b188c511c222f439c8899272a0bbc91f4055810e05b402a88af11b206c44628341253901560b6828b010e270417e837f03e2030c152850703d201541b485ef2b16027407387690ed61db48f5880723ca212c0fc8167036e4ca4a5a8757031a2714456811702264d0497a933f00ae09bc3a641f987120bf447981f92d0e23aa02ac08729460a940f4850705fa030c0b6833d010e27041bf81f10bda0b044f588ef114e263c4ac958b013a039c3c497430ed21dac13791eb100e479493d9341031a52d402a811702261d32160c2fd0e721b7497042a582da021c4e081ff03f626f447d81e1054a269416089f30bda259c1a2897913e2277417e434585fa030c18e838b0fc61dbc36e80e6858327040b689bd010e23ec4fb82a591560da44f989672b560b020fcc8ef25de23920dbc1f112e2228499741b186d222f43bf88e082db05b404382fd115e232c46c88b703ca059c133933f0f6a1ec442687d126261bec1a0851882db021c17e816d137a24dc47d826703c2028c99f92ff265905b60108087002602ec4e0816d05fa07f447996f7125905b619e836f06ea008400980bb05fa3e9c0b687b524f64bbc4818211136505b60f4876f243e01d49778902810f270417e808706ce0d741b5816d11c224f44c689c513e6099c0f4933f0f6a1dbc90f92ef10e905b6043835d06ce0bf40d8816d137a24dc4c4896704ce4cfc3d887d1068a0afc2b7897882db0d741b3816d130e0d741b3816d13061cc417e81e927b905b639881e905fa030c35a8759125a257c13389b70a365a2442488451096209c8f587cf0eda0a9c1528349068a039c0748709036e05bc0b6802d00a207e425747598d6a1cc428382fd06fe181c3ac87b510b24cfc13389330d0a26ce2b789248eb3)) (q (ReplayFast.packedGroup 6 0x744b8805505fa01644ac81e70e66595c3ef87db0f8a00841b98955030a015c108832127c6258a02bc7cf004a00744b882fd00b207fc0fd895312c6142c02b808705464ffc33f9632810f009400e89710d6a01540fe8fe3069208ec11e816b20be3b944da815320e224447c2405783f607fc4a989630a160bf4061837f03fa40cc81a833f13ea1d5a010c02306c2259402b88e8803b00940108087003a22f2043c36d11d1007602a8021004a0074474836b11b625644b6873705fd0086012801d117a008404381b712d9008602a82fd004a22f4450818503fe00840f881fb03fa004c05d892306864eb405196f70de6080c79a8f331e723d3413482110426192c3c782c680ab009445e8055004a007401081fd00260a944918971060225641af836b1e1223a405d80a31e690c0617f873912cd0bfe1c489232cae1f8c3ed87850f9e0bfc474836f0146008c4b294b512cd0bfe49182fd06ca25549dd87ab12c90a96012805512e20bfc4b6808786d22564152808685ff00740dbc73d0bda461a02cc0251179015601288bd004a007417f805500b217bc8c3958b0e5a02744ac82fd25c2119c4b3405980aa0bfc0db8025003a0a2c17e80c3086625b44ac86010e5e079c95387e30fb61f943ec91eb2406193c02c83610172255435a830112ca13f41f8842d12ce1714235965c86030bf41bf81ff03f614240b7885703820c0433f812f0632254a02cc6d306e623a419e802311224ae44b2405580aa0094977896d12ce11ac02c42ff80aa009417e82ff25de0c4c1ae896d12463c242e689b912cd0c4e97780250da625b4491837511d21cbc2e680231d9e259217fc02505fe0c4c011925286271b4c1b842ff804a25644e18966854b11ac4b341b788ae009400e846d117a0166369805903d2079c0f081b705490166012805912d9064e05193a480b300943978059109a259c28c84e912c101663f192a7004a47dc4ac4055920a00960c9873f0626009400e81ff18420d04828805500b20d1403a891708ce461c31a82fe868b0bf44598211117d0d061898c2103261cfc00e860d03f657c43208457122e47dc18981fb2be256ec4854313832607ec2cf95c286030c0438642a583d226920fcc6c32a25064e0fc802505fa07fc82888bf00aa0a941088193067622ca152c05503fe0a9217fc1ff20fa432c1738ff084e33c9c79c82e71e9907e601281ff03f647dc828805503f20cecb3d95650326161c0368271054b0be484282ed1fcd09c617e8975247a25f20fcc02523ee01540ff905105fa09c40fc8211054a25f2138c2fd01860bfc108897512fa079c1388601010e4ebcb0493fd0522249217fc2fd0186242c48d81e704e2180404393af2c124ff4148890280ab07fc0fd805484e30c8c18e890680b307fc02c419383fe021684b8fe905ce41da012c0250326167cad380848363078405192cc832747dc0ff801b03f6004c0d892d500fa1a8c0c9912d04e225d20c9d2d50d46064a0d8c01d004a22cc48586670362247c39f87332cae1f7443491870b8a1b6435986b5122a008c48441b18de61bac8c340258a7e14bc012867c810b07ec0d84025810a1bd40128013025a0bfc4a686e10dea007429f83f12a6d0bfe0ff8f951f623fd20d8c25d0d460962042c6f3010a06c417f89ee83630c4c1b2836d06d6061400e81b10f5656ec75e892886270db41b581fd11b2231445b859b201a101483742ff91ba275cadd89ab06d20d7c1b5893b131623fc27580a32b3106de0db89ee8583030c934408588ae007404282c10c1a58c2160c2c111ba119c4f742c188d2119446c408583fe07ec04281f925aa1a8c348831304e225f445f82a588d625e2138c2fd03f64d920fcc91b116611ac48b408588ae00740fd80130c1a1cfc32086a32c8e021485684671165064e0fd8edf06463fa2042c01d0c1a245c0428193064626920c9c91725aa236400e80132c8e01d43518ee8810b245c96a801d0c1a07ec00986a30ade25e4b238edf1fa9016676993991dcd015681a8fd105ce411200ec01d00aa117423389bc80af139cb8188b924e5015600e88cb08b2236200ec055003a01649c995bb00aa015c02c8085003a07a417e86012536174c0c981f9096e0bf4061827124d20f44a62427185fa0a940f484e1097212ec138934d0eda212ca9a4271873607a417e80c30e6a141c300837f28fe54d49338545108a4c9c016805323d61f3c42b93df04e20aa2152c3e503d2030c39a860124065d0c3da91eb109a1dbc435971301d25004314802d0a8a520a0fcc01d00b20154a9482fc8327016402a8057010a4a6c00e82fd0e6a18040fc87b510e6480ca0086290a8a54a408bc7bd22e25122042c2fd138a263c1b4836b06be24b447993011305016602b801d05fa232c4708059118a0dac1b4835f115e22dc46088bd04ce4cfc3da87852492233a02cc05711c2232c00e82fd00aa18044e692cb03d6583c3f187db0fc2203c8f5886f26824cfc8fe83e30a8a166c457805909c22304a2482670fe6217202bc055003a021402b890f1399015e17e88c5022e22bc994884b10de465c45b8057117a1dfc460408580aa007417e860103d2064c25b80850b9a171417e84ed299a0274061926900da1804a42858703d21cd4994932703f6562cadc40858b9a0bf430080c30e6a0a9416092ad05fa) (q (ReplayFast.packedGroup 6 0x20ac525833b22e6083c6d5432986ea047c287851109ba0ca453d8a3f06d60bac52d8a6529f50ca626e850f0a220ca4651836b2e9231ca194c4db03a6072c04d81af013a0314230839509ba0dd424a84a10152143c19882eb04020df459d833b06510df61ba84950a1e0dac5ad81dd866a07741894331985e0dac60a411f89b6074c0e5809b035e0274287811f06620fe46574331823e0dd426d81d30396026c0d7809d0152144425a84b9097604c4099833106d630a410093e116a10cc62888c7b18e2304452b82f105d60b9410081e9018a0df459b8c3d06620ca672081dda8ba38e2099c7390266307496f8a3c82670bac17291490fc61f6c3b787cf239a04cc9a68a7306ca2942099cc9d06ca317a098ca6f184a32dc17582e506ca0dac6328c7f068e079c9da838a823f0dd401d81f30736136c0e981cb013606bc05a80af01520614282850f0a2214bc5378c25193232bc65682eb040212d41f284bb169a0ca463f81dd026604c4704811e865332b42878caf06ba31941fb8c47065243f49158e388a5f1b4c26d81d30396026c0d7809d0152143c28884df0e620d146118c9714da08040628b4b27f64f8463e44ab818a17fc2e6924c886f14442cf846e87f3143c2888c9714da32cc062846106d631f41cac73927f50dd604d8d468627026c10b84a1092a127c75886031cc1085e6bd8493093a35a43018d5484271914324864b2456386a04dc1a7042e0dd405481a70516026c1898395042610dc2fb863507f110de18983950bba0fe4288846e87f30d146f4439589b641bca509411085d084e1b580a90136517c0d3850f0a2217142f58395192e31f41a0821319610e566f68d851a3a12d41468d6d1bc10c4e26d85590aba10bca50906e8137026c61281a7042e055c6c28dd10d420a961768e04842f136c15241dd86f203144f281e7042d026ea2f81a7022202a4287809b06ca0dd40048d33092634f437981570626348c0ee8c2c86eb0c0c249849128761a847304303a8be0e5204dd45f034e044404d8375186634cc00481571c720c0ca2f95731b36196416f8e1a872b1a84181d43b1d62081624e8e528137069c08880a90a1e138c616866d01360d746358205086e0cb419b9389189e2d5c15f82011b0d0816a2f81dd0d423ac4248943b1cc1077608880091a1e34f416f94c11a41026e28784e3185a279c0d380a9051607740ec871503a61c8c1b88c8b040a0c6c18e8323189e2d5c18a8317044e0d2c167820f262e026c1fc93db2ebd081628784e30a5e30b2054c4ab040a02a4271830309b61c9c38e87150396074c28881af013a02d405c8a2d174e2f0c1ca836b173e59145e085eb0df251746b4849f1ca6105c9ac971889570c0ca2f84ab06da0e546f644aba8be081405484e306060dd46f640a98606081426d81d90396074c391850f0a22328465d8bbb01720d841b3836d035e31ac6168c8b198a517c35a87330cda14fc18d831d0646313c5ab8315062e02a4a60820f17f23ac42d480cb09561eda29fc50f185a3314297c66d0222055c21bcd231c821a840044303840a143c27484dd086e14bc181853f177e0d9c647453f86da0dac5ce452f8a1e32f41b68bb4886f30bc1b68b7c8607081426e830306da143c2888ba52a5e143c2888ba50e7207ac391831d06462e2c58080a927ba2db2181c20509ba13a4287834529f646bc18d8323108a2d6c8f58303063a3142181c5110a1e328c39381d90e460c5c9b4820f24f62fea102c50f0a2208146578bad192e32ac1b0836706da318c6118c7d196607ac4448c4506062d2c1919681066614ba181c50f195e32ac2888c970e4645cc39c81eb04424f745f74205840a10dc1818bb306ce320c1a295ba895f0af4828430386da0dac5cc8bab16f2081421b873906ca2e4c35e81eb06062e240ec8723095e0c5415e93b9239912be5d58b790e721af40f5830306662e2221bcbaf06da32da102c18509b6072c0e9851109be1acc5d78c99195a02e41b08367035e31946128c7f28be1ccc25783f7188e5a04107820502ae0dec0ec85050e4638e418a8dab057a10dc255885b2399081629f8511078a083ca2f8111184a15b47378d111cda12d40048e6704a652841ff8403169a159c6df8e471cf20814a5e456d995a14441d98c988a7f32b42888c9903b21c8c18b852f841e0ecc6d544af8a2232640ec872306360c741918c47169a0c5418b80a9057a083c5f891cd25a249ea1cac50f176e2eec2398bae86ff329c22e8a7e86eb143c6608cc508e632da1a2c511068a137426f8c9d08c229ca1a2c50f0a220d0c2308d06868729b42748a7a8683143c28894a9192d0c0e342831d057e0c0c1c7431386260d04a508cf31b460a446bf43418b5e0a4c180433f9c2e069c1728d5e862734ec6878d33051e12d45de43019b2612d46cd42ff8f164c4a163c50f28be52648989414854b072c0e981af1a3a044400442a3802e01f2134ceb105e2366a109c5ff040707acb0741f18c92192c72994991c1906de33684ef0db505ae342950a810f057caf340598bba179c2a040578bc217c49b5405588c2118c65a402585de03f2011c553093a1b54a55888280434714976401d83fa07ec17e802500aa00744b8802112463c044a9821120663f44784828f051a008c8218f3312ca109481f84df12cd00868fb828b004a) (ReplayFast.packedGroup 6 0x37ca194cc15182e137c60d431382220582181c7f3102633a2180c031048e371a163c28f0f7909b61768d8684d30b8c16f8da48153155c17580a8842f15e42d042058ace335c101c3cb1b150776a6081ae82df16dc37982990bed04ce2aa82e7015103e6b5280070901039e2aa82e72bf502a68929305135902962a4803d0755026e92b919a811f0294047815f02de36a41078df90266097407c408f814a05bc6d4820f1bf2374412180f9276202940b78da9041e1c8c0ec831703ba374405480e70a1e023c6a3867901360bac170831d2bfe0d7c16b8d8683bb02a4047850f157e31142708c4683a709b44d6416f82de03e42cf8511086e29a46f4416f814a1a8c054808f0e2a072c287809b23b657fc1918dd081f302a4047850f01f1015602a8c988267083c66c824519ad03e65448b4d09c22d2a054c0a501f2158c0548495261503e607c80a9814a51740548e53093e35a40aa8cfd060604c61eb8df881534d44052c0e709b61c7438a850f0a221be4052966f0812007c24480a902623ac42488e608263124c10240a98e2a1c7426d80e70df2029428883e30b8a17ac2878131195e325c65880a914d904c604787150e3a136c07386f90bd617d405283e30a221044201813109c232645d7813300aa29ba099c11f1a6104c62e2851115c22b5c57180a91405039e047813101ce2b92098c50f0a5a04c426e84e315dd04c6287852d15d613a457440a5811e143c052813102de04cc0e981dd0a5a13ac2f58cc283bb143c22c8ae883a7137427184e515de17ac576413382661394287851115b213ac650416f814a04c4287851102de1394275845b194105be0528131011e116c099c50f0a222b6c26e8ad8826305bc098945f0266128410b41339af63a9c24f813282df124c2488ea70267105473041319d623a6424e84151ca502962e2808f0a1e14440738ae50bd602940988ae115ae2b7c57184b90976117c2ff82032bfe0d7c562837b0a222b5c2ff8ae108be1cd456e81d90a0a1c8c313934710d61a143e78abf068e0cb49b64131811e039c57285eb0b8a143c288813109c2079464b8341196217fcb0791f72bfd04c62888c99195a0ecc2e2808f01ce2b942f58cb50a2232640988a6f00aa174c8f186248263023c0738ae50bd632d404d85870262144464c808f01ce2b942f58cb50bfe17d45d785c50a1e4b64aff87150e461ab419b8b4d04023612098c51108b63262052c08f01ce029457240e7811e143c073931b15c1039e2878568814b023c749809b01ce34b42fa80a515c22ebc08fc0a314dd039e6c982f105ce357c4018e16814b17ac2e2850f0a22029427081e5192e0d046588e810bfe1074696818b0012161ca7940a58bd617d42e2808f0a1e14445718ad708be3a0420e84151a5a392c89b80390fe21d9c05480a51ab20d7cadd95fe815317fc22f87352536478cad2409b811e143c6128c2309c22aca047c0e71bc2047c18980e706ea136c0e981cb013606bc054818529421044047840b0a7248ac099813102de03d46e1828f1d5d04c626d81d30396026c0d7811f0e2a1c7420886f9080a0c4c6d18d971b4a1b541a2813082df00f42ab91250fe21dec09282f128c60a3c75c41339cc2394c72e8d8b0daa525a08fc0e706ea136c0e981cb013606bca2e811f092a127c742840b1ca5047e26d81d30396026c0d780e7023e107420886f3058a3a046c98659068a0cfc612411f89b6074c0e5809b035e51740738375016a02740548511023e04c41fc81dd026605bc2d7808f080a50c4751836b14ae1184638416f813a0fe4288828f02de50c4641808f1d1a37020b7c36506d6315c52b8c710d7a05bc1a4953f2699077626d81d30396026c0d780e71b2610142058d971b161a841e98df88263039c1ba84db03a6072c04d81af013a0614287851114de32646578cb709f20d941b5883d18ca31fc43286bd02de59140988d931b46023c20585a30ba2362a08fc4db03a6072c04d81af01ce02a414586d32862023c6c98e910a5e0a3c6128dc12a0a0cfa073c37509b6074c0e5809b035e02d404e850f0a22039c0ee8269058e047c64b8a6d07f2031423086d30e62365ca1893fb082e107463e8d8b1b463a3401e854f075622946bf42c784d2039c0ee84db03a6072c04d81af0e3a1c54287851106020b1c6118c1d147a137c2308c29291e365a180c26901ce07741f184db03a6072c04d81af013a143c2888da50602325c53683f908c21b546cb841d1b4509a607381dd06ea143c6128caf096a047c163826883bb0dd424a93030625047e07383e328ba0c02073c37509b6074c0e5809b035e0274054850f0a22047c07384e909c632846168a77018a0bac1008b5703ba322c3998a6527f507761ba849503b9039e1ba811f092a136c0e981cb013606bc04e80a90652039c1988c3319260bac10081dd16bd0cc60ec87230a1e0d941b58c5b1916321460b82eb05ca08048e68b3d0fa6209c29d837d1881039e24a81d90e46143c19880e714fe290453a836505d608045298a1d1056292c1bec32f062a123c71c40e783ce0df406293fb01ce1bfc3b4876d100e1f8421d838b05d60ecc615437d8a1e14441be43318a1e144419881e708ba0df66508ca7183e0d9417582e518c25d041c54331892a1c8c2888a7f148229d4533836505d6080421a8a53143a)))) (q (q (ReplayFast.packedGroup 6 0x1b2c26848178a4a50f2408c2eb1fe1202638887210c7d200e09d965a8fff0bac17790228fbb0d4414f47d9aad211745d347d3945628b23e8c2f129011eeeae090b28f6f3fd4835828f21ad1ed62aa803b28891ec65818af515f62bfc4a78af08f574f2c84a47a799de46dc2ea47a5806e467c05346078b6e181a053c037014d04c614981308f1f0a4c2d296e481f3422481b909503ea15c484b80f92121065e2d281968f17025c04984808f133fb4831828d1e7d0cfe304833e8f0f460c2b982b88eff0ecc8554773ab5a2902267c43705b1006e00c801b002e164ca6c44cd899e0e3e2de83fc83a313340e8424f849e0e3a1bfc37f08ce566a3b8cb1d16322c4c590975114191d8e041818b006a02ac3b180028eb31b2c26b47578706237c10240f9a11603e4847475381ea062c01a83030ee604920c1c1f9030504c604181308a4b18ac24740f98a9a16941cd84b50c92215429287ff102e03e23a7c74f05d60b7c7d0474f9f560b94871474d9fca3cbc148902a82f305f40bc80288e871834ab6472bab0211742338b448e4f42c4b0f95e08e47119ca7d471d838e4bf238ac3850276077a386c73f0dc7167c7c146dd943e1a162328a1c8cff48d42db842a8cdf1564b17406780ce018c0ef466b806a062c8cc46698cd219ac7e5849d1f6d19ae24884931f7919a67dc8fcc8cbb183423687a108a2551a326c09503bd191e34590048c8703142ff93448c673fec313d0dd04963bea303c2992a81180e86d90a507ae0f2477c961f216517667a48f3d07ae0f2475f961f1e7d01a61c0973d09f210dca444009801201a22bdc0090af51746004955c8b9f00244a545c9801225422d9c0092d3516be004954c8b5300242d945a780121d0a2cdc0090dc503ae00480ea8aeb00246ad428180120a022b7c009263115b60048fc68ad30024a6a4173801205ca2b3c0092b0d14fe00496988a5f0024b494511801259b2287c0091e3d1416004928889f30024b4f44bb80124822240c009233910ee0048574886f002432e443580124f021fcc009278d0fde004933880bb002402e43e58012473a1cac00911250df6004922886eb00248d94341801247d2198c00923110a96004863284db00248e5426980121762109c0090c850816004872a83bf00240ef41f19e2657da0ecc1e31cc643ca056c0092d3202b20c3c00903f61b7c37485e124521502078c037006a3db2047c0f1030e0492004c1f11a8e09a401e808f001208142878511078e0f4c9e18df90d4239ec251919b1d4a1fc4708877b091e51ec737408f9bd2076415283f7011e361468e82931bfd07660f8851100124f0c13482050e2a1c8c6a38df9007a0f240af86ad28ba39bc24c80f51d3609b2047c08f04d207c46b2800902be1a8475384a30aa600f471a820503b21c8c07e8e992932386418a82130ef225a417c8dae811f09a41988341040a453c0478df30802364a1a0c3f704d208148a78d0f04d208148a78039011e37cc288846f083218747348da2866307c43508e0504d2128c6a3431380be095496142699bae4d8400487150e465024101c15f0d5907c60aa8008839711ac5a24131a35600dca1c411d8a6614ac2d0400999be002408e81cb048e00c418d8205011e37cc38a87230a1e1ab491995ef28be50ec134855504161e5c42f81310cde1b4ca26413183e219241e58e6e8013080ca12808f1be6002420d86a11bf204c41f28e4e8013080ca1281110d4204c40048d268407047418d92328397047418d81d903960c4c66b8d41066237e4af7943b0406363a198ccd70b0e023c6f981110012343c21083d71b1504766c2837519be04743558130823b0dd47188cdf06fa0dd408e83411bad04760478df3023a349c3558331082637e469483cd1a61047608e8e5d0d560cc46fc83d11cf10476018820523560a4c3cc92070eca0e540c280ab000e04721cac205011e37cc28783950d56101c2098df90a061b4c1ec92b50b4a3a021cac08f1be6143c665820523561e544318551058e4ad46dd85a52942392a1bec08f1be60e541be841b19f10df61ca808f1be610841be8df907ee0f5c727437d811e37cc210837d2bde0f2c6ed43f7811e106c6f943e587b233b21cac08f1be610846eb83d519bd0df620d8e4e86eb07640e5831319ce35441ba95ef287638b41e58e2886eb023c6f98df90012348c21083d71c510d1632582f9289e45ecb624341811e107c6f9433f8bba18fa152c08f083237ca102c20502ae361415282f11a8d0a961528e04866314446dc852723e505be2af816e854b1a94102426d8a92344a102c2051ba109a66848e61079639ea102c08f1be60cc41a0833f04d2040413681ab02aa04b4025820484db0d04152426984d209b4712434186621a846d4433186361c8c0ec820f062e0cc40478df3067e1bd4a2e850f0a06351c0c281ad05d60b846878d9b1b0e00d432c867d058a0b5c2b18da30696362c6bf8499297d0cfe19f8da505de350219fc2eb05da35ea198c31b0e460764107831703ea023c6f987150a1e517c19882690d5a57bca1d833f05da3ac47128e7b1cc20e7408093890ae2155c0d58db505b20d2c2818eb90c8a372436985a7051e46b219fc33104d2023c6f9945f1b3636946c38d8b02024e2424b9423067a0d2c6da8d0f1afe1e946d14337808604b2198c08f1396) (ReplayFast.packedGroup 6 0x163c5474d41993a453c1d58ffb28e23f9a69ecf910942432a69dc4531a671c8438d8665269d34c62e0906e9a5b15841d74d2994ae0edc5374d278a5617da0e5d51d225e5474a8681ca9a474d3c2294d219e7a00d47c54d1d88d62c0a689d08f1e76422c84887531f1134467cb8ff705ca4202687d4290156020c83247578e7e1d5a0c3c5f1030d0d16177834486030bb4180402589360092253c4ef094d05ce0f6817291e70a5c479474b85561d2a44fc62d113d023e01a808e858f1544163495d89462572684d3f92701341e00e91be98c331846e64b898cc22e2267ec1e52415016600e8058971719845c548d9853223620bdc6c702f50df6107837c99f3078478d499b8736266a07ec49b01f933ce14893de99db0a4cb724ce99ed23e141468f2099cf08447874cdf9fd642941498f3c99b33da47cc82931e41335e7c58feb05ca41e265ed03904763faa33fc5390cfd32ae00885049947429c7f582f11f1525ce2338972993b429c83c8feb23aa3e2a3ffc7ff27e923f647e8c24878f0f1c84644cb899610aa151c00f0545325e14f8c730511243e24a890f225531ce1a5829e936f1cfc0ff862d136d22ceaab92f88bdb167c2f688b298d70d8c1444c638212077a630cccd047636025a4cb4916862ca44a78b0e98bf1cfc3564b27812a0a22485cb39166a2c9c4a78b0a9183416448591270cd1146639893850a31224e2cf8c5f237622cc449825a916746ec39e88c11165317e39e864118be18f2459d3f128d222cc1ca800a9127083c666873d0bca176c44988bc98bf1bcca614c51a2860812622c73f28d11f4608887d09843183cb0a4b89869e0b5a5b5cb8917325b845b54bfb80ce08ca5fcc34f0ad10f1e84383c721112fbe5c6821116dd2f5e413816a93d327a41bb496da7de122c4b64bbf841e08c41becccd06f92ef65c68bb72a8a2e9a5dac57b1279265e1cd8996976718e491790ec97571c3c38d8638974b1cfc92d4753892a1d4a544d3d915112e2e1ab810905b92db678391150496403a5adc73124dd2c6658c90d496970b64a6d48eb894223aa549c4eb09d22a4a0f8c1f127a52c6677a83d1215d2bae8239007047e43e2572c24304923f5a26cd22109b12b66307914495af3d347fd828d20e12b167f8903d0476423253dc38303bd29b679e8feb051a41823adc0310eb5299626e8aea94c71c447034a2ba81e1ab2265c3fd099610c2012c02f004927e62df828293ef0e142a088e9086e04fa4fac5bf040927ce34b873f03fa27c6a0f875704d216fca6449ef963a2c4c5848b21129e2c624f6c009077d27ae68c8dfb052636024f1c3d71df12776ae890a48f771eecaeb95d1079657aa4edcdd319ba0f5c6fa49d79e923cf41e48f3e939b3b4c1ea8fea93973b4c7f683cb1fd527167fb8fed07923faa4dfc28b286a26fa4e1cf972b423e324e0c73d0bca4ada4dfcdb7277a34624ded05f212a0a4479d49bb807a3da2455c5511db51ffe45587ff05da3f124dbc4371ff926d60f794dc936723a497249a582aa26924d7c09529f903361c382b9056a09a4066939c931b070cb2a898c8137128c04d49ab89fa553a4d2c15704b1267e4c682589333025414349958ab225d24c7cf9f1f3a0f2c710498d8af2143a4c5cd79200126261568258930f59dc1bb46cd8d921b349ed498587060814484c26d1211260e364835892e31c644b848d791ae0a024bfc73d12c125f627695a892f3099c62e49758b5217da4afc5bf12bd25c62e188e892db1b3ca8849678abe173c33e4965925213e24b1c5f10bc223a24b0c57b0785257e1a9828292b314fc910495582ba055c0d7495387ea1e824a8c73f299d25363878bd69297114c53446478e82191a49ec009078524ee00f80d6926f019c11743c1a94a0f02499c37d0a1d1bc637386f08e971d2c0e38932926b54dc2434933aa8e14c4287492f8a96594a496c8e9040924a638c834f0629249e1c382b5056e018c48a492580c608d2488c9111d860f5c7af49238a66488248fc0410a09238680988e11f65246e39d84f8922f183c15082fd070e1cfc9b58204922b0df411a49119eb63d741e88ec0921f127c334490b8cd2128c82c49098d921502483cfa31f3a0f4c7df49058a720a1a481c4e31915240626e84e9191d0d0e1a184dd09be29ca47fc00b298523ee16983590d9e121a47bca6308be29ba47ac73b03f10fe61fc92208de31bc410248f3835a45fa477c8ef093e128487d48efa1ee128c88c48ed893a3eba475cfaf2232126c88748e98d1e1a342a048e58b7a0812470c2e521cd23767bc82b491b716dc2a048d986a2025440d48d786a2077a46ac6e50dde0812467c69b0d520812465c6610da1231604880d691831c5c394863a917f524409248bda6d61ab245cc14502a2077a45bc4130c7922cea6193f6915f083c6668437061e16a42a044599e22116452a48ad8e321c3c35641a5834a06740ef48ab8ffe3dca454c2eb2831224e2f2873d0b9e1b7c44948a7870e0ab42bc88a5a6d60d02451c159028e077a450c46d0779227eab090ea913b119c60b489b8e7e1b142f2936b040a0a94305924e91270df42a0487582b605240ef486ba696077a3e8c7d12665219602d953890bb1cec42dd1e10df1216617582ef1ff51f66365838e8fa71f643e948579fde3fd47f987531e4d2156aea90c89057)) (q (ReplayFast.packedGroup 6 0x3092683d27d078a341cabe82b29db73fc4863824b1de13b567fa90d504963bd2751d50f045e585403184549d0b119c2328a1e9b0b36141024e47819e550a714c5a92c220812586c6010bfe2c32707c60125ad05ee0bd82d49b0b0df430d4ce18aaa5104106435783be0d5c6f04c2f9852137c6114bb5984a2acc27685f518512e2e26e84e9185d2a265448b4c964f2c9c27584e90bea2aea593cab709de17d46194a5394a6292c53b882514e9240e4818c9293f32bbc2718ae88d6f100c35b498fa8b6263a4f9cb4d29f62cda4c7c231126e2e2c1be49679dba40c41228fe082e708ac09d8173244d1eee98b92268743091c1269028819b007439f80cd0f760e842f285db0de622f21d0c0cd0f7639e41d047bb819a1eec3068941ab22577a3ddc7bb0bde250244dc967162d1eee3dd889b0bde263a4b3d5bb1641250606683a091370e0c00e898f113625040f68175019a1cfc4b38f0d13e61c6c5da4967819a1cfc4b38e8493e7033409349e19f9e44a47e484971f75263e066873f070618f423696390a22577a4a0c9b506ed226e2ed889a91e319043068726823f047c57040cd91e217bc06648f1a15a23c42cf86a10d2e03342cc85931daa5a0400e829f13c218c43ab894106820db41c381db285e519c8eb9389283a11544f794531c8d25062cf8697003a5a0406689b511e242b44f086310eae0a7c39f83731282460c13c871d01a24c5a4a0c1ed28ca2504a91942e9283519435082690b6616fcb958b270122389445c8455131e27ba478d0ad019a0a2c76a89e1128233346e98dbd1b0223c43cb87cd226a33841e58ea31c1d250634b89e10c6203344da80b91b09033606686970bd6007431687570f7726d41b840cd93c226d431884570f76167c34b85990b265a0400e90ad019a0d044f58e5c819b1a5c00e87570b32164c2cf80cd04d2076c4f5894122b638a2066c6cb128241bc06689f893c31cfc31f91852b22576a3ddc59f0b26027476d84570c6222844da90ad13e647ec3dd8af914122c0c57889e127cd3b6e2cf873f2d0242b431f9185237a38a4395955520013b56b068ed50c6a39826c2c5990b2600743ab8d849dab3b5439f863b0c1a564429a4ed58e7e57648c38e229d9f3a4c9134ecd9d2606ba761c1cf03b62ed2760c01710353af69f891c09d7313bc5474eb194c213b4500419383d2064a757ced10e553a9e04888b89d4b428477a83cb215d3a8e2368e2291d323a48e0464d8122193274dc01129f13a662d292b491af551c46b4e93816a02bc8b14e91828a3a362b3936e924304042b448d18a8e009229ac53511a224822cac5952371250657a8b0715ee2bf4580894115fd3a1634486ac913b227451c4e81a4423eb273dc6e10b9139e600e86090c1623fa737cb4129f62d7a736c73f003a1d5c2b44e6983d2585a733cf4907ae3afa730d0871cc23ba2731ca1329f62872477d723142523b64778fa511da3ed24fad41f13ea5322730c3d5211914d687c85351dfd2d46362836e938f2d4459b8b4d142e271c5a14e5d95f256ec5814e53966e0edc5a64e4f806600fc76b4cdb8aa2336c1064e4b9e160bc4766453f8a7e121a723ce4705da0b8c76a4e479dfa0b7c76e4e41802e325a684c60f1a1124ae2d2892a8f97590c7114327864e1f2c1054bfb86fa2fea708c3c51c2138e608282d89c6b012c25d4b2996522cdc18e8b1a9c6311bc8004e2d8b4215dc22a4e2996062bd457f8a092ea22bea712c5771279386e2298e1981a64b0a70bcff11de2091c846431791d20c5a708c3bd21de15fc18b4e0d8c32035415d4e098af25c2a703c55d042d381609f916e8cef3be476982931d7d19c608282dc8a3f19dc28f86709bff0fcc2134deda23a404c17882e71f66456487346898d1237b26fcd2c300325bca6f9c465291937b634380589bd30b8c7f34de1820a0b6a532c52d09d22992264c431085613241c74d278a72349a6edcc9509be32326a8c7310b5529aeaf99014918308fc103445f9182117c53f8463194d117e22f846b14d5331e39a872f196d32766a8820c97672ecc21547d1993a1f440b6914f137532a630f8f9898c7068c0cd81de95032cdc6cd94fb169925c63908970921f0b6cab0856891832a046638461195104160828c628cd3230433484a1121d375e39287170d5937462af85a90dbe17da6c3cd87053d372658b94fb1641370e370867c9b833e2c2488f929b7f14cc1624a7b9a22335c1e48f8d05c241ea084d5970cb204240828a7b05ad216642c8fe91f120bc484b4dbb9f12425c17490769b730d2c8374db58e761ab26d7c2ed229d36ae32c867c9b530bac6d2c2e11fcd23967f48f8905ca41da2dcc5b911c92b8e5718a0308d62b826d1ca0d164611ac5904d9b969a2d3c2358a169a630a2c6984d97998632fc4188c6c9b270e3c87684f88987130c2444d219a4200f401c8f2090b321647b48d8f85da3e6a408c8111f2135066a08ff69b17017cb1584f91229361e13b83728a7b14f483e4d8586820dca6bfc44f089a4efc0e381d52b6135ee63982da9adb3e4417890ca9a833e5c17890dc8fa348346a0816d8fa205b26a8c03f1aa135a6382931e9acb1cec45e492d870a24b26afd625277d356e93e921b22f119fe29885290cfd356681a90391efa25748224d558a6214a42d04d51806e00ec7914d4795da) (q (ReplayFast.packedGroup 6 0x1b944bf86f30dee09942e2907b0c32181cb0d816d1796309c51e89b9184941ee14c96e30cba235483985b72766551c00b935508a925fe2db860d20e64eccaa3801712fe1152839cf1322f119762db865d01ed0b2e17482caa0cb004400c807ca0bf016c06b505b839e043a82ccf271d7e092c7a45033a0662f02829cb3f076e2d72823d601214940de8538efb07ae4372819d4fb1741278e4f190a4a06316fc1424ee388463b8a7d2c56115013c96b138f249f0b3e147d2502b954e56ec54e4987835e261a811d1672c921d6271cce391f15045e25a8116a043151408b421f8ad6087a109c19904253e8e9e190b09ecf1544aee8cee9c43083c12e4b6b96d62bf24b3ce211f46092c1228f6712cd30066008323063e30f25e7cbcf17c90ef61df83bd001a59627bfc0832d491ec6b4090410f6129ae7bf823b14d52c069008b7895ff2be457e8b0315fe2bdc58081eb295d267e4cf8262a02b586c42c8b1aa01b57c4485500788321054b0d5005a00a13ac2748aaaa00b2f0c2778aa69fff41cc807828f222d3fb658b923716413f965bc8b7f152e49145ba4fafa1ee24c47d74b6d841e3334b2a81c30a1d2d465a886f887430e845b64fe186460c7c5c24b4996922d327ebcbaf2b762e62792d59315a13c2660c923718613a960ec8cc293a304144e84e399f2e0f5c7644dd1abae3a9436a8f2297375c741de49d19c725584267474f8e9e27425cbc23b20a50aee9b382bb1c1a5642387c7190e1e3742596cf091e4a2cb4a7d8b972a8a2e6a7b0c7ff13dd2ef67eb904c968b4d9c12f41319ec240a48a3813122712cb65de8f2492172cb4a7d890a965b2c445a98b2d2a8a2d127ebd0290476416a087c1d5021e391a7eac9bf05012fbe5f78b029fa71cc428d4fd194b6297426f8a60960f2c0458184df160d25f64be958e9f9f349c162491992323fac2a590a29f9b57247fb46418e7e19027e5c22126f9366e7648d9b1df53dce60191d318553cce00e80291ee602ea267cf33099d3f2624e849121a53f1e5ba83b716fd3f168e292008c835c543204fc18112035a5adcfc1214d1a3e35a8b5a8adf1a3c2b74fc19f1641e4ae28fea8ea73d0c85b8f910ea643127dec49521e923a6159889e915f22bc4744eb9a18e3fc4124908c95272a4c75c8b5e9f7710547db4fb98c1e580a7dbc5ef15013ed6005936b0add3ece1be82369e0b3c1460b40e183ce4a940704fa19f424312457c8af13653ec6866849721b13c7615588c49db34dac62f4c2f848640821d0c3a11e3a092476c4b8b985e2e2c61984e318593eae8998f1707a244fa7b9d34b021d2636189898c89571cbc25548c18a962302532c70f14c923ee24588fa988b1cd49cd49eb815e4ac24dfc9bf13d51d2e0e7874a97f314dc622468d8b761a32266c0970999236e0fe88da914f07ec45340698e8201a24c6d42f131922be0ff88ae8957118c2554087810e577a532c71b17f127064e0863c84071cec10148fb821623ea4fcd1f914ca27e264dc5fb0bfa214a617cc2f184923de05180e480ab326c02a88f69753217c28f49e19f5a27841218f7e974f2ea47ff8a2d08c62e9a02ac46b00a93c965b494fb16dd3c2e8a690fa9e132e14a7d8b8c8d1b0abcaa3413f8a661a3409f4f0583d228e277fc1e92a953b0e7858eff092e3c1272fc10505a9343e0ed87290f4122460e38ec290ff1e842278615078514f654085f508120a6414e8f090ac20a2c43f8f73082a14f46878f5d0d56350444885258a4a47ba6cdc2f11da522461d788911cbe57c412e8f251b3522464488f2587b23df2571c663021a3eaa448ca6908660a2c19e83610c5622445718343279e119c6574d0f9e4a43147c890cb1e863fc40c58d0f284e21e229ec16d1eba3c9429e487f9502102414c829d1e120a8493e846f14d221fc8334891a0d6224485d4f859f0a12842498fc09ee7107c5404ee5855a4b0a29ecff12196114429e4ea380be238a69ed15d22f23a8a228cd3d218909461298251065e11447728f729dbf1144a878ede8ea71d4c8614fab9c8e4d3c3d04fa7aa0e06ba7b9c44d089e018caba4f2d9d923e5c1e88f8c9e4b3c9401a803b1e593c967b980371e4921fe85b8f9121963d0c43f8ff09f4b3e1489d849b1f853e8677a80df1e8d3e7e8668f95093643627c2cfc5227a12548a04f7d9df63bd42498ef29e130624540434386863c227bcd0cb218a124c8614cabaafe32ac16a4a8182be2a027b6c1a1033201727afce4708a53cd679a8f912186126484e4f5d9eba290c2338c309ebb11a42328a409eb73fd44c890a09e6b42744c88ff09e670e0c16a49538052391c4a94207a882081a791d0b52cca3bea733ce671e793c6678c8a889e3f00c403b4a818d562a0278dcf69229e3e2a683c253042d2a06af095df1a0e47dc772950f08321a94af8831b02ae586c5404d07853217cc68395de97cf49f45f34f13acc2034406a83be97d358fc86a4be79a0e0f14293951e97ab3fec822823d1df52f3e5e78bd517d220945f3402180420b5a6bfd4651afd3c361258ff0976b12dc3828b5a95272a4c5444b27964e2ed2159d10305653c265378a7f09c629da783c64b1e7124ee683950e8977475c25d893b02593c0684f90a70926428277ed63b092a592a72fc3091cbd3b9612e832f28a93b7e227844d01a6580a76ecc1129f6) (ReplayFast.packedGroup 6 0x1cfc1c1871d06760ccc34d86ab0d4a09b42b282bb0c1e034448b853f069e3cca15dc31b126e403206bc175070607b400e83ff080a10044aa81af02aa04a409588b92206391c04980d708de018c06642918e7e1d5c31d8419024d099e094812b152d04d626d813514de0d7491b8a56826b233409a8cad196a311c8fb8c7f0e66595c3ef882725d2474c64c83b1184a0c740d6828b08da4efcba388d3081a101c4de413589b6233409a8e69108a21443e787e513ca099c640835d184e319c27e8cb1239a4e3415e90511891099e26d8e6910a21f944f2884b0eda211c434873103d204d423381ed04ce0a441c1817506ba31ec15d8bdb05fe2cdc03a85ab01d231c405e846d10ea1c5455485751e050bfe3078c7b2cf2167c61e8f1327ee5d4420f8c712bbe035443a42bb8e7e1cc40f4846709b6180c9ee807518e22cdc236860d09fa167c63e937f0c710a468fb8c5684cf136c73488510fca2794425876d108a20bc3e7873103d204d4233868f23ee13f463e92cf0f5a0994148826707c64d349d18bdb18e202f415d4135919a136c3698503140629446568cb515c2142c39f81e1157e115c22e8c9922b60fc495781db01a65d1c5f8936712c25a0435786cf188e319409a816705fd2afe05192c70fc627948fb8c7e94a3119c734884710a247943f289e514a247dc5654a51832606e4b484a0394de48dc8fb8a56919b136c36985cd03022ed4238848b20a2280c0c085cd08d2294457081e1014623349a481ef27c22d32528d53325e6212456e8bd7157d06060f685cd119a0d74528846923fe31940c0888b27c221bcb108b4c94a329bc52884652a6649ac0c048cd97ea29bc4668a5697eb173423491ff18fe59740f38d68976b331c26d85030b9a2fd4501ca0314de07942328bb497eb17348ff8ae103c2028c255926d193231346324a7397ea32dc65c952914e53a2601b8293287233ba669ce7b2aed0fb63248e88815746ac3cc87650f221fcc01b85a501060fb495a80ab0966334a7a9c01d28420a92797d6951d823822703c5632d8d2ea68cd82ef17521fb2129c2531c0d3c06123973081370bbc04d4ea7806e0bb412488e70a464ad2748c55500620bb4123820a9c4708ec70e46c78206489424486c71c46110c1344e8d84aa383602f88349a4305447484ced8d1636d23c9d18f000516460c58a828a4333bc67687930a421642679d6b1075d210e02095030546210c282414f834e053c0a18e8c9803301c3d68c14977b1b0497d4b31965e53ec5984b2d9f524384172900a9257187c4954b298252539a555c67927b52aa66008b2887731d1c1dc4aa78cf24ea2552c01d15474e7cb1c42bb857645e254fd4c9153d2a8637c8a950d821afc9ed4a9f935e06ba54ed17926ce383254dd40724621afc37c47eb8fd60eaa54ccf011f923ec254bce4711712a5645686f8950700dca218ea693fb00dc0188ebe93734e74346820491cf15541769441041521f6a1493430f79213e7a98f6505da3cba36bc1e1014649da344d04d1fba2ef2301c1e922bd176613389b88a7b47149f79396865714f4ad7431f82d24a120bed36704aa05f49fb887c82fb4d9c8fb813b0452088412a805f041e33340fd861b2dde056c22b831f067a0b34014958902fa34846dc88751e3a0ddc7eb81850bb2180cb1e8cf320c60f24830431f9bc20b6c00f905e854f42447c48f3b210e41dc440909680e72a9c47389fd03d22a7c554831f15563f4c425876d00e60a9c977902a854f27f454a80c325762a0a039d0b5070e0cac54c89fd03d20c7c5558fd310a21f9442388690e622a7c5548073109e2a0c9fb85c50d120cec39f8aab00e60814bae86af0cce0a9c36b432ba0562a7c1958aa8863f2a7c554831f152e0cac54e4a97863e46bc422882f15350c7e54c8aa115062a5c18f94fb21692a8654f8aa925de2a74a7d831b11252a7e4fe81e92a6a21443f2873523ee27f4b2b8a9c953701cc48d86c50d862a8454d8aa509ba225c55148bf8c9603cc45f49458d5a1a2431c407380e6239e8448aa680e72a9c473807309b6251455482a70c16183c304860d0e361c4c00596770bca18b445e91f706360ccc596494593fa07a438985f90e42239c4a2909f2b9a161c356935715464a4c54f494593fa07a42fc831b06720cec54e89451505427e03982a7a00a2a82039c9fd03d21c4c2fc872111ce427c55494852d464a0c2c3858f108a2a0c8f5833b0d5a2a845519293153e18649ab8a951556030ca6682a7152e49a4b44807319e5427e84f8739216b47dc54e509f93fa183454f860f152a07a49ee8aa2a113119c4fe490585aa0b5c00f8904937b10ac2e089bc968b166c2144a93ab6a47f2544d1fd251e4b2a510c29901ed081e2aa820684370be410d4a19a10e26447f4498b9316215250ad0871fd2424484b849d1321283e85389911ff5282ea0e8b44929f2a4c54442ff86f6030c17f47b394321cfc31d8f8314161ecc5108a1d0e62183450a894f27ba283c0f5832b14251ece39f863b0c7a115c73c87b314230c6c73147b3ad8626d418d860f1416183450a80cb06d20cac1af8a0d1412283c50882672af21eccb7c50818ab2229283dc49104d50c2e102830b0b653a9e01b820892ff04ac09481fd00524d2c753465d8c320a6432e956f276610541b2800f003e04b414c96e30cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4680417d855e0a7a09ac0911371043e00e8e92821346a4068c083285502be226868d089d024e7c890cb213a3fc456287b5231e5af202ec175070607b400e805d012602bc21a8e9302720d8465284fd0ada034435086971c4a042408781350522114c53489d9110d04d600e805d015e07b421a813902ea024c74983610706329427e856d01a204240878575131a0d741b28e250e2a21d438d94db026a21fc20395da826b1a9c35089d10b3e42b442c89ee821f1a5c35386a1070617041a9834b10fe09a421d86650b763ff430d410980ba024c1c18175015e00740f684351d260d841b280d11c4a1a5c3508ca509fa15b49df810904fe09f41a9834b04d2199415690eb27b61e1c87841098d4249fc0c08a6910aa221a068c175015e0e0c43a805d01a23c4c9df80b5174a29a2068c175012600740f680af086a3a4c1b28ca506c20d7409b8139070615d438a887500ba03444cf893681a30344066841f0c7903461c180d10b8221fc4f68a69016903461c180d1021224f42998cd3115a2d2a084c94b0169034638d94c302120d6205ad0c721560f4477840af812601740ba838303da007405780d501a204d40be871d06760ce419986a90d4a24dc087826708960fc4467853f081a02d40d7426786c21c740ba844d0e361a34986836506b2122c13381ad2be20bfc19584232bb50caeaf6900107b2574a17fcb071631099e18d895509b657c4729905311de480420f906f1a3a221a087c0d506c21c7418d80cf02ea0e0c0f6801d127a224429386c50d9e40c41959737021e255483784db069e05b47e3410f82ea02d605a834f021d05f609a80d1015e024c1b0805d03da00740af826705fe12ac2268cf302f912ae04980af03da017409a8175089210340d7840b2161103620390b085ff05d41c183652c9224f42268411081a06ba155d67b20c9099e39087130c22185422594c31456002c7e7817daa3210aa09ac0d1015e033c06a809306c201740ba838303da007435586a11c4a263438e835d2d02502442c817d0e36112c346835906ca122c0c08f5d240204d4213417da8121a5c35386a10d560e0c13491c7089a16f436290310d9a5cdc78a9647240202d48378b6a81a302bc02e801d0c1a18e41d240af81260d8402e8175070607b406881af015e05f413381270c7a183cac8842320be577a133c59f0d56210c38e417d83da024c0ba80d106ca0d740d7809d06c20174534826708a205d404981ed01a206bc3508e0702f9099e5348fd704ce295c63f8c8118e2320c0f484aa84cf56ec5378cb525c632620bec05d1f465782068c17d14d20174049836109fa14040d681ed06ba03440ba838304ce20a421584c921da2e6c13495ce84cf592449e90b103031a9c34b899482fb0174049836109fa06b41ae80d1070600740be85dd0bce4dac148860f113e1c9a068c41f01a25a2c31e95830b3245b2068ca6910aa099c38e940f075e034482f852b003e488444340d18e3a5024068818111c60aacb3d426786360cec8198ec50b1e1aac863418181a21c74471807b281e440c47d888682fb1cfc414842b09922ecc8768268812701740ba8383003a04a409588b92206391c1b081a70356599c04985c112da0ff4b7580d78a52504202ec1750706007402e826702fa0cec0ba81ed0d1e1c741ae836101ae503ca04841708261054456898681af017423681ed02ea0d7417f836106ca0074347817d06761c7403d8e47088e115c1c180d7035e13f4466810f069e0b342e492010269035e1b0801d00ba1a3c0be833b0e3a01ec723806d088e034c06781d5017a0bfc23680d708ae02740d6841d0c56060479988cd890e23ec29c954683030d741b083650706122c1a785c924023f5c53988cd11a617340c0909491a729c465a8973190106060c085cd1716437c1778f98919b28d45ed93fd17e51a3e17f817d06760174236845702ea0e0c0f6801d086a21d438a8e93026e0d741b08ca506ca13f4209813509124804350957716da098217fc05d01ae41ca0bec05d02fa4df40be968100ba11b422b8175070607b400e82ff117210d443a8e93026e0d741b08ca506ca13f42098489026a48043509577127a577a09acfd7026a29ca17fc05d02ea007422280cf01a64c5c17f871d0d56577c20b841312a90bfe02e80d3003a033c98b844702fa5a0422b8175070607b40af88e3123e41941ae8361035e106427e848905fe41bc3d583531552172490042ff9cba2dacb83904082fb017406b8175070607b400e936700ce34f48bc82330666414438a813b059a0b3cb01848b1c8e033c09580b50f763e9c1b08cd30696238c20c885920de2c0202ec175070611bc39f805d02aa055c094812b11720bfc34780cd23420d940be468f882a5094a1d895085ff11bc15dc59f04c50176237873f02ea0e0c0f682ff09fa1064209850100ba10d443a87150aea04e4066817d046a1c345b6417daaee494202ec1ed02ea11bc39f835d08ae0e0c02e871d06760ccc3558f83057501760ba81ed06c211bc1ae838302be0174347905f2b06231400f82a30912167c9fb871b0c12530ca6d92132b2e05f4b3d468f803a183c01386398d2e1d5a301c24304923f622b2cae515d50bfe237873f06ba035c22b8175070607b400e81af06c218ac20b80b5015e3a4c20e85a705fe210c371905e85ff) (ReplayFast.packedGroup 6 0x11421c3c587070e136438b84b889b3161c26c95f10d0a3bc41e693671dd91a161ec8f0c89b3161caf084d907b20f44855874510aa27642b08409144254c41b2881b26464c1c04886ec89b31364778846908ce2d7226cc5872bc2287c50484d90d0a3bc226cc587003a0f6442a89d90ac216dc0b78a211aca0dac50844b99de2161caf08ff104960e1c26c8a1f141227ec42a89d9083e158420488d9218a288485b92951436287425a84b92d0513667f8824b003a13643928745a3ee3972392c58710aa276405185610b6e05bc5108d6506720c6c4864717879a0f64776871726ce57c238bc6dd08d2136654880a316090e1e7a183d91d7d0e160af95e0870743aca61438180f201ec0bc432b8aa2152c86d42af84722b6482042ada2461e5c42f82eb09421b5428f4243a82214ac91241d7813e1d120e4c18b000504ce1cd8083297102060e48dcd070236040eb8d43007604cc666855505e202046fa856b047e21c43cb885f048637aca1f8dcb0c9619cc2508def083e10846fd89bf132e101c6ee4243999a36040408df5047e075c6a182f1283502066c081d71a860bc42aa82430102372ca1f8deb01ea0ab2040c1d71a8603cc04042ad89365062040cccd039237340af8cdd00a236040eb8d4304861ed43c881330aba0bc42aa803b07060e1c885916d1a3226fc006899b283a37746ec9465073202046db4243826650248d241d7855a07261218df5055e0c6c09981d7039250240b042afa87604ca121c133048650942c3831b1bad090e2c3831b02661c5c3928a2b25ed04ce6e98133199a0cac6e682430b0e083c1c28d8104b60abc0aa8d4305d604846f5943f1b960be4589432b855e054c19589bf1b02374c6a1952107031a94700432b813a2942157c1330b0e276a10ac07900f600a2099c1331bea085404e8d431ba636044df95210d423802099cdd303ae07241c381331a3200e46c089bf0656155c10487990eca1ef46fd84d91b6e4dc44e481e11ba60abc1ea815519b90abe6fa83870392075c3de8dfb09b236dc0998d191ba636042ab832b007226fc10487990eca27240c282af1ac2372c1c1838106de0dcc5328a0315021bcc50a47bd9ba636042ab832b0266346401c89bf04121e54431811107060e1c1c087bd1b6e51946ee8a83282653823dec557007208243cc87ef24221e5443187650f2245f49b887bd139129961c183812611294609982148f7b07848d393d719ea27243de84ef0e5e49049e893f29407333417c82df070a0e1c1c08bc717fe2a4c60240ad839e05dc05649ed8af238124e8c1fb2286183c09f8c20937b157c8a185c893730b8ca0649958e7e4b124c3ce47089d25b67a580df2191255632c97088ef71dec00147b38f66287a4a5d669219524362c78d4729f62a1a483c431085e11b4a4f49038a9e099a186c30d126d21b6a6585cd0e5e21b2154c601055123ee32c890c91df0bac123941883b703cc3259492832f15440cb413583b604d246bc1331a41053e099814e8e3f153c8d4431f89ca0c7a1abc71f06ad0fe60e283f8826f04dc59448d380c63c72466c71f14c9227e2f48fa4912300741078ccd0e7a3142443c1eb1dfd1f2e6fc916e80d307f4034478983fe2b8a3c3c90112050d5e33083568ee715dc3e543f983aa0fe2394d4051b1512f635984df09791b3600596768d1f0cec2f646398fe23b2c3cd8fe7210639f479c45f784220afc81a459b9fbe166c7bd8495204d166e24984a11ee915fe8658ff1213a423417681d28a6f452c2a0822905b113662db82992dc6235a1ddcef701be431a155c1ed2a91024e30a844d077615dc2c180932cf6238a049c729012618543d080cf039e11342bf83bb0aee160c68785330a62149c29b859b150217d436685f7115a10a428182ab09b117de29b87290a4e14c430a8d0f089a15fc3d080cf0126166c2fa8dbe8b374e845a285f68a6f185422683bb0aee190218bcb97202d024e39486150f4207540e3844d0afe0eec2bb85831a1e18e404986410a6e14cc29885270d1e23542fb8a8106c210a418b825b208251b465581ab120e368a049c615089a0eec39486390f42033c2bf85770b06343c320868f030a071c0e785370a6614c42939317035e166c2fb8a8128da024a347c0410ee61a3a394c615089a0eec2bb85830f0e1b3439447878c2a11341dd8773089a0ceca8d842a8ee7010419d807c8e53149c1d7842a8e4f31ac14f46cd80821a3e12d807c8c73149c1d7462ba0220f34804461b852626420cbc08319de065c2d282931506139c7b345bd880245e20bdc2df210900862818407238a0084976817a8a7f29b47e683c90f11132612d837d2b4512ae798902888bf0bc40e9445d8ee611742338c1e8897073c0e381ae862b075418a8924881b34cc22a435986b23c2c88c435986b2443c24b90f686b3453424990f485ff184c5de42918836576a099c13305fe374c14883591c02125c6f581a91d290d666c082911c020bfc6de8dcb05fe374c173832b03a504ce17f8dbd1ba60a441958d811c02372c6f7849d02650cae8d2815318c10bfe17f8291081638041d3871f0e52076c38b8ee3082e1084a438de50f4237bc36a845e85ff1ca438b9437055f333410781552876055c06642ad82ae3732148c1550d4250944ed427f9fea3d1c14990d684fb306c1b68ab084cf)) (q (ReplayFast.packedGroup 6 0x7409581410ec124de00e807b00f21d823acd16303bd08a6114833917b60c6c51a872317e108a651a8229161e2fc423391f717b61d64a7d422984522f4451a893717e61cfc2cf8bf117da5d44b7f8be4926f2fc48fb8a3517b608a45e89247063a2f2a114cbf123ee2f6c114893717e508a65f881dd23ee2f6c39c8a3508ce5a0411490510d160bf42cf8c5f0cb24f945f692eb108a4fdc40385f90c1a2f940629290926f084451a475986462f2a0e8c1d10eb124cea35932492531404a6345b191fe16c2104c55125660822490c8e51a2524267cf89091f26124c7cd491f801a21fa48ac167068d243e03981e303c228a2486c64d273924267cf84950942434a46dca3d184e3044b228c1c91b302b482545658892174218bcaeb0aca0c5a056c0ad0476092482b40ad985e3f6a040c08101590c36040830c91ab02044de48a38102228a338c0810ce1060604081808f1702043c546c781021b1a469c0811ed91936040864c919f020448f48b981023d4a421c08110852296040908086170204185489981022582448c08112fd084e040821290fb020471a48758102267a438c0811cbd21ae0408d848977020425d480d810238a2405c0811cd91ef60408920834b02040d243f981020fe23ddc08117f51ec604089588f5302046f0477f81023892082c08102091c3e040870e8ef7020463145b9810216e23b1c081136d1d0604088d48de302043784715810224f2323c0811171174604088748b9f020449945c9810224522ddc081119d16ce04089368b63020445240678102019a004c081001115ee040857a8b5f02042e845a98102173a2bec0810b9115d604085b28adb02042d74569810216a2075c08101d5159e040857485030204140452f810215b2288c0810ad1143e04085668a0b020429744ad81021442240c0810a1d10ee0408504886f020424043db810210ea1d9c081086d0e560408394868302041a0433181020cc2152c08105490816040820483bf02040ef421188d656ea065c57d0e7e461431e968b0b3e032c108863d0e7e5a2c2cf963707662c2c32385b08767032c31e873f230a167c2dd8b3d03d2167c59a858716720ecc95e93dd1016201c40686fd0fee211425683db0a2a124459b46478666385a2ddc0751de10846a7b83132d02084461f877f187508461088bdd17be5d445ec42118b76084459a9751167916ee59c8211842240f2065c63d0e7e18fc2fc91852d1628cc52a80cb0b760c4cb408a592622291a2ddc63d0b3e5a2c39f8a132c6e385c50983330b632efc8ef457d8e7e461422cc45908ce3c4223cc0611069032614b80c8870f234c12d438393f24f3c29684791965032604695772862532402e958501924e8435083c32bbd0b460ab816c84ff530ca6385b12c39080e57c8899160504c639d81dd05a236d4101833b0672055c0ae827f25a604c422b8f5d14d205b46af898e82630c6c969915d010e3cb4098858f070601d4778846f07fe34f21c1ca5f2b7629f2098c6331dee350486380751dba104c20b841507fe1284098427f86360d5c13f8ec486af3a1450e846916b909fe18d89f306ae11bc1c1961b082e10548a98cd9094209fa1c1c0810de2104cb05435788a2431c1c3842107090b4635280811cf61bcc00e93570cf619e490b82d106ae14c412d8a6908de262c3d84357803a4d5c534846f0cf619e490b82d1001616ec1ab90010f610d5e12d82d185a20d360408e7a85a319e40c3871b0af9061e0408186859f020412a906505b615a456c811c85230b1445641dda3ee1dd404091f703ba1c5409d968120a20ccc345801d0e761bcc46a86470c5a0e0c8ab82d1059e59e4113825506de243c4f587ba83bb47dc38a813b2d024144199868b03ba0174167834d12520ddc48d83570afa59dc0a8815b26ce2164148906f1fc90a4621082908afb15f400e86f50cf64d5c448921723ba11bcb6e43578102246c00e83330d161cec09d968120a2077c03383e52c0608e41ab8ced1cf2098c9ab8155281e122c2378a690b5e41bc79a4357803a26342ce928d269e560a0eec08102765a048288333003a0dc41b7873b0a0207b41ab81cf00c6077438d86bf0dc222b436087630ad24f6c832965483bb020439d868b003a13e41be83e50df21b3430885af03b90d5e040873b1bc20d5caa9471582765a04828834b22aa53a438a949506e207b41ab891a8e2b41443a081ef29ae1c52323c33319da191c3bac37700ba0dc23b1c08112ca2482381c3f122f109a6040826887ef1c64484414d810205341fb43058fbe1f6c3e287cf0e060c123b0c08103da21aa034c60f072601a494c4261810210ec1be82608ea702042dd8e7a8e8b2de45bf84eb09ba01cc8b08b7c8e4b1be43618a9a8e2f02043d446ed8102056c282469d87e21152342c0ed013519d604085590d3a1a442cb85a9001625d2057d3bf0b8202ba30bc60d277e386a26cd52b145d12e603c816085bb18343b99746845b41bc8648f431fe2419c01b855110f904967a18f91218a062c178855509b21fc4a71909d097243242b08409216e1d4c1cd8083024a03b4079907d0cc61d8c14589d911b60d2c30382dd0c2e08b446e4125807607cc8c8812529e21dd4037876089731b5425c44d983160bc43bd44b99f220bc42aa866723564ad43cb85230b4a217c33a90b7080e) (q (ReplayFast.packedGroup 6 0x157c20184190db205dc811828b0906377a36cc07f0d0a379c37985c50b1211b433383fb0e161c1c28487010a0e330c53b8cc52cba1b64645888b06ce21bca658bba8d0b142428585070d0a13f465d468585960e9cb67842e8cb70f2475b45898b121424283850d194213d46f384012a9d162628485070a1a32840bb82cb074e01fc95f84fd0b12134a27ac07f28de13d22c4d727085d13d6b6796d105960e9c03f84f51ae613442178655058913d6b6896cf25da379c68d82cb00720fec38587070a1a141c26d841909f613f427a8ae111f22b6c577846d15da162443684828b130b2c1d4807f2da25b3c97694c1072e3a0c7478e1504ea19442e388190f1a1a842c48e8a89eb5b4427d84db0222379c68d807f0cce1c1c0dd81b50e02141c0c8877d0f0a1f3c44686db18de0d2453f826501465ca45e144f3a982017494644f187920b2e68d807f1baa50942b185a309e2358c74f940f22da33dc6ca8011049651f474b82cb1d3a107c20384f51d410b2e24a818b0a12141c16584f31cfe2104204879b19de3a82278c07f07fe105432d940f00fe509427880a79aba35d40538d3e89e3104c342899f0ece13c46ce82cb1b211d9e75a82cb1d1d13c62848507014e13c47438799031620fc279468580fe158c8b680110d0a3a1c6ce80a71d691a1603f84950d0a51f474180a71d591a1603f947d1b31196e7458eb7014e367a2d1c6a100fd13d673f8d95014f14346a487f310c220143cd87670e1606d40df87010aa20a4c67780a7268a46a2241d6ab2316511a1f7c6a11d3d09d632880fb090501fe32d8de707de168c03f84131a6901fe32d85a309ea342c03f8d3907de379c70184a104ea0ffc69544f58cb6168c68684f502aa333a27ac65b0b460fbc6f3943b1a6e012c03f8d391c06142428383ff082634ac69a96af0daa2014400879b107a35f427a8d1f030a4a322d1c3ef082e379a1f7cde70cb601fc70188a10d0a0fbc2d18d251cb639542508d531b121fac3c88e9102ae389a3f5c7f3080a1d1eb578e488b470fbc34288a11bce01fc701849d12fe3ad46ce87470f221fcc1e596af0b451d1e74881571c750fbe45087470d0a00cc4c5898d132e380c2a98de700fe10141d587f10f363a441f78eb512ea3a1a1f7ce030aa60eac3f487f300fe1fac7478e3f07de371414b814e931b22843a38685006601fc701898d079626dc4c7919b0fe24d9c3cd8db31b4208f43da49b780fe380c73887eb1ced265e03f8e031b3a1fac6d0498d80fe380c6b587eb1ae91d1e4508de70cb601fc7018d251cb6263472a46859142379c32d807f1c061a146928e5b1caa1d1c4c6c275080a39223a3c68519d6228472a8e0309425ada342c8a11c061a1424e898d12fd1a164db88a11bce01fc3428eb51b3a00fc4ba89968d0b26dc03f8e03137a00f43f58d0500fe380c01e87eb0d0a3adc7468db31cea39dc41c87472c251a160208e03007a1fac00e807f079239dc030814902be056c2878e3f0d0a00a24ded6b900fe380c01f87eb1aea055468249b79c06228432d8d35093a262c01f8d0c932f101474347eb8aa61faa4c7ce030aa60eac3f6883d1bce25d4b5a85a39d0e168c738498b9c06154c32d807f1a7234d43f5c7eb2d6925d6a5b96ae9143379c32d841b1a35196e6f3865b2da920ee28685071931196eb6d865b0a12142c2838cc109f632ea41cc50d0a1654b232dcdf11c06196c2a6850d0daa127424984a1107239441ff8d9910763a0a41cc65b1c061b5426d854d013a143441c8975048634fc1ff88a092eb01fc72285a3085d20e636a854d1baa0ffc28688391a7e22866ae883b852630da41cd43b1b0614341498c371d1605541e88cf08597020c286850910720b2a32dc07f1bf9168e21e8c9e89e30a4c604407f932e01fc6ea447d9cb20f44675407f80fe262c701855308fa1fec24b849d09e23a744bf8ea90b4639c41f3d22507ce196c2f586c70261168e1e5898c89e310646f3447d92ea346a03fc07f132e263c4c589751c0634ac73f8e491aba11f420c8e8688fb11f473283cb02aa33c223ec83b093a44dc3f4881308fa3a0c3698e7f07cf489429988a11a4d01fe4cb898f131625d470185090a0e26f403f83e71c92128c4df43e79c0625d44c5898f132e01fc2788547137a26dc4fc84f10a8e01fc4db89c913790b2e28485072d5101fe28685091a4a34ac8cd87e90f721fcc1f783e907ce345403f85a3050e0cf41a582cb1a3d13c64de89fb13b634946958d370ab218d420c919b1a6a1fa43f687f3107a0fbc2788d150da603da4edc9fb0a12141c4ed8e49137f10648cd8e87137e1fb24fdc4a313f3128420c8e5493b727242a987fa9393142428384192d565b2c72a49bf83165b224decd2f1cfe39342a989b789461fea4cbc98f12ea380c20a8996933f14242838cf12d9a33fa4cbc5611a5e39fc4cb841f1d39265e28485072d56200441e94111ac61284b54498f8806379a41dc5090a0e44dc24e883a8ff75aac3fd94e2931b055467f498b9c060a2c6f38d83083210547dd8df11baa373c24e8dae8493092466a824d1b3d092612482471a0513c6284850709e125fe24e84a31ad525d620e8de68e3f35248b8871e92cb10d43d44961aa02406a4acd33b24711d6601d916884f3007488182790eb10676020819d087524f60d6829e8283) (ReplayFast.packedGroup 6 0x28345918b150bb22c22165cbbf0b0208d47608926854b18ec3a085db0bca4daa035c06b05960db41528bae85970d9416591ef02d90b2e2808908854b0dac1b68b9906da01ac96587db0f9e05b40f5c36517260af48f791cd22c22eb2035c36d06d62dd45118b7f06ca00740f581dd00d507ae39d836d06d62dd4511850116fe4b2c3f1884d03d6007437c86c315462df45c0846b2d4613745bc406b8e764b2c3f0886f0e722bcc2e286e5054a2e04235940113aa18945b18b770b0e4b4c6ad806b0b910a9639d85db0bca245c9b58bbf054a4b4a162cb7515e60c840ee8b7084eb3bf46e0963a84d7446480782e721c9092e88491170c3e445209fc60f027e58540664219aace06e410c4249814e1cfc33d801d154d029e04586a1014d06ee36f88d4814f1cfc211841d11e1019e18680670ad9022e20e842301161cfc478408b8c5a09a439f86970ad200742c985590d960d043ab86d10cbe104421287630d56167c21191f720a21dcc1e38a99155101fe2ad85050a81001e2d181bb014e001c735807f082e391203fc1bb000e0c447394007800e01fc74f82cb07ae393203fc26b0496022c003806d0a1a0b1413a83a91d6638f47558249092201fc745843d2e1e097c5a1407f814e001c71e8f011ae2011c03f89b109e6387a1d4c24b06230f5c0034275849609d4003426b8496001c135827587ae367a135c00700da022c13593671dc109ae125808b000e09ac1eb8e3c84d701fca3e824b000e040c086826b135a1e5c1eb87cd1c3e4d9c89a8db084d70bac16f8d4a8497022c003806d00fe142c16582c51cb236247138e55049609ac728947d26ce122c12f8dad0622382c17c8b2a84d70b2c72c80071b12092c2a5808b1c4e042c6a9826b0202382c16f827528b2395a135c2cb1aa6345c053417f84be2c82085c2eb01ea1254a0c408b8d4a01fa003c07f0d4a022c0dd80a700fe14240038ce51c6638ac16284051c760554717815b1a9e10740da849f1c7e38dc40a96a6800f022c1fd854900fe001c67b8cd504920b1467f810b0f321fbc135907b093e33eca378cd08217029c4d68e1d05be33446bb8ce2800f0fec04581bb00fe001c7358d9502aa358c8918791102605fc74b944b28fa4f0c08585650125001e1fd808b0376001cb5983fb0376022c0038d8d014e448c3cc87ef08fa127c1d4447d811602941fd4007814e022400e804100fe0b1403084052c820554014823902b6107407681b5000e00f423e92231b2225d46d04007814e00740208d6b1a7e359c248800688fb152489182eb0f2250643f9849f1d0e5abc75a43fb811606ec0538e731d3e340c6cf82c500c201042ab96411d66055400e8089047235c40af8029093e38f407688a8811701fc1fd940f1b12022c0aa815f100a354c713879b224639621fdc0a700fe381c67543e9830a000a045c08b1c990ea620d8e70800f06ec053850d0a12142c202826b0fd21fcc409847f000e03b41f4802900c239920dfc6df066106ee03f86a10752029c0dd841d0596120a0ddc3a908fa0b2c0dd8e5902be389c6c481551aa6448c3c887f3011506ee053847d07f60f242a78e8b2d5e20143fe879b0fea06fc41c8db100be057c41a8e3d0376367a23ec47d07920f2c681447d859611f2241c65b1cb50fee05384050751022e053841d080a1d1c72d40898112022c2e843ef9c1a4b4a1d4c2cb1c9a01fc1e483ee859701fc2b196c7014d0b1620d80a6837f0f2403f81bf0d425aea0dfc3cb0b460f2468141bb847238720dad3c3088a1c5a0bfc4992d4d029e03f8483014e52740da85070a12029c2418ae91a360b2c0bf8a7701462eec1d3842f0bea14b46f841b5814e142428382cb02fe120c574850d1942379c68d807f088210f420081b503160b147388657091a0f2c08585d119fd06d605385090a0e0b2c6f3840109ea120c2868ca107e610f453b81b5037e1c2c380846d19864d145ab89e700fe355c6b583c907062aac6b8417f8a12141c65780a79bce0b2c03f866707f61c1c28681bb036a06fc380850702fe136c20084fb014e4bb41d48c99196e31942368a6f196a1b6c446888511161dbc3e7886f0692099493e822927e60f5c07443a989ea35141d4850b0a0e046c61543a98906142c2838ae6814f120c285850715ce01fc0bf84fb1bce100426d84831a360b2c01c866707f61c2c38381b5037e1c0428380a7107632dc2368a6f023e32d49a289910db6222c4378d9112ea1fec2a48620814f05fc6f38419080213d468d80a700fe05fc27d84db0cce1c1c28687010a0e0ea465386db111e1f948fb933118e90ea6165811b1a360ea40bf84fb1bce106420084db07f61c2c383850708da13c40518a7f10da29f2278c4db0b12131c27a8de705960e9c68d807f193a1e4435087f32d563a2c27883d71cca33c422285d08b13346c165803900fe199c1fd87070a1a06d40df87011b223684b3f86a1186e367c36d83d723250b161658d1b03161264754417f82fe379c2368c9e82ff0b2c1d3807f058a0a2c2c492ab07e210bc387817f10361c1c0dd850b0a0e31a453a8cbf153a4dec5fb46858abe1ba42f0857b0a81162616284831a3614342838adb0146299a162c50b0a0e2edc6f3846f05960e9c1f8842f0bea01fc16297270caa1342241cde71a360b2c01c807f030a1624236801d0d0a)))) (q (q (ReplayFast.packedGroup 6 0x5322040c7210e3205c4130806b003a07ac04085630816170c8e1408182e2066c0d6806b0ca602040e581ed028209d41fc822702c102061b2817106da01ac10182b301021a54351824902610ace035865706da486c95f84868103072c130814106da0dac0408aa911ca55ac5bc4081840605c40e581ed02824b94b2a87110e420204113c0410dd9080e1b6836b06ca05c40e58261028245840f5820303ba2aa2101d08f11ca06b45bc8c23212255ac25a921b211507ae352806a82e3072c1b6814106d609840f6806b03d6080c0ef82b302e2169ca4d822321fe41bc07f82270d4a2392113c36d02820dac13081ed00d6072c0f5820303be0acc0b885a72936088c87f906f01fe1bd40bb902f030a1d1484886a3044d0ace03586f5039607ac0f682030b4e09841b682b320de1d4c54f42b380d61bd40f68653039607ac10185a70f5205041b5836d04c21c64390833103be05c40bb902f030a03fc11387450d2a2392113cf951fea433483f832b05ca089a101c1cf0dea06ba0e5c145025604a40f6806b034e13cc0e58365022209840a0836d00d6199c00e836b0dd61b841118199042617e487f81df05660c648378e4701fe080c15f8b7516d22e442fb8b84857f0afc5168bef1e1e2dba15fd1490fb647ac15f8a2316c62ddcb438b70857f45243ef87c105e60bd416282bf16ce339c51342c5a2921f6c8f58739170e28945b2846113be08f4327420381fe2bcc5818af915ea2bdc8a487bf29a5072e095806b034e0d941b68141028a04a40f68261003a0dac36987110e321c84198863b0332077c05e91031c8e1eec14092d320de072c5048afd16062be45828af115f603fc1018a8909ba2c349c98e0f275e408421c42b18d464b4a130c06b06da157c00e85e10bd6470c116c6a10261089e07a8758828301ac3798140800f001c9a341c1800e0702111c6eb0dc208120f5c6f51949050619d806b02820d320a1c14313763faa0a1c03f00763e2a0a0c1410336069c035850103da050c0ea871d0972503c0f5856d088e545a0f5c2b10d42096a0a1c2c5028314040a0833b0535050619d819900d61b84094850103da00740a087210662050c1314141833201ac37086eb02561404279812903da007497282050282050ea0785af0f1610ba0a0c26310ea156c3098fb481231a84131406b86da140411385eb028207ac0488859044e0d94991806b04720614111840908463d7420a814284470504048961b03d621641138365264601ac7ae8239030a0a6c20e8222844f007403581eb05cd0506113826106ca069c04881410da60614237842d243634c4116422784c2066403581eb298e41540488227061a096413185790622033c1fa83c308a90c4603581eb0122098482a8227003a4c5a186c01d262e033c21b426186ca098404881eb00d600741869323003a1c844f59317044f06840cc88d3044e21d215ad36704b50986048814103d601ac00e826102aa0962130c5e10dde06640d086e510d6258c2e742238afe10242118142828301ac39e859f2abe522a048c1eb00d614041b6809104c20a6c094812b1a12440c1118141057509861b682b501230d9428081eb00d600741738091033204a409591030c8d0246280809124fa07ac035836b04c20a6e0f681af194a073c49b81c284c3027421188592c36236a048c1ed0a0207ac035801d0b6e0a6c04889af035e10dc37286ef04c609844c488a4861b015c3a042e78e762a82165c4d908ce11a45e042c5803a3a4c3bd42b9a1963e4484e845f1fe10ad62f5806b003a0ad40d68594856b1cf4a93863a845b2e9c11641eb867601aa0a1c9d921963fc47a190b70aaa2a0a07fc2c503ba3f8457c831d15e90246048881a80d7050c03581990c8e01ac0cc81a10e361c4c39081eb01fe0db400e81d50d1a084c094812b1b6a391c474421387ca1eea0f5c15700d5050e07f8741026b007402b40ff86da01ac0d380ff06ca068409a906f042604a4095814322063f5209ac06b035641540d080ff06da00741b5813515fa2ebc5cc92cb0fb647ac3e781eb042604a409581432206391c1148ba324f6083c18c87a2826b01ac0d5836d20aa007439d96770e4a2a8c54c943b026103fe39d813481a3034407f4135826a01ac0d594c720aa0d941b6801d06d61ef437c86c3056a0b149728aa31fc20d5c57f42b586da01ac1b281ab026a531c3de86f90d862a6c84880850e8904d603581ab20aa0d940d3836d20de486c6da943b085d01ae39d81350a020db403586f905720db415a801d10863b3a15ccca520de07b44864135826a1bbc37283db2bca04d437285db11710ad635581358e7604d41b681dc854b05b41848858826b0db409a8721054a0ad40538130856b0db415286f7026a1c6c03583650da6061415a82b906ea1724a748ebb00322b5c7e68ce905aa151c250816d117e417215cc06b06ca0db41b592d303da06bc0bb957f29fe0ae215acca51fea3d1c146906b03da43fa152c929026b01ac1b2836d003a0dac2ba82a505960b9c37386c30d820c349698135056a0ae60b68b1716422c5458f92a3161104d638c895f026a0ae2186c06b06ca0db4186906f03da2a7a186c36d06ca01ac0b681a3033653242d9927d147638c2173c36d06ca01ac00e82a50596140437c42cb8aea1714372874102da0b2c96988dd1642) (ReplayFast.packedGroup 6 0x4867f8909d135a1e643f781212336432a090cff1213a573c030858304b601f4008812128fa430a029d07d05c20c6c079823904c63fc4029909d0aae506425183998d42432a029c399207a0c6c1318ff11de2044435090cb221615549b38f4300a642aa1ccc31b041e096483e820f063608e412d8ff128120be4170909d135a1e443ce88b11cea42aa0dfd61b24622a620c3c6790be2178400e934f0a82061c0df858486f31adc229434d8dbe0d321b9c13b29dd0c96443839f15a10c1e316827e85e70c6c0bd900283af3ebc4988fbc83a320bc27e8c1283931c0c23741a1833206840ef41c1947230645e4947f182d04560f495cc81df0074318826911be4e7c35594092876104c20b91f706e603766529226811f079c549405383e6014c036839910b208e470e83cf0eb61e443cc83cb240e023c06e80ef2ca603cc842907920fa1284209907e81df00d408a81d681bb072447780f320f241fc209907c811f08e442c8e1d0f2e1f3419282f70f32481c01a832706f21d6c06c80dd04b2083c15e81d111de023c07781c10f921f8c18386fd0721074612c88592aca08e47e281d107f643644a582f303161054860838121bd074624d84a10b3a165c11c916d001a004411b83fb219a3e84331848d07fe1a5c353808103a10fee20f8413080e25b442a90b7070204544cd43f99f86442489d8f17227e23448a0434f840a0d3c288417b85da05ea1fbd201078e2d241908c43188e29246a88c4a833716940cd43f3a77e35fa1f2d36704b10f6e3a1844c87670cf40a18db919be33648a9863907550ea65358d5904763fac11d83a91f36409c842865105f20b843bc43a984763da411d895d1fcd0e062a8829315050346068940f212d03463338417082a1eac1ff8417082a425c7c480d11eae441c01a8413222e062ca2387650f3221e480940d18826425c2a684171f123cec848908b006a062c36a80d086cb3a8c969434d8dd208121a4c1dd1e5d0d062329534865f0cbc1598e4a865f3b5c8908ec68377493c2ed85e50a6606ec6b2427fa73e09a20fec5f10bc216c204ac1fd0b6e4ecc04a95470c8d07f60fe841904fd07f631a81fc84ff4ecc2db832f012a551c20a85d104c607c4379901483fb1cec19785b705061b141ed84190ab217040fe88a50d42197413f432f8b6e4ecc04a95470acd07d62d2839b0a8e15ac0fa8853235a1e4433688c0863313548c095770d950c3e422884b0f9e1db41a481b901d10ade2de846e852f42347788f91213a3c04861426d87963e32118c2b31eee0bbc81640b1973e2a4c5b7407f978256ec5d0406988aa45e470c401b803601a420b830f2bbd006e034801b1086029c39f96391f060cec0ee84c880d3006c20b873f003a167c318806900fe47ec8c181cf038e233c06682690d32237c4fa407f814e164c2cf82690e320adc0ee892480d31aac00d84170b3e07748b788430199006e053873f003a02e45fc80b10c62006c03f86910e7e09b41ca89488037029c39f841b003a02c42cc8bf910b618c42cf80b70172105c35582690d2e237c00d80cd046201a414b8e0880d32fe40348372846308c43e589f6803718c4134859f106a006c37640b1882e0c3c05880a712a2057caef40b186320cec18c8263016200740538bf9083658e439f863b0c121b3418c91f7004e02e4236905f0ba20e041b94319803a029c5fc873f0c76182420d96390d9a009c05c846d082e0c64b0a92d3129e1a9496980cd02aa4194a3e963b16910c6600e80a717f21cfc31d8609083658e436680b1016e02e41879165066624740f8894f16310c4635688ad0d162efa15bc73f003a183c7c189f1056d0c3e053873f08da0c3c35595910c750c3e23683c5082e4f0c066430d80b61152185d0df051e41c217fc7970a461d4217ed06f0fa50bd600e837107ee536a179c40b07fe252a162c03b0f6a1e64903879110260bc46e396df09ce466215fc3b31af50ace1758d8e84c34d2c2b6423388da5b4a116c9cd1fe1020e0418a83288e147472142278cf619e490b891a8413461c1c74203a3460b1a0ffc01f059a0a22026c6470ba201320b8c8992bb5045e379867b0406045c37a842f0dd61b8432c81ff041205c434584f90b72485c8a1886b2d01082610181170dea10bc32c86e105b214f400f843f0af9080e32c820304120b6a101c2030413004499042038cb20b641b181dc822f1964035811706c63a6c0ee82d883d73bac4c88ed2833700c4104413d8ab60f6c2d04117833601ac32c82db022e101420b8e9b052e196416d801905ae1bac370906503d604f418594eb0d46577a0f5c6eb0dc219640ff8be705fe15bc8bc854124ba11ba09ec65905b60b5c09e80192cb6072e1be82328337196416b819b065e224a0cdc1170cb20b5c0cd81cb061e088c0ff935708dd072e197825a833701ac32c82db022e101474d829705ae07fc2ad897104464d3c237411780d6196416d8e9b052e0a2c16b91ef0dea07fc369819b0ac6102c4b88223269e450c8858a691fe242dc86190c52192419c19581168337196416d801f0dea5cfc16b81ff084e1bac37084f926ae364a0b8d34f07e624b20a0c01d2285020615082fd242d01ae1b6806b01020d940ee942c810302040a0839500d60074111860b00150506040836d045a01aa040c06b06ca05c41b680810ea6)) (q (ReplayFast.packedGroup 6 0x11c015829f04ca004c00881cd00d60da41b186a10d4e1a5c134827f069e1abc5918a85162e4edc58a41cd808e00ac14f80110d421a9c34b8269069e0d4c59289490086012c00681ab283a3742015c043009600442e2802b0b0e07348ab86a10d4e1a5c1a880cd215a17d41a78b2516422c8c19f95bf09d22c6a1a7c34f01090d4601581cd0ab217bc10b433f88d61b720e6c35100860aec23783930056010c2ac83510806004c12c857928ee178c2fa800d22f208dc14c81cd067d0e4e015800d28390d46015804300960034a0e95da8057012c021802b01073fac76983d71fed00ae2f7802b0096010c14581f1008e399caf0840308de10cc1a881850106426c77783d721790d46021804b2bc2098c0f8841917d217d44a74085810a05ec6f48ffa83bf0d4446281de86ab14e464b41ef83de0e4a0e6c22100260044006853713060734b74433f82562522189c35700a5023e94e8a411862023c5e6430da53a0e446198ab7126630b2034c6a700d10bd61918c2485bb4f5c8ba8d4885b33c9c7f78feb134e4842034c03d023a4194a0481550d421aac0a4922108de01a430c96f105b2480418994090b0e08a416e8dbb0752285c5a6947f169d01a6832803d023a48843508155281209a417a86cf0d8a01742818669070639d423786ab0b0e0c3422080d500d20b74b4084cf04d50c361aa85d085eb09a401e846f20ca047435586a102aa0b6c828896926fa50242c38859052e0b761148a3d184a51fc613403d8e7e167ca04906502aa1a8434b86ab23ee0b7401e863104d21ec417a86690b3e5024405905115520c3476e42f58b26166400e86cb09b61cfc31887b10b2600742cc89850b3e202c8fb940920a20c3417a8fad1db90c367ce8dbb056657cc55442f592d250241d48aa9163e2c4c58a8825163900f601e82dd8b3e47dc2c9944b0d2e0a8c2cc873f003a115c18686170c1a46149be82dd08a626142da8763039e0a242f782f4861b115c2cf91f70b26512c35586a102aa0a8ca0485990e7e00740368459067e3ff418688b922ae22bc2f783070d92197c4b4969707ed0c3639f833f2d16132c184d05f0ba10bd617a806b13d103c600e8986805b03c44fe80f11da600b479342fb8e76015c102409381a6112404983c281e3055401b403b9f1203c401d8f2885e7325c16542c98e7e251201bc0371ed200d479342b98ac619640a04037807600dc790426b85e609aa04bc829012e077a14bd61b098a4802120c73309fe2faa10dc6b5271507d60b3938a83e7543cb0a8452827f15442904125882a014a091c0610619048623783f508a903d608b8954816b00fc441405380a602d4a1d8007007a576a05ac12100a5001e003805301ea00f412195e100cb515c263941d00ca191a029c03d000e3e4401780b5211a122c02940b5807a00bc355825d26ce02d207ac02f007a03d4865809101ea1a9486540f582463fc409f80b5218a03d47c884a1007a0494778413f8246431407a8f9109423fc4017803d1de24d9c12e8125a2160492091c0f51f2243142508667005e08e415c40f582420e64a1d909d218a12740ab81f2805f001c245812301da00640838103007a3bc47c8802f20fa03d435086ab2dd2432c84696951fe2385c10d903c8247001c24580f5007a3bc4a3e92210a7214ac32f811d04d21a9c3558917027e18344e89739211a50ec81e8811048227ba07ac0f5000e431c0908f91016a122c83e8ff10246432c22884a30c9642749b3841f0842101c81e90c910aa07d485b4123807a001ca3e80112642578a090c00702ae0484121909c816b00f405a40f581ea3e4414b82c90096431c7f88123211a0bec99090ca85f7152c003803d1de23a443cb885f1372122c83e42c982ae109214bc0f51f2250ec09186a1219607ce01e83fb2bb5048e07a81571f2103d6003803d1de200bc07a87771fe204440f98d6d024603cc83e8b1b238a477c1848e1683e700f420886a51c2e2c6a07ac797007a3bc47f880f52196104472b86a1218d03d67f8879703e5001e861803d1de203d48658ff10062001c7c88d6d1b4e001c7c88ff101ea432c0f9c03d1de23a443da908d0d563b6a003c157218603d414b8007207a431c8658ff10c9200f4778908d0242098c1768e91213a1e5c42f94e507a23de485584072a61001e01e8edb218e432c7f885551de200c40f98649073a378c2b5805102ae423474889590f22239c64d872f0f3a214c10f86b10b8e0bec0034297a18603d4865943b213a125c01e81571c2e15fa07ac6a501ea3e443508121284a427207ac03d1de23fc4352908d01ea430c088849505d60a5c86285630d42431c13191230f221ee41e888fb215641f4164840705f254c481e40f581ea3e44a1281570d421096090909c81eb03d4208c11110221a9484640f5a18603d401e8ef1005e048c3bb87970d42431c72b8ff0807b057c01e9409007a503c8658ff102aa3e4484682ef218e0ebc2b090c9055a431421084071e86215405590b6807b05547c8909d007a04861d3812102aa0e9caf041219d7242347c8881102410fee333857f1d7239d470b409b8aee542201ec15f211a00f486186a12196427407a809a807b1a8484e90cb0946154c0af908d007a0fec11c943320ca41f4331922087f73fc484e90cb0946057c054908c8243578c090944b2b9d) (q (ReplayFast.packedGroup 6 0xd5c76f83bf25a50fde59e8e0f16210fd600395de865f0c6c19782b312c20bbc7b883cb1edd0f9636086bf27b622b21edc6810ae212c211ac5eb001108be20486ab0709002600491f706ed07ceb69872a801300242f781ed02ae47dc2f581f3045e08d4858422fa3ee07b42f5822e801317bc0f6815723ee17ac0f986ab067617bc0f683db001219021edc0530bce17740e78175133224ec969872b2da61024af041f3883a10640f9422f8846107c0f9c97b035d018e117806303e50efe33783da876728ec02943a982b6193410a43939cea0f9219bc0d7066d0dc6205841708990d76229840508a90b967648ee705ca3b4a140c35d16c20a04548805d16662d745a783572d122c8a1aec35d05032c8c1408b4f16aa2d7450f839316c21cc49a9866d06e22d649c3847125da1c141f183f110462d1a1c9c281169e2d74275835f07250a065a78b5d09d62ccc591811b050247dc59f4393a46e2cfa1b8ccfd103e129a0c9c4ed03250d760358a90860f57f477b4281a486479c7c0422b801a005c11588b282f300740a4815b00f601e41408179118a1742164ce0d11b109e622e80528123503c0484261823a251a12cc73b0dca15eca259367003a0984183825884c3007439d86e50af607f212cc2592bc904b608080d7025901fe165807f176209840398bc106ba0dac5c08b952d122f12130c261178a28bc0f08bb1178213ac28a884723ca01fc5c0955906be2e52130cbc12652212c3b6884723ca2124410882717722ec42778a2f03c207745c78b8123a6046c3369205095206e41e580e8846b18b445d40ad9b7602b417682348357007413041a78356069a100c05d00d60dc20d5c05d00d64e420d3c0d7182e069c41b87d700ba316c0d589ab191506ae8e6938d057a414462041a7834e31fc13c84db00ba316c10081aa84f331fc36980d703da06bcaa7817519161e1c62d8201912e32120d5c4fd1915069e0358c9283331cac22e82010fa5029e053801b0c7904aea6182c88253457496940eb886a21c206bc39901d617bc1cc80d7033103ae0f6812b02520e4c0754199834e0a7a06bc399025204ac0f680d7033209e206bc1ab034e0e6414c83a907320ecc06b958c8767005c44843a980ba5cd21ccc05d073108de3a68237051e0a4c79b439da71e47021ccc06b23ee0dc21cac43d085d0e4e00e8e4703dd0dd62598f7e86ab428c7c590a720720d1483c431389460eca185c033007e3b4a171c30b1ff50b1624982c4855f167c30b425184a23b7a083c10706a90a5e318857283f7028c0f0923a8377050c5ad417389462ea207bc73b1529022e0fd817280c3075438b400781020abc832801d02aa47dc0af806100da530c4568d2d000e06ec39f87b106ea480482089c726fa0e4a003cd2d01020abc832815523ee057c030806d03de001c293852b245a4884820937d0115001e0af808100c222b4a61801d05f6001c0f78d2d01020abc832815523ee057c030806d2c92349c07b922d244249f4820808ba4020e4a040c2af23ee057c030815510b200748ab94090ab21a5c3538269052e15a40458aa901010abe00381dc846b0b8c1778f6a824f455c0c086970e8102b67cd908505c236ea003c15f02b64f5400e815502be018400380ad083211bc2018127082a2164b0d806d147a30446128aa912e624fc8bc8bca824f001c030815f003a02b420c841502aa23b442c8080815b177c2f4808a800f34b42f780068117022c01e8ed8800f01840af815510b208d40568b23141a11a400340ad8cde049c7ae9367015908d6093906502aa018418990b12bca04742bc92212d0229ac55441279a5a05540af8f890516018484b8fe92a42421a040cf5d1db90186350812700c202049698312824f1a84030815f024e1834157802f8e5600ba093c6a1024e018604086a1046a01841ca862f0b52161402c43958abe0074237823500c2016c35b934f0cae1c4c201917908321a840af81550102503c036926125a609d41c9cb0f166e2d344b98a16846b1a7c41a90650d4205240af81550102157ca078419080608d4349965b28fa11bc1a692610726141433e4393803a4d3c32c8275155224821a6c5f5026108d600e86a10102157c2ee862f0b5211b42a083bf0b0902062af805f02be08d435080810afa1a4c148c34d052108d60fd8533046a14e432c89b286ab248ca84426fa6ce03320c9c193265206e4137884686a711a43f0886f0fb647ac3f1876f0e6e180432793f326b61f9a040c0812c050d4676f92d2869f0dc4035836e867f292c2328a4c857f119c648428d8186079c39b965715261f6c2c391eb2dea097a13dc1e303ce27fa11bcf63051a41d20f7c46f005504561ca8726805729a4029401382ae47dc023802b053e045413d80430026096409582631b0e16744534115822a010c009826304b215e40069051046d0456021801304b2011c0158011001e31cc16a8d7b04420d52009c043001a004c0f890ad2d2a07bc021801303e200348569695008e00ac14f8ee5258600440958d8720a20afc6bd873d0239004e009802b0086012c02395e12bbe0a7c007800d077e3c4c1e184450a620a243ee804c8027011c015829f0086012c008800d00263b94066811d1af6507408a41cd9eba014a08ac0cd0e361c4c09e8085164617e42c395db08ae283408a8b208027) (ReplayFast.packedGroup 6 0x4c42e8843b09aa08e41c180fd14d203540678f5f06e2072c1668f5d109e08c46f6900f222a092c09f41cb82fa122c11c940901ee0e0c07e8a6907e608dc1794131a812530c0e784530055041602b83af0a5605240908037020a073c4b24105a81205f41d785272896530c0d783710055015e0be801d02c2070c766817d09161c740e1965503aa058409c8105024200dc02b813103961574353956d099d072e1fc83a106ad04c638e965502c204e40be848b0386075402b8121006e08e450580fd14d24efc43a40fd8ffe072a02bc1050242122c01b817d003a0e0c39d80fd249610242fa82fb00ae2264227813122ae29a493a8f852bfe56ec03841d589aa4fbc330867083973f0c8a0901f283644ea01bc03702431a9432c940f06e6058207ec8cd2ced00de01b80fd066655fc2b340fd806e11bc02a83ff02c2070cb2a80fd0efe11548bc8875052d03f62378139298611541e1853306e5034e23780550386149c2ae83ad0e2a530c09094ba80ab0ffc0af83af2812530c293845502460f0a01bc17d08de034c22381cf07fe122c2698417089600dc20a81d508ae00740e58161075e503c06888e30a860b9c11c8383046203f402a832681fb40b481280fd1eed01561c1929d26f2015439b859b056609ec1868c2b08e630b20e5c333171216ea0bec11f066e0ccc00f805d00430b54a5982d6803f0ae419b81cb023e0ccc21080210d360ccc00481310de255fc1b1856705aa0b5c0be801f0a721c9a1a2c04b02590cde08f81cb066e057c0ab82b906760ccc2098407039a3efc53483571a7a259a19bc6a5023d0ae60e5811f001222da0e5c6ab023f0ae492f940928761a843538413001a1c74203887f023e1c6c0f7860f0b3e072cb4090ad0e563d8208fc2b908265024a1d871d24be0034203887f083e0cdc3508a69023d0cdeb1b82688573104c15c833706a21c741a294c32642101c48f4337a81e530c19b4351a822509429384072986593a15cc413083e0d4400e8a690e7e2654b608bab14c604ac15c860914564c842b189b3001a003c008957500523aba1a8c41300a50d1620387a12c9e1c742939410866f0ebc20984072ca10cc6456893481570a4c05542fda0ca4882150d5b50c490a6e5a6929d166d03b6076947c81cf1b54073427fa1ba0bbc7cb42739f2a40fc86c834520fd08d606b829a845300241314227a0ca0cda014cfb30052011412f421d90b24564042421b80a602147ae4217abf23da20ebc1d71f11078e0f381e3140d06ce10b90ac830700648eb8e80823f1ffc1d941138d1645ba005c59f0016044c00e8599273e09a43079603236a167c56c94ed2bb504562bc859f2039002e00e827f00161cf42cf862d00d61a84a638421022a033415190650082210c0ad843b06c6060a08ac15f001618b435094c70842044caed860d2b2100be00e939f0661005e8db820c8017044c00e873d0b3e00bc00491850c7e1824305800b03f2045421590ed002e0a8c90e95da822b1cf431f8609101246f48c2925f001e045414282fd00a500be2f58113003a1cf431f86090c16002c089873d0c7e46142cf81f9023e502439e9185215a00ba08fc0cd08560a8c87641138c62036e00e827e80e301c4035805480e347dc63f8a6f00e2319465b89e50fb61f3c3f1876f00aa079c61281ed01ae036c0898c4704364e340b19605195d044e117905102760ccc15e81a327d601b40dc846901d1036e02a8c2500e231948fb8a6f18fe036c62380b903b9036e0f38889195901560388c6523ee31fc1178ae125521f6c3e78c2500aa087465b4055845e47dc63f807118ca2b8495487df0f8a30941148c47095e2b84537822f23ee01c463280db023e2ebc2fa873b003a31fc95487df0f8a1f8c3ed87cf0fc221bc6128229188e027c4078167139e274c1a391cd0d5e1c1435c86bb195e13e40fc9357044e015464c87c725b2019c2a2933681b7309463f92a90fbe1f1453780db0452311a06dd2a90fb61f3c61287e30f0a059c0f3818d02261dbc4e789d303ba414414582bd08d20d1c0d986bb01b508a618e95791959088e9ab8222843b059c9f6821b057a087206dc73727fa4b8407280bf018209cc06d935e843b41446234071845e47dc63f8a6f046a01c4114805d06762b841a992a880e308d411c822f14de11a48fb8c7f0e6e079c4e789d305420bd45d78c25254e1f7c3f188270f8a1e1402e967915c2047c62392c12ace0c7406d8071037206f405f818d02261d243cf8cad27c60f6c10e42f5a6c607ba11ac22f23ee31fc39b8a6f03ce2d348e4858f0c8601d41148c9926fa083c17a824e836305a406181b0845f47dc5388c81196a1ce411787e3109a4f92117d65714e1071e0c986048347035c91340678df61c1431440098676019c0f781a30012014c20183331a79068e03386ab03463eec969828108de4df4004831b0b8a0ce47628e6307ee1c8ca948b0a8347002402940678bde0fea004c6ab08ae0e1411785e70bba1aac22b894d122e47dc00483bf045e17ac1bb400986a21aac39583bf045e00240e392d308ae019c2148ea30469019e0d18066838f05d41a74009833e08bc1df81c70bd6228c00441c7838e560c21d823486a3115c35583a5045f1aac22b8a6906ae0d4422b822e870b10241c243fb82be08d21dfc89f08ae3edc2f7840914d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4433386a1281e04dca4d873f2dd2009cb7f813913de117426d84fd01c1052e5118b7f0e46119c5ba805306d611b45c18d5116ed04de47e8c2529f647dc60840e1826e052ca7d80e1148e296452a95451465052e0d3814b14a634a20a5c7c703ce03a4b3e933d0ed21bfc653964d198104de09b81a7064231545258c4f03ce090209bc0e1026e48dc5238a592a8a295209bca31064228ca070c1e90a2a212c3b6921f01d2030c5e74081810204dc070818881030204070810580222542040d40f034a052c83281ab2b2e038439f96ff02f2041404081c314f61dc20e1c3170792180a0d5c227034b0414070825a831300449e6414b820a03840088ebc826f0384053410581c2029c008906f0516077439f80e1002258e409b872881c3038401e40eb851641bc66f8cd922a60c4c14340e18b3e419415194090516007400880411d1a20d405d916300b607b42d381a50d4217441ce817701d61cfc00d85990d2e1224213911f04120812040c28b029602042cf884281030a2c0a580412a06062403c80e10e7a0204b7f8fc10ba10386145814b0082540c0c492ef002206ac2e88089020a02ec142905f035a11b49178fff00a64dd439680bd013a01b41a1846701c2069a0d5c5290516052c0209503031201e40a4815b0ba2022405d81ad020a06acb6381c2820b0a2c00881052ad61d2c12d41c3802211b46ff41898516210c0a54179a1d20044b60846d2785052e00887aa827323b4a3e81d6826f0044371859f2c721322098c0110c7d048627e802a820f4df40f741058b3e4dcc7c140dd802218f2069c0112ddd0206008859f2e21016644384b6802317bc008403781ae0372015c0d72a9d004601b802b08ae0044858802b08ae004420497471a5a00dc004826303e21caa01bc5dd0b3e18b4134808100b21d8c01b40598e32167c316801d001203343ab8348805700ac23680528057014c01585ef020a105420e81550c6a0024003825b0832100c11c80110bba016411280d314da270c4eb9623213624642c88fea820b18d4004800704b6107420a80110bba016411280d30a7e041202cc6370c6a007400485e700b216a445e41058832001c20e8155082a041c082409babce270c04d89c4820f08e431a8011001217ac11a8073200a041c4c883c91e56062c7b8410780e640144c884aa820b18d4008962281a705e4003402b824a00aa063c2eb031612843c987b481671b7c1be402b80220ed402940118022167c0694011800e02cc00483c51c2203340638189001a00441e0802a81a702cc00483c504b502ce30680b3000e033e2cf83a2816702cc2cf822881670024789950f019a1584a08840908da1c74b69409b893e02a202bc33f08ce11a462940558812115c2b08009031245b41d7800d14d21c7443f4037831200ae20a8037005609e420485612da60ebc004871c806f105401b8009043500de8fb86f3006e107c2118009281e1a8404881f1082a17bc204805306ee112c0f94037882a014c7ae802b8012015401580370ac20ebc20a874f04c607c41ab4037806e0156a128009010900de004803680571584004802b282200de35080ac80570494015824308ae5c5c4a6801d0ac21a0ca128665223e270498e80d706ed00ae00484572e2e1cfc51582e507b23442014c151001f003c0ab800f0d56003c19d8339005211bc01b905107fe34f422b831b25a63724352816c8053003c19d803720a200a402981cd03de0d5c0b68063056100a6007833b006e41446af81ee801f00dc828817d005611bc20a83ff001e035ca12941128760554293852b115a03dca9b8383074209ac01481cf01aa120412f80ce8053035c43e400f80560ffc237803700ae003ca078054801f003c9b3802b02fa11bc221803707fe105c20a8161038604e4652809b020e54245058ed109a600a42be86e12aed00a605680f7019d003e01b817d005611bc1ff8057082e105422b9051074e00748bc84550e261c6c30886150d9a02cc33386a12642503c38b800d001e00440b081c316da13540148ca51da20e0c14080cf020a034c40e8821105e2124a998a8f16a62d7c9438b5681a712a4069811b151504168fb829a81a712a4252811b08e62a32067cb1f150a2c8458e8b1b26a62c92059c02b02fa0ffc237803700ae115438d801d01a6015420681c309ae14ba02bc17d003a1c7402283af281e502482d852b066100ae01b817d005600340078011009601240228161194a015c05980ad039902ce828871d038602cc0be947d0afa033c22996d926ce282c76886e106ae0e0c86240cf8d3e14142be85630d26070c0be801d06320e3c148842c816705f439087130e36530c44c947d09aa02cc53490ed085a0d341c18faa8167530c38d8713003a4efc9ab957500520e0c34483571f55015e015804b008a1c740068037003a1574a0e86a103de56dc2978d3a8057497c01b817d00564c8413581cc805700dc0be916d018e4c84293852b01ee530c02b802b2c9e0fc424381370705015e8b685270056007472389531ebe5b6409c944b03460e0a01bc34502fa00dc090805700120ce419986ab02be1aa40a5853d019e03f41c1805d01d602cca5882d681fb2e2437c40cf867605f40e694d11daa0d5a02bc121091600dc0be801d00ae34b402283af281203dc29385290a56530c456944b020a) (ReplayFast.packedGroup 6 0x1064b2480092a1222b402c8062812b0244012801103de004c0298445000e00b420184192c920024a8488ad00b20254031c3e709a2098c0f881a100c502560488007005a004c029841d0806004420c9649004a0024a8488ad00b2586c04a936725a6596c40b82a704020d540e98208812b586c26891f700e256ec63e8c8309be2fa2048c007005a004401296492895004e008809100263d72048c45700b25782009c0090025018e78c8be8804b018c20a83f500c600240128419083a08d2031c05921610096008806303de0694003802d2c920024048809500a6106420a96232bbe0fd40aa823904b6009404d853f05ee05bc30381ba812b115c02a90b080c7018c048c41d084642c2031c00700220b2c039805308321054b1195df13ae062c0aa89c280b30154092402d805a002439d805904b617c42f081fd01660a1a02cc02d0012001c00882970562161c03585c5055617e40f7861923ee0164487807f059656f40584059a3ee00b4004800700220a5c15882ab03de18642fc858700d61714031809108ca0162048c0110b8a02442348cc914ba0e7c311409180221714312811f10e60e7c96c876f14ba04645ef4063a3ee00b4004800700220a5c15882ab03de186437b85e10492161c03585c500c632445768bfd14fa078c05180c3052a31b495582591862330c0b4809100a6537c20e80950ed647447a691e505de0632048c01103de001c22b8055015e47b4aed82d30429018e00881ef000e171403192ab012204dc05dc467140d024604895bb246e119c2708a7881232f840a28c8d14be13840d8406380220a0c0318091045e13ac922897920d502465f09749146d018e5699749140d00b60038011001207bc09a802d024e36d2016c6790dbe0a840c34025801251cc031401382aa2162003d1f70022004c00385f3004a0d5c02984150bc608dc0f780090532226c93e802d010a0abc42c402d80221a8434f95df04262032012c011001206cc0f84013804a004c10280090d424d9c04890b0804b17d400980090d42098c0128155012208e41458419017628640168cd7132236947b4402d880610640048013012217cc11c85f505163d6cabb972704d62e2a012c5f31b55004e00881ef04720a2c004829d0026096c13194c31a5a055415a885904963d742c1805306f21064225961b164e3d6a009c011001200b4012801310b23d748038052802700440048013287604b410d8419153208d48b540258bc6092432282390516002401280132876483450782b9025a021215cd4170ce621ec7f54025856a1914008828b001221647ae80530832105450a920d141e07ac78d87d1004a505c3318ff2856b1914008828b001234b40aa814310b23d74029841908061074b0d8a0f1e361f44a0b866310ad0abe009812c834b186406a81a484df0ad47cb42138caa370a0aec15d001d006616a82d7003235ba0a8c2390591051615f8a5e816f445488d8f8922220b1480840978b3e0554a1d8157019a15e40a8814501ae1a5c353859926ce0abc04b88d7016e46f425d4097885616e404b826f0996084a15acca900a508960f38a04803b00741124223803a088a159c01d0751085600e8214856300741f242ab803a0bea0fec01d03f90a8600e8684853700741734297803a19d2148c01d0ec1053600e814c850f00746b2427b803a217213cc01d1a4509ce00e88fe84df00743ec426b803a20aa12fc01d0ead092e00e9476849300749ed4241803a1b2a11bc01d26d5005e1478017058d08c68438feb048e3baa114cffb048e3bea113d16f0621089639f93a884133f9c7938f691fd622047fd42058d421a9412d40bbae4e09d2044c0890175080e00893f6840309cc86a41f39cea0ad2067c03f0daa127406741d78daa05ca089c11313d9075606e828082f305e413741cf97aa366c17891e88397072c20d800b01b9072e0058011003609245d59676838704ec01d81a2835700449f840639a7a100c03141a580220de20ced043208a1b5481f4189a1b6437436a90d482973c94aff41398a9e2014433804e826f221cadd8ad30c4a4a041a0411f95a22814576810983ce0a8202ac01100a9033e101888280f7034c23683c5116900ee01d92ef040200ec0678079003a01ec9a580d7002202e415585d1021224f2067c03b0c1a033a084c59f070d00ee08480810076047c008806b0e7e419415181ed003a02e42d7802b007a5bfc09b940f28625cbc2174137817200f4082411f936a03fa084c1ed033a00f439f96ff0546067c18480e18022009a01dc1ed01ae0614008861d01020a8c83280e1026e13f40ce873f007a01740bc811f1766100409c949b007640644708b2d02123d3a09cd065015a530c288413781c2004409c81370c1a591c0208045086104de02990650546020400887d3017204dc015842d281243b4b60413981c2419415180d701a211b409b884308da035c06881ed003a00442d7802b085e05d41fe853905b6239209bc1ed01ae007400880b906c216bc015842f099a10fc1fe853905b615f405640e18102035c036814b0172038409c818900a6034447681368313004422b845d0862183402296468273038483280d709fa04dc0c4805308ba1834b2380450271062609b84fd01c2035c83280d1027312247d640e181ae01b4040814b06da0d848fb814920ca)) (q (ReplayFast.packedGroup 6 0x56ec94b8d968147007414d94c7035d025639d809501461164234929f1921028e040808f012a31fc08d8c8500d6026c003801d0e7603645a88b9f03ba136c0518c41032a1e043c188270eda14ec8e992e901ca4cb464583b118ea01d45ef93bf167a04d40e440d98102023c04a8c7f190a01ac04d8007003a1cec1b18c5b106207e4645409580d6026c040800708ce038404a836301b2027c0a540d998ae145442287cf013e31f435e819e812b025423380e1011e01ac04d8007003a1cec5a884db0a2a212c3b68b371fae01d447b409588ce023c035809b0102001c0708109012a036409781672cea1cd40128845108e212c2d580c1017e1f3c8f2876d013e039463e80a109c21af4b8092cf02ca0e6ca3081f726b90426005801d06760412070c08f00d6026c0408007003a1cec275811b0a2a211c42591e50eda5564a5681fb01c20d8c084412f88ce023c035809b0102036411784eb2a7a556206cc09508ce023c04080d92cea0094423884b037247943b680e50146023c035809b0102001c00e833b0536136c070920506c63f5a06ccc5d06c608bc03f84eb0236028c36b81b913450256233808f00d6026c0408007003a1cec04a822f09d6145442391e5275607e46464095800e00740a09675108e4794047806b01360204003801d0e76136c95080d901c20d8c04a93ab021307e45ce40d986760362070c01d0e76315c9d581f918b1036626d9675108e479442287cf0e6a023c035809b0102001c1bd81672ab2566406c9195025e027c63e91cd271a0af4b748c3c813f007447a408f80d6026c003801d0e76023c0398363013e03845008ac308ce2b2c56694af03f22b3a070c09f00d6001c00e95bb246e115c26d94c7034202b204fc06b011e01cc04d8ad100d6020404f87c30fb64a9c1c58aed06360c8c2f68a8e813f01ac50283630102007439d809f06360c741918ac1151e4144b408ced0bda088416780ad15da0a34557409f80d62b9c1b18ac70102001c00e873b071655e43ed8ac10f9e414415e91cd013d023e035809b0102001c00e873b0516023c56881dd15c22b9c560831d07161f7c413853b013f07e4574408f8e76001c00e806b05162d4426d809b246e280423385151092209c0fc8acb159e0774566853b1579020639d806b011e47dc0848081156256ec55b40818e760424003801d051601ac5a884db0136027c78481cb001603845208c1701464b1c3f1838b063602040be81791221038628a929d109628e43b680a323b2529a04fc09f253a4a8451c409f9482305c39b8218811f1cec047809f16fe0424add91f716e9027e0358007003a1cec04f8ab70212038426d86f90d8630b42728c248213115c7ae845d00164862070c09f000e007439d80e103f230b2070c09f16420d8c6058369182e29040358ab70136001c00e86bd03621eb407086e702124b8c8278c310eda002c3f0894301ed042660b8a41183e4c5478491c90b1e1cdc08493b705ba572a0d8ca4100ea20cc41b876d0fae413c3f392cf183e4e0c5e640e1813e2c841b48a4100ea0d8c6058c1700d62adc04d87ad07c603843ea87cf0ede1f6c82780e92552307c05e8233186103861b1809f1816554423887ad07c60074003967700d62adc0b38b2106d2305c520809b0e764b3c8e68265057a06c460f92e3209e30c43b5876d0016014c8f287e1082603840c8838b184a044418d9051044e27820d8cb21182e290454e8053179a47242368c30813f0da4035809b06c6001c00e873b0da606cc04f967709b648dc44e8515108a20bc0fc8c12813f026c35786c3036213840b48fed246e256c51c8957113a301c03a8515294e0c3c42288471096027c05087cf105e47943b6891509820644074921f01e616b41f580c126b906ce13e974913fd06c651f97491829023e0d8801d000e023c0a0c33b0535023e047868f00d61cec37382690b76096c0a09367056e007c85841418b7609a427c84c8811f001c00e94c709b61a3c7ae83690676530c2c3808f0c320502047c08f038106c6035800716fe288c23381b12b762dd20d8c07303ca007439d835f16e607e45be8b79295e2dea0d7c01d0d2e047437881be834b30946018c2d0a7630aa0d0c0db2e310076349801d044607ba0a0c46f00a500be1e885d2803b19e433d8141005e00720cfcc5718fa067c8e684af1879067e0fa938d15bd02260208088803b004400e418d82920aca065c0110195061e0088aa48303035c46b416f8022461a09bc0110c7501860e28060826b00443864129802258e2093c2e903b5049617488be8217091c085411f8022241a073cf3901ce3d1a08cc55123560bfc95a40bb94d20944969825d06ad02ce44a90708163009c18d81ed06660cec00786ab016204a404340b180d61dd4035802706ae0c6c05c805d1cde372459886b513e619b4b4481a7071a136c271802b16ad009e35580072b6602c40cf81ed06660cec8fb8007004e16cc39f831b2dfe4b4c48540b181ae07b41cc80b9035e1aac02e80070e7e009c057c29f2b2a18ea056ccc908ca02ea04dc39f110e08941924095a3ee2e62049c46908ca2972048ca3908d23062031cec904da3e2a016c445012500962359758802702b47ae4007800e00440168181000e00b40088fcf0012025442c8091004a00440f7801300a61114003802d0806) (q (ReplayFast.packedGroup 6 0x6c4f1403780220574006400380223e6400686a321be0bc4455855d00363be400190d70826341c210904312da014411e875a800700447cc800d0d46437c25082f11156157400d8ef91a0e410c11e87b5058a50643cc90d101e6481c841800303163d2c20b80490816014c3c48a3a801b00dc7cc801b1df242547fc82eb048e003486d832b07b2014c20b84131e96435c08580c70316434486f80ed125d003600d8ef9212a3fe412380371f321a842ae90df221645b47a5800d018e507486b90b308260f3c0294037a12a006c77c8f99214a278c86d86a1208e3fe412380a88037006c013c011001f056c007401b8022006c3f8879b1f3242947fc8557004e1a840af90df212a54843da8e230472410c1518d551d1a03aa013cff91f32436c891815f2129006e8528f992336437c35090db07ae029477c849907a60f2486880532166056c0da4011a3ee1cfc01e81370c12183c305803d012e00dc39f801b0022009c151905f02be1744139803b0fba02ba013c03d012e250404b9591007a037420980370c3a004404a87b300162c64013894e812b00f401b92d3016207c201ec037012e166400d803d012a18c4029872b0196117419186ab014d02c61998c20814f00dc31880530e561824307801b00223fa4856819913a239040584095803600f439f86ab012a029c06640958e7e0254053c0ef0261025601b85930d2e1aac06d825f0b3209a412080a711960c54089801b007a49fc08f8503022a0252053c5930b3209a412086970d56036c39f801b006e00442dc85bf085e38240e18502812f1cfc0b7401f818203a200dc0a70d56006c06e801b00a61cfc00880970d42007c09840b19f7200de01b801b01a5021e4e182eb010d01e684d83d71ddd00de09a833b057600dc2cf812900f2057c12d873f03ba3eca01bc2030162004414f86090c1a167c0d5803725ca07fc0c640b180220a7c30687130b3e04a42648037828e01e40ac81df2b61009e0138095021e00da056c1a715a1025601381a281233ba402096410122004c1d395e681233ba403480071dd2419400983a71d1a20d423c805b003611bc08e840508360d74389871b244204f41ac80f88027421c7748091012a004a051c07d10ca29a203dc23928120d92009c01300a601eca0480a32022102c2038f55222a023c0aa8f88811f1b54178808e814701eca0480ad2a363a8c205861f079a18ac2039049047e028a056c61f281208e41e6840b080e33cc051c62b1ea2440414987a680f7503c0229409223644341e6840b080e44147ac91192c82055403d82351f12062c0564013a81e425c051805319e60554a0780452812037453480f1021a004a051c17d281e05540518045281234b421680b104720544a8d90651d4603c43448a690daa072c1bf40b1a81e502402980b70c3e04ac11740a391d63e2204acee902aa0342048cee91a5a4252047c4a10231018e13181f103a9015e02b8ab11822028c60d84ef00c630643978a3903c2023c2ff8463018a038c60b408f80c602446078063183228e40058c1b00ae2ac460b808f012a4ca45e48845277e45e441781c907c64ae460a40638146306c0088a39182e3c1402b8ab1113a014c9948193108a212c5ba91eb0eda018c2368c0f243e01b403a8b170b3e02c46c38bc88163388493d4063813a305c51c80b91562018c60c81cb08da306c9d38c0e80c702e45588405013a1874031846f011e45e2031cc1714722f24a6684eb1821015e02b806d0161015e070889d1472305c02b8f050a36018c6078c19004a030c5e48619108a20bc05e80b10ba205240ba8177126e2c5c9e283b108aa0f8c600806b065102c60588c1700ae227406b81ed1e0a0584087851b006e211402e84db03a1038644e805308da018c607408f811e028e0058a38811f2ac460c8c1b011e02565588c17147211ac60d9329109621bc42291eb09da1cd478280c3058259c49f982a900da2c5c2c38e20811f2f2460c8c1714724bcc5ba846b05ea2f9c8f88c0680c7305c02b85ab1471015e51c87310016306a01dc03b06ed007e306885908b9002e00586ab003e057c0ab815d011e020404a80d9023638e200fc00b0d561a6c004831b00d6007439d83330102015c00f80fd2a765bfc1de40578e76021c02b86e70de218342564057803a061caad400b803a002c082801d000e002c07b817d09b61cec356868719da0254040808f00d6036408d8057063a3e240c1815526aa14d202bc081011e025406c811b00ae49146298737043233e45c6816706c630e2005c0950102023c035809b000e007439d86970016036408d80a301c2042437386f10bf204bc0a0831d02361a5c2c3924502960594029806300ae09544014165ab224d9c30c91c117a6314c02b8a92829705548eb81708283001c040800b012a0364047811b0146038408486e709b601ac00e873b076e3e240aa91d71132549423481f91d4904be06c811b0b0e0474097807506463e240aa92251d8504be1ab92970501042600e873b0df20a6ca6386c3035d0386040800700d6007400f802905363e243ff832306ad028e003806b003a11bc051801f005250241ff855d0536531c38e8e2c81b308bc108807081471cec003801d03f2115c34b85870102023c035809b01461bc42fc80d906c60774add929718a6330c18e81d881b3) (ReplayFast.packedGroup 6 0x1660088c8c809f004461a403d802226a201ac01112d500c6008896e8053004464a4023880e42f2004cff7002e3d2486e800f001200340178f971a82008c047806480473a6485e40178022003c20b80530816057c05d400385e2000a007c011001e00a401a9093002e01640064017a1ba3bdc7488799240e00c417685550b8a00f47a480490816108485e818921aa005c011945120da3e5c145917f09420fa201ed0dd009e014c2e28ef71d221e643b2920705da02741dd8e13005e00f485e8065880e4352027c5c5082e104c7a4802f21aa023c7cb403580b20034008802903e2098c140803500a6019420984170b8a00bc0278f3b1e8e0ab4790404f802200a42a581f104c60a0401a8053082e27f42e2802f10b2082c3ca88630f221fcc0328413052601e41ff804f217501e614986d522ee148c1034065805207c420b84131e9a436402c83ff00ca003201ac0550c3e0032014c02900a63fdc02a800d0c3e018c679962c80533fdc7fd8547082e104c7938ff500523fcc20a800d0daa0ffc7f7824310b23da4b0380350942049428f8fe710ee123c3f98374805300447fb84131fea105c7938ffb0a8e00a47fd88591ed20fb492a866a80ef3bec36a8ef4807b43747cb827f09420b0a00cc01900790146008816d10b2095c8328260807b328c6a0885907ae057c6cd400390b20064001815f206d0066355885880070144a0488591ff60024001803d00a600648858f4c80333fec0b68efb01be001411c81cf054a006419e834b016500166778e890f3200143ae8f1e807b00447fd940904a6105c20983ff17aa00f47a64065832e4302028c859001200347fd8f9b00a2014c20b84131e9a43640c5815f0c660e041ff90c080a3216486e83d902be3bea025c01108dd00ee00881ee806f3fdc1ec8ed280671a84a1d8007006e08b4023812d006500de003943b005e08b2019c157010a014c0198155003500ce85383d502aa3bea017c037006600bc333803b068a055c042403b807600dc019802f05da055cb06403b802200dc019802f05da199c01d8157010a04040258239023a08746bd81dc809750ec8438a19092e5764363908e807750ec01b8033005e0bb40ab8e60806f00cc006803700763bec02590a7206e01441ea805280a33bec02882470d56425a028c04b214e33bc507879b1e461b1c54c840102724302025cefb2876437431383d900a60ffc209803da182065c86c403b82ae509435095e1001a1a840f88cef0f3600cc01d8eeb1dee07aca378ef309223bd4200813900f100ee00686a103e233bc3cd80330076186c1eb946f219e124486a8401027242f201dc00d19de1e5443187910fe6154401d909b0b4a0e040cb8f7f0bae061485084b3199500ee35090a3210e1e741e890992e1e10f4708903922a2014410f82f920f100de7a686a1007500ce0068293006600dc8a9803ba84a399a01bc01100660034149905913fa055c79d891305da0a0400d85cd0096239c0968f068067003414986a12876454c00d82ed04e200dc9e5402f806600bc029800d0a9a27f4106879510c6006c203803b0c3e17541ec8ef48077006c0178053001a15344fe820d0f321d943ae943b1dee3d241dd91b1000a055c0f88076806700bc029801b28760034019803b0c3e3d2405590bc8077055c031402f801a27f400d943b02220ffc209802f0daa51447a090bd1d4e055c845402f8a9a27f410687910fe63bd476a90d521763d1c1c087a50f1e3dfc6a481e102d206443be8807005d00ce2168023803650ec006841700a600ec0118ef51daa435449590ba8047004400686d500a6006ca1d866700460c1c11782431ef9008e018945107b242f200dc00d0a9a006c77580310046428436a80332136005ca2890612816337a019c033001a006c01190a10daa3bac01884051e7a337c95a852319c100ce006801b0046428436a8eeb0062153400b9061281610c2011c01b1dd600340118f3d0156426c200800d00363bac0118f3d23561e643b2875d19be014c06f91b1000a055c1188f1e804700c4006854d083606a4207805311ae426c14585a5041a336c3c887f32816418422d94608037006c011841b0352014c46b828b229e125caed95e107aa01947794023803600340118497007a02ac01983d500a6100404a90b880673bcc0198eee812b0f5c1e580ab2152019485e403d9e8a3afc1e58e6700ca3cfa019c1030985008e00681d3229e19dc12381572795006e185800d0a9a006c01183ab229e10bc3f6828b0526063c42f921b0696039a011c6670045006e333801b0047127454c80111dea055c1e590af244a2fa41c9811c80370044185800d045e006c011914f28161eda011c0b500461b548a787ed0c8a0a2c41e923111ae12cc0c284f680370c2c006801b0046033c324940b20d1006e00690cd1dea453c01985cd06024242006c01b1df20554006403b8516060201bc03320de0a2c6dc834f065a2412019c28b029d006e006801b214a00dc20b805307b200ca01bcf4b001a006c852942521be012c7fc943b21b60f64029841307fe090c86b90bf21a200dc0969082806f124c6be80fb06061e42019d43b21b5006e036800d074e0f541eb95d700a6436c35086c721be434424b8ff900661a8486f855307561fc43cd8e910d564252006c00d00361aac86d401b806e)))) (q (q (ReplayFast.packedGroup 6 0x7a401e8031006a146c425876d01d202f4031809715924f1430c804e80c700d402a804d016e07a428d884b0eda039404e812080af013402a81e9007a02dc0188063006a00ec28d930d10961c6c3b680e9017a030c34e80570155018e04b8aad0186009202ac03d009228a45008177017213f402a403d809a02dc0188185073e00f40538a611d6233f4425886f006a163c3fc8c451be60ec451985ff019e4abc52a403d806a013405b85ab073e00c428d884b0eda03a4061803d005231e45f183f122f2015e1d8858f0ff100f61cf804d016e146c425876d01d2030c05e803110921fdc2d58057007a014c2c783dd01560ec4067403d80620e5c2c7804d009200f403f8605015202ac995806480af013427680b7073e146c425876d01d2030c05e85ab00ae1fe4027c3b1009d01860db800880af17e4a4280a90c3202aa027c69d007501360388031015a0e7c52e80790016324c397864318ea59c45ef861901aa01245cf800912ee4b6c62d403581260342018ca1300162d0459e8b3900622a1c06d873527ca21244109293166a2cdc9a98b3b0012284c06d971f094e2cbc2388c4c8063284c0058b4101b611ac02e8009165e5a2459b402b872a012a00ac859001300c451e8015009a00d41b3804d0062002455984ed06d230a200ac057006a136c0268031002a2acc1b6802a802b00c400a8009000e4bc42708c29013e308a015c02b17150136018804916f100c68fb80570062031494e8008806b002400a91f725ce015a018c031001213a401a804d06d20d9c55d404d801213742748031000e013455d809f15690136004801500ae01ac1088a44806b00242748031009201cc0358b82806300240f28015018a13acb5188510fca02048fb805700624cc4522403180ae002400a84eb25cd007e037801e802b0314024807f0012005402b8369009e00d401880a506b60d9c05781c7016100561c480a500124a7400a800b009d005627480e080130184520809523ee015c00481e70e6e0e449718c1f0fbe209c0268bcd1f9600540d2404d80ae29040f380950e6e0e443f0886f0fb647ac3f1876f0fbe209c062860127e6193c3f383d1041e5a047b94015a55e3c4c0674009964200548fb80571482079c04a873707221f8443780c5001218a200ac58f0129002600491f700ae2c845208095018a0c846019681041e00545e68063105e1c142ff8c1f0f9e013455b9051057a021413b8be7184a30ac9df80cf063e30b2042cab7122a302a026ca41012a031400491f700ae0c846019681041e00545e685ff183e0354382868b063608ac82882bd027602e414885a7011601140268c0b02c60d1a031ca41012a015c0f387db254d005639b86012e9a193c12687ae80130054004833900ad002604a80851642163c52080630e6e079c8e4824f00122f32042c06100c602540628a41010a015c39b848513be59f460f81b9037a030c5e680dd26fa008c7e58c0b041e09941828c02810b0cd400a4063802a290403a833b1641005604a80c51482018c7748085179a18048fb805703ce121400a87db0b0e47ac327820f048a05fa042c08524ea018c7748089148102160318ee914820214044c07516410216520809500ae12143ef87c50076038c7e5820f18064f8c6154063984a30ac036801302aa3e2424c806302d6300c828848b211d018e04a8a41105a1f9424291f700ad01860248b7e805702e4015405581ae37da024c063007601841458007001a012407085cd00aa24e404685c11af255ec06385310a52593c2be841b04f5018606a86191e260d72024c04901460214030961a810b0124051806104ea0154145947d1d3601ac064406180aa106c479804100090156042828b000e01244ee80a3001a085c0448499093e01543db8061083606b400293a102b6143a044c007010a1a84ae9804913ba003407085cd01120f5caf640898516008c044806b018d021600380d32ba6028c00682170092277417184a30a9e050c07080850c3e466c02987e90fe2106c20287f30f361edc0eb956b02be57b4b5f8fe31fce3fbc464852500a9034e00382e30146001c00682170092277425180e10b9a1aac0b9956a80930124703925f002d028e06b828b11ae018e0038062810b03842e6812680c747dc042801d00c5021614580a300d647dc040836f1b720b4404240a3a3ee018e145877480ab3fcc1479068806f0b8417581171fcd008e93e803a8013083c071400580a6034caf08055014600140048037005e1a947648ebf00aa00340018efb1c2603ac2038eee8013034c02995e100aa00141838062800b034caf080a300a6015400683d91e92037c01b800903e20012004c0d32bc2028c02983d91e9201540068037005e1a940048d410312384c01140d38d56034a075cec91dea3b4c0478ebe81a71a84019885901a5028e70380168023004405140e78022057206cc01101b1038e008810681c300441174071802201c206ec01105e9036e008828081a700440e6407f802201fa068c0110289033e00881c8819b004409e40cb80220b2a063c01114e503160088f5c818300446ed40bb8022047205bc011222502d60088a688167004464340b180222ae2057c011181902ae0088be08153004463b40a78022297a052c0111485025e0088ad2812b0044618407980223242032c01118b9) (ReplayFast.packedGroup 5 0x1aac350943b0029002e14f80ca800b055400f800b02ae07c4131801b284a00140058be9003a001c4a7802f0172060200dc01f0016055c0f880050092003c50a903705da001c00d401f8016055c00f800f0105007e0059425010500160038155000a0554005841b082600bc041400b809250ec350800b02aa00cc003803b083610040068433005e483416c8fef1fd63fec7938497186e3fcc33686c7003d002e003943b02aa0094015800b005e272a012c03328761a840ab802515321b1c014402b82aa00cc202943b001a1a84024802b02ae00c484b8efb0452066c8604031a8761a8400681550066035c02384050056055c024801b05da45ac843908b1c9e2a64a7a402b80923fd47f58ffb1fde127418594f480531a84a1d89cb1e465764176801e804b0034024966300ee49641238a0f0daa3d6a00fc6a128763c8c00d89ca8017001c0158430800300d4000806b01360134024800b014e28a4500953506c6211c0048a4f23ca492452b400b8016000601a804d016e000404d803d12fa145c018801f00522b546478c831912212c4378845105e0c7c2c78066803f000401e804d016e026c4be8517109600c401a886f108e21a400f8059159e31f42c7806700c1007e02a8035009a02dc000803d12fa00c4024801f0136145c04b884b0eda0174031401f8d66013405b8001013600f44be8517108e21a403080010136013405b8031006a00f44be851700aa2114417932501664ae4425886f0eda31ec23d80751326007c90f8755014204ccb104001806a061401e804d0062012400080c11fa22404b3a858f00ea212442580250fee1db443780bf07c2018c4819620800300d40c2803d009a02dc01880490a26212442587f7104e1db4437800100b2323c52d899d1342163c02b81e900ea190c00f80632b9a00949e283e10e1217f405f803904ce4cd4a3a875f08ea0ee2000c04d006a00040f4804e8003013405b80350a26212c3b6818500620004031804f809e2982031c07501c9000602680b70a26212c3b68845105e21243fb803100920004053802900ea1acc90f80e9015202f40dc80c3017e5c0425f80ab07c6186422a83b107be0f742c6871f04ce125c28c4001809a02dc289884b10de211441780310092163cb1095cd0bfe017446388c314c2000402b875f0fe6326c6a484bd08ee295a02ec58f2b9a17ec2ff8513109621bc03388490fee01d401283e1037202fcb809335231651e202bc58b0b96189201ec031007a01d402ac035009a02dc01880a714c2163c027809b1402146cae688470e0a21a400481b714ad013e02e8a4f00125a2452b403d80ae013405b80550b56)) (q (ReplayFast.packedGroup 4 0xa012c01b000a1a8419795d8804736a400a400380062712010c0030105007e0018ff6803b000c7f5401580063da2009c0031fd100467f98003800a00440048023000603d4001801b001e00460738002801b31cc010400b803a5c22001c00500161a9400586a10012000c71c82eb2c19002e00c800880070044001800b074e0024036942502a605ec009400b808a04b2001c011281e004400d8017002234b400d8009001600346a080031e4204fc13783ff0826007c0cb8f948023057c00280250022010c0964011802a045c32c95072ae600440438008804b0024011c8e505be0bac7c3401f9f1e42ec04790c08023174401693c2801708e4005801100be057c8fb800120ca01f40218009064621646a688e48023001c005823900220a7c0ee80232805002e0af823923ee0004024807b00224b4c0348ac5000e002c969823900d219fc562842b0132007c9be80b4803f08e41428289192e1f74004832311ca41940a64011802208e403684791c1a4b4c03d801f01220f1a00fc1530d460144004401184720fbc11c801b1c1a32f40209641106a016c05d90650092006c01f801f00a602d400883f104f2103c8fb848d0ab6000454c8980803f001c7068835009208ec20d84050096048c389871b23ee0334000819d06460034a28903a8037) (q (ReplayFast.packedGroup 2 0x216400a803700021dd2001c0ff0003001400386a1000e000c00491f7003e005435280010026008c32c800b0042007417e849900210006070858f142e03640004007800a002400380190036005c007816d06660032001c33b0006002401383930049009e004800304aa269435080508007098c013826303e6) (ReplayFast.packedGroup 0 0x8fb800500020124001801300121a94073801880030cec00480050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33172 : (runProg 6 (evenMask 217) (s33172,get4 s33172 0) p33172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h72 h76 h82 h88 h90 h94 h100 h102 h106 h108 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33172 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R Z7220 u82 82),(R u1 Z4 1)⟩,⟨Z875,(R Z4757 u72 72),Z875,Z875⟩,⟨(R u102 Z1952 102),(R (R Z5514 u90 90) u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2815 63),(R (R Z6398 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R (R Z7498 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1070,(R Z4902 u72 72),Z1070,Z1070⟩,⟨Z2108,(R Z5735 u106 106),Z2108,Z2108⟩,⟨(R u63 Z3035 63),Z6604,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4186,Z7656,(R u65 Z440 65)⟩,⟨Z1361,Z5203,Z1361,Z1361⟩,⟨(R u102 Z2394 102),Z6016,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3235 63),Z6820,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4472,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5337 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7275 u82 82),(R u65 Z29 65)⟩,⟨Z948,(R Z4783 u72 72),Z948,Z948⟩,⟨(R u102 Z1968 102),(R Z5563 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2880,Z6442,Z2880,Z2880⟩⟩,⟨⟨Z258,(R Z3919 u90 90),(R (R Z7527 u24 24) u88 88),Z258⟩,⟨Z1129,(R Z5081 u106 106),Z1129,Z1129⟩,⟨Z2155,(R Z5828 u112 112),Z2155,Z2155⟩,⟨(R u124 (R u108 Z3111 108) 124),Z6647,(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R Z482 u12 12),Z4252,Z7738,(R Z482 u12 12)⟩,⟨Z1399,(R (R Z5231 u90 90) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2514 49),Z6052,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4535,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5370,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2696 u100 100),(R Z6227 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3506,Z7100,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3749,(R (R Z7317 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z978,(R (R (R Z4822 u72 72) u90 90) u112 112),Z978,Z978⟩,⟨Z2007,(R Z5604 u112 112),Z2007,Z2007⟩,⟨(R Z2910 u88 88),Z6492,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4002 u72 72),(R (R Z7545 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1241,(R Z5123 u112 112),Z1241,Z1241⟩,⟨Z2319,(R (R Z5859 u107 107) u112 112),Z2319,Z2319⟩,⟨(R u127 Z3152 127),Z6721,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4314 u90 90),Z7829,(R u76 Z593 76)⟩,⟨Z1465,Z5267,Z1465,Z1465⟩,⟨(R u113 Z2540 113),(R Z6104 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6951 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4638,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),(R Z5412 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2745 113),Z6320,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,Z7152,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R (R Z7401 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1021 u88 88),(R Z4858 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2039,(R Z5683 u112 112),Z2039,Z2039⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4046 u72 72),Z7570,(R Z374 u24 24)⟩,⟨Z1291,(R (R Z5174 u106 106) u112 112),Z1291,Z1291⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨(R u94 Z3210 94),Z6767,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4394 u90 90) u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 Z1534 94),Z5311,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2573 113),Z6142,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z760 15),(R Z4682 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5461,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u102 Z2787 102),(R (R Z6372 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3617,(R Z7187 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3682,(R Z7229 u82 82),(R u1 Z15 1)⟩,⟨Z887,(R Z4768 u72 72),Z887,Z887⟩,⟨(R u102 Z1956 102),(R (R Z5525 u90 90) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),Z6410,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R (R Z7503 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1075,(R Z5066 u106 106),Z1075,Z1075⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5742 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6616,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4206,Z7669,(R u65 Z449 65)⟩,⟨Z1369,(R Z5208 u90 90),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6028,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6826,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z686,(R Z4498 u112 112),Z686,Z686⟩,⟨Z1606,(R Z5345 u106 106),Z1606,Z1606⟩,⟨(R u36 Z2653 36),(R Z6195 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3460,(R (R Z7083 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R Z7287 u82 82),(R u65 Z34 65)⟩,⟨Z952,(R Z4788 u72 72),Z952,Z952⟩,⟨(R u102 Z1972 102),(R (R Z5571 u90 90) u106 106),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2884 u24 24),Z6456,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z271 u38 38),Z3943,(R (R Z7531 u24 24) u88 88),(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),Z5085,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2162 u44 44),Z5836,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u124 (R u108 Z3116 108) 124),Z6659,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u76 Z486 76),Z4270,Z7756,(R u76 Z486 76)⟩,⟨Z1425,(R Z5240 u106 106),Z1425,Z1425⟩,⟨(R u113 Z2526 113),Z6068,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z6905 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,Z4541,Z715,Z715⟩,⟨(R u36 Z1726 36),Z5394,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2712 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3525,Z7110,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,Z7334,(R u65 Z68 65)⟩,⟨Z985,(R (R Z4831 u72 72) u106 106),Z985,Z985⟩,⟨Z2016,(R Z5635 u106 106),Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u72 72),(R (R Z7550 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1259,Z5140,Z1259,Z1259⟩,⟨Z2329,Z5883,Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4340,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1471 u30 30),(R (R Z5292 u106 106) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),Z6118,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R (R Z6956 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4652 u106 106) u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1821 36),(R Z5420 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2762,Z6348,Z2762,Z2762⟩,⟨Z3578,Z7160,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R (R Z7405 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1027,(R Z4880 u72 72),Z1027,Z1027⟩,⟨(R u36 Z2049 36),(R (R Z5694 u107 107) u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2972,Z6574,Z2972,Z2972⟩⟩,⟨⟨(R Z378 u24 24),(R Z4134 u90 90),Z7596,(R Z378 u24 24)⟩,⟨Z1298,(R Z5183 u112 112),Z1298,Z1298⟩,⟨Z2360,Z5990,Z2360,Z2360⟩,⟨Z3214,(R (R Z6794 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4408 u90 90) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1541 94),Z5316,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2597 49),Z6148,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z767 15),(R Z4696 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z5483,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2792,(R (R Z6376 u24 24) u88 88),Z2792,Z2792⟩,⟨Z3632,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7235 u82 82),(R u65 Z21 65)⟩,⟨Z922,(R Z4772 u72 72),Z922,Z922⟩,⟨(R u102 Z1960 102),(R (R Z5535 u90 90) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),Z6416,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7508 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1086,Z5070,Z1086,Z1086⟩,⟨Z2141,(R Z5747 u112 112),Z2141,Z2141⟩,⟨(R u124 Z3099 124),Z6624,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z459,Z4224,Z7675,Z459⟩,⟨Z1388,(R Z5218 u112 112),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6040,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z6845,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4524,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5352,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2669 u60 60),(R Z6203 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3488,(R (R Z7088 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z7291 u82 82),(R u1 Z38 1)⟩,⟨Z965,(R Z4800 u72 72),Z965,Z965⟩,⟨(R u102 Z1976 102),(R (R Z5581 u90 90) u112 112),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2891,Z6464,Z2891,Z2891⟩⟩,⟨⟨(R u102 Z283 102),(R Z3980 u72 72),(R (R Z7536 u24 24) u88 88),(R u102 Z283 102)⟩,⟨Z1174,(R Z5104 u90 90),Z1174,Z1174⟩,⟨(R Z2214 u44 44),(R Z5844 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3126 63),Z6672,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4288 u106 106),Z7767,(R u15 Z525 15)⟩,⟨(R u124 Z1429 124),(R Z5254 u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u113 Z2530 113),Z6076,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),(R Z6914 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4552,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5400 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2727 113),Z6283,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3538,Z7115,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,Z7356,(R u1 Z91 1)⟩,⟨Z1004,(R (R Z4842 u72 72) u106 106),Z1004,Z1004⟩,⟨Z2027,Z5646,Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4024 u72 72) u106 106),(R (R Z7555 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1277,(R Z5144 u112 112),Z1277,Z1277⟩,⟨Z2342,Z5959,Z2342,Z2342⟩,⟨Z3175,(R Z6748 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4368,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u94 Z1481 94),(R Z5297 u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2548 49),Z6124,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z6973,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4658 u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1828 36),(R Z5436 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2774 u38 38),(R (R Z6356 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3591,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3830,(R (R Z7410 u24 24) u88 88),(R u36 Z148 36)⟩,⟨Z1038,(R (R Z4886 u72 72) u106 106),Z1038,Z1038⟩,⟨Z2083,(R Z5725 u106 106),Z2083,Z2083⟩,⟨(R Z2988 u60 60),Z6587,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u1 Z411 1),Z4148,Z7643,(R u1 Z411 1)⟩,⟨Z1308,Z5193,Z1308,Z1308⟩,⟨(R Z2369 u38 38),Z5999,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3219 94),(R (R Z6799 u24 24) u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4418 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),(R Z5327 u90 90),(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u49 Z2610 49),Z6159,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7044 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z811,(R Z4712 u112 112),Z811,Z811⟩,⟨(R u102 Z1899 102),(R (R Z5490 u106 106) u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),(R (R Z6387 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3641,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z7255 u82 82),(R u65 Z25 65)⟩,⟨Z934,(R (R Z4778 u72 72) u107 107),Z934,Z934⟩,⟨(R u102 Z1964 102),(R Z5539 u90 90),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2852 127),Z6424,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R (R Z7522 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R u94 Z1111 94),Z5075,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2145,(R (R Z5819 u106 106) u112 112),Z2145,Z2145⟩,⟨(R u124 Z3106 124),Z6632,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z477,(R Z4240 u112 112),Z7684,Z477⟩,⟨Z1393,(R Z5227 u90 90),Z1393,Z1393⟩,⟨Z2478,(R (R Z6046 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6866,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4530 u107 107),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5366 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2684 124),(R Z6211 u82 82),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3495,(R (R Z7093 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3742,(R (R Z7310 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z970,(R (R Z4815 u72 72) u90 90),Z970,Z970⟩,⟨Z2001,(R Z5594 u112 112),Z2001,Z2001⟩,⟨Z2906,Z6472,Z2906,Z2906⟩⟩,⟨⟨(R u102 Z293 102),(R Z3990 u72 72),(R (R Z7540 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R Z1180 u88 88),(R Z5112 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,(R Z5851 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3137 63),Z6712,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4300 u112 112),Z7812,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),(R Z5262 u107 107),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u113 Z2534 113),Z6095,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4628 u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R Z5405 u107 107),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,Z7133,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7387,(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4853 u72 72) u107 107),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u36 Z2035 36),Z5658,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2947 113),Z6559,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,(R (R Z4034 u72 72) u112 112),(R (R Z7563 u24 24) u88 88),Z354⟩,⟨(R Z1285 u90 90),Z5167,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2347,Z5968,Z2347,Z2347⟩,⟨(R Z3199 u30 30),(R Z6760 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4378 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1499,Z5304,Z1499,Z1499⟩,⟨(R u113 Z2568 113),Z6136,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),(R Z4664 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1837 36),Z5456,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2779 u38 38),(R (R Z6366 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,(R Z7179 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3847,(R (R Z7491 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1052,(R Z4895 u72 72),Z1052,Z1052⟩,⟨Z2095,Z5731,Z2095,Z2095⟩,⟨(R u124 Z2992 124),Z6596,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4173 u112 112),Z7649,(R u1 Z424 1)⟩,⟨Z1343,Z5197,Z1343,Z1343⟩,⟨(R Z2374 u38 38),Z6004,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3224,(R (R Z6804 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z656 79),(R Z4454 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5333 u90 90) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z6166,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,(R Z7050 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1907 102),(R Z5499 u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R (R Z6392 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3656,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R Z7223 u82 82),(R u1 Z5 1)⟩,⟨Z877,(R (R Z4761 u72 72) u106 106),Z877,Z877⟩,⟨(R u102 Z1953 102),(R (R Z5517 u90 90) u112 112),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2820 63),(R (R Z6399 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R (R Z7499 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1071,Z5057,Z1071,Z1071⟩,⟨Z2109,(R Z5737 u106 106),Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z6607,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4190,Z7657,(R u65 Z441 65)⟩,⟨Z1364,(R Z5204 u112 112),Z1364,Z1364⟩,⟨(R (R Z2397 u106 106) u112 112),Z6019,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),Z6822,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,Z4482,Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5339 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3455,Z7067,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R Z7277 u82 82),(R u65 Z30 65)⟩,⟨Z949,(R (R Z4785 u72 72) u90 90),Z949,Z949⟩,⟨(R u102 Z1969 102),(R (R Z5567 u90 90) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2881 u24 24),Z6443,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,Z3927,(R (R Z7528 u24 24) u88 88),Z261⟩,⟨Z1142,(R Z5082 u107 107),Z1142,Z1142⟩,⟨Z2156,Z5831,Z2156,Z2156⟩,⟨(R u124 Z3112 124),Z6648,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4258 u90 90),Z7751,(R Z483 u12 12)⟩,⟨Z1405,(R Z5232 u90 90),Z1405,Z1405⟩,⟨(R u49 Z2518 49),Z6056,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z6891,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4536,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5390 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6228 u82 82),Z2700,Z2700⟩,⟨Z3510,Z7104,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R (R Z7318 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z979,(R (R Z4823 u72 72) u90 90),Z979,Z979⟩,⟨Z2009,(R Z5625 u106 106),Z2009,Z2009⟩,⟨(R Z2911 u88 88),Z6534,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4005 u72 72),(R (R Z7546 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1242,Z5127,Z1242,Z1242⟩,⟨Z2326,(R Z5863 u112 112),Z2326,Z2326⟩,⟨(R u127 Z3153 127),Z6722,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4318,Z7839,(R u76 Z594 76)⟩,⟨(R Z1468 u30 30),(R Z5285 u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2541,(R (R Z6114 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5414 u112 112),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2750,Z6328,Z2750,Z2750⟩,⟨Z3572,Z7154,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R (R Z7402 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4876 u72 72) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2040,(R Z5688 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z6570,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z375,(R Z4048 u72 72),Z7571,Z375⟩,⟨Z1292,(R Z5175 u106 106),Z1292,Z1292⟩,⟨Z2354,Z5979,Z2354,Z2354⟩,⟨Z3211,Z6776,Z3211,Z3211⟩⟩,⟨⟨Z618,(R (R Z4398 u90 90) u107 107),Z618,Z618⟩,⟨(R u94 Z1535 94),(R Z5313 u90 90),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2575 113),Z6143,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3376,Z7032,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z761 15),(R Z4684 u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z5463,Z1871,Z1871⟩,⟨(R u102 Z2789 102),(R (R Z6373 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3618,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7230 u82 82),(R u1 Z18 1)⟩,⟨Z888,(R Z4769 u72 72),Z888,Z888⟩,⟨(R u102 Z1957 102),(R (R Z5528 u90 90) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),Z6411,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R (R Z7504 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1076,(R Z5067 u107 107),Z1076,Z1076⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5743 u112 112),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6619,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4210,Z7670,(R u65 Z450 65)⟩,⟨Z1371,Z5211,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6031,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),Z6828,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z689,Z4502,Z689,Z689⟩,⟨(R (R Z1627 u24 24) u30 30),Z5347,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2660,(R Z6196 u82 82),Z2660,Z2660⟩,⟨Z3462,(R (R Z7085 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7288 u82 82),Z35⟩,⟨Z960,(R Z4791 u72 72),Z960,Z960⟩,⟨(R u102 Z1973 102),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2885 u24 24),Z6459,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3959 u112 112),(R (R Z7532 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨Z2203,(R (R Z5838 u106 106) u107 107),Z2203,Z2203⟩,⟨(R u124 (R u108 Z3117 108) 124),Z6663,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4272,Z7758,(R u76 Z496 76)⟩,⟨(R u76 Z1426 76),(R Z5241 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),(R Z6908 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4542,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1737 u38 38),(R (R Z5397 u106 106) u107 107),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2717 49),Z6248,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3527,Z7111,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7336,(R u65 Z70 65)⟩,⟨Z986,(R (R Z4834 u72 72) u112 112),Z986,Z986⟩,⟨Z2019,(R Z5637 u106 106),Z2019,Z2019⟩,⟨(R u49 Z2921 49),Z6540,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4018 u72 72),(R (R Z7551 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1260,(R Z5141 u106 106),Z1260,Z1260⟩,⟨Z2330,Z5902,Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z6735,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4344 u106 106),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u94 Z1478 94),(R Z5293 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2545 49),Z6119,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R (R Z6957 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),(R Z4653 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1822 36),(R (R Z5424 u90 90) u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2764,(R (R Z6350 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3582,Z7162,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R (R Z7407 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1031,(R Z4882 u72 72),Z1031,Z1031⟩,⟨Z2050,(R Z5698 u112 112),Z2050,Z2050⟩,⟨Z2983,Z6575,Z2983,Z2983⟩⟩,⟨⟨(R Z379 u24 24),Z4138,Z7604,(R Z379 u24 24)⟩,⟨Z1302,Z5186,Z1302,Z1302⟩,⟨Z2361,Z5991,Z2361,Z2361⟩,⟨(R u94 Z3216 94),(R (R Z6796 u24 24) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4409 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1542 94),(R Z5320 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2598 49),Z6155,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z7040 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z768 15),Z4700,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),(R Z5484 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3635,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R Z7236 u82 82),(R u65 Z22 65)⟩,⟨Z924,(R Z4773 u72 72),Z924,Z924⟩,⟨(R u102 Z1961 102),(R (R Z5536 u90 90) u107 107),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2847 127),Z6418,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R (R Z7509 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨Z2142,(R Z5749 u112 112),Z2142,Z2142⟩,⟨(R u124 (R u108 Z3100 108) 124),Z6628,(R u124 (R u108 Z3100 108) 124),(R u124 (R u108 Z3100 108) 124)⟩⟩,⟨⟨Z465,(R Z4232 u107 107),Z7677,Z465⟩,⟨Z1389,(R Z5222 u90 90),Z1389,Z1389⟩,⟨(R Z2475 u44 44),Z6042,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),Z6849,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4525 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5356 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u124 Z2678 124),(R Z6204 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3489,(R (R Z7089 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7293 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z966,(R Z4802 u72 72),Z966,Z966⟩,⟨Z1977,(R (R Z5583 u90 90) u112 112),Z1977,Z1977⟩,⟨Z2896,Z6467,Z2896,Z2896⟩⟩,⟨⟨Z290,(R Z3982 u72 72),(R (R Z7537 u24 24) u88 88),Z290⟩,⟨(R Z1176 u88 88),(R (R Z5108 u90 90) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,(R Z5846 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6691,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4290 u107 107),Z7778,(R u15 Z530 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5255,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4622 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1770 36),(R Z5402 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2731 113),Z6287,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3540,Z7116,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,Z7359,(R u1 Z92 1)⟩,⟨Z1005,(R (R Z4845 u72 72) u112 112),Z1005,Z1005⟩,⟨Z2028,(R Z5647 u112 112),Z2028,Z2028⟩,⟨(R u113 Z2940 113),Z6548,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4028 u72 72) u107 107),(R (R Z7556 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1280,Z5145,Z1280,Z1280⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨Z3177,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z605 76),(R Z4370 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u94 Z1482 94),(R (R Z5299 u107 107) u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2549 49),Z6131,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4659 u106 106) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1830 36),(R Z5439 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2776 u38 38),(R (R Z6362 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3593,(R Z7175 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3831,Z7430,(R u36 Z154 36)⟩,⟨Z1046,(R (R Z4888 u72 72) u106 106),Z1046,Z1046⟩,⟨Z2084,Z5727,Z2084,Z2084⟩,⟨(R Z2989 u60 60),Z6591,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4158,Z7645,(R u1 Z414 1)⟩,⟨(R Z1311 u30 30),(R Z5194 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2370 u38 38),Z6000,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3221 94),(R (R Z6800 u24 24) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4420 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5328 u90 90),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2621 113),Z6162,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3412,(R Z7046 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4718 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5491 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2798 102),(R (R Z6388 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3642,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R Z7256 u82 82),(R u65 Z26 65)⟩,⟨Z935,(R Z4779 u72 72),Z935,Z935⟩,⟨(R u102 Z1965 102),(R Z5541 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2855,Z6428,Z2855,Z2855⟩⟩,⟨⟨Z244,(R Z3895 u72 72),(R (R Z7523 u24 24) u88 88),Z244⟩,⟨Z1112,Z5076,Z1112,Z1112⟩,⟨Z2146,(R Z5820 u106 106),Z2146,Z2146⟩,⟨(R u124 (R u108 Z3107 108) 124),Z6638,(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨Z478,Z4242,Z7686,Z478⟩,⟨Z1394,(R (R Z5228 u90 90) u106 106),Z1394,Z1394⟩,⟨(R Z2479 u44 44),(R (R Z6047 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),Z6867,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4532 u107 107),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5367 u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R Z6212 u82 82),Z2686,Z2686⟩,⟨Z3496,(R (R Z7094 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,(R (R Z7312 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z972,(R (R Z4818 u72 72) u90 90),Z972,Z972⟩,⟨Z2002,Z5600,Z2002,Z2002⟩,⟨(R Z2907 u88 88),Z6479,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3992 u72 72),(R (R Z7542 u24 24) u88 88),(R Z294 u72 72)⟩,⟨Z1181,(R Z5114 u90 90),Z1181,Z1181⟩,⟨Z2304,(R (R Z5853 u107 107) u112 112),Z2304,Z2304⟩,⟨(R u63 Z3139 63),Z6713,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4302,Z7819,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),Z5263,(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨(R u113 Z2535 113),Z6096,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z6947 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4630,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1810,(R Z5408 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2739 113),Z6312,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,Z7134,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7392,(R u65 Z115 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4854 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u36 Z2036 36),(R Z5659 u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),Z6563,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z360,(R (R Z4036 u72 72) u112 112),(R (R Z7564 u24 24) u88 88),Z360⟩,⟨(R Z1286 u90 90),(R Z5168 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2348,Z5970,Z2348,Z2348⟩,⟨(R Z3200 u30 30),(R Z6761 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4379 u90 90),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u94 Z1528 94),Z5306,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2569 113),Z6138,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z754 79),(R Z4670 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5457 u106 106),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2781,(R (R Z6368 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3614,(R Z7181 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3848,(R (R Z7492 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1053,(R Z4897 u72 72),Z1053,Z1053⟩,⟨Z2096,(R (R Z5732 u106 106) u107 107),Z2096,Z2096⟩,⟨(R u124 Z3002 124),Z6600,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4174 u112 112),Z7651,(R u1 Z426 1)⟩,⟨Z1350,Z5200,Z1350,Z1350⟩,⟨(R u102 Z2382 102),Z6007,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4456 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5334 u90 90) u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z6168,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7052 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4751 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5502,Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3661,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3670,(R Z7224 u82 82),(R u1 Z8 1)⟩,⟨Z878,(R (R Z4764 u72 72) u112 112),Z878,Z878⟩,⟨(R u102 Z1954 102),(R Z5518 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2824 63),(R (R Z6400 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3873,(R (R Z7500 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1072,(R Z5059 u90 90),Z1072,Z1072⟩,⟨Z2128,(R (R Z5739 u107 107) u112 112),Z2128,Z2128⟩,⟨(R u63 Z3037 63),Z6608,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4198 u90 90),Z7659,(R u65 Z446 65)⟩,⟨Z1366,Z5205,Z1366,Z1366⟩,⟨Z2401,Z6023,Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6823,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4486 u106 106),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5341,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2645,Z2645⟩,⟨Z3456,(R (R Z7068 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7279 u82 82),(R u65 Z31 65)⟩,⟨Z950,(R Z4786 u72 72),Z950,Z950⟩,⟨(R u102 Z1970 102),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2882 u24 24),Z6448,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3930,(R (R Z7529 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R Z1150 u24 24),Z5083,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2157 u44 44),(R Z5832 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6650,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨Z484,Z4262,Z7752,Z484⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z5234 u90 90),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u49 Z2524 49),Z6063,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6894,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,(R Z4538 u112 112),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5392,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6232 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7108,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R (R Z7319 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z980,(R (R Z4825 u72 72) u90 90),Z980,Z980⟩,⟨Z2010,(R Z5633 u106 106),Z2010,Z2010⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),(R Z4006 u72 72),(R (R Z7548 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1248,(R Z5131 u106 106),Z1248,Z1248⟩,⟨Z2327,(R Z5865 u112 112),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z6728,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4326,Z7841,(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1469 u30 30),(R Z5288 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2542 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R (R Z6953 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1817 u107 107),Z5416,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2753,Z6343,Z2753,Z2753⟩,⟨Z3575,Z7157,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R (R Z7403 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1023,(R Z4878 u72 72),Z1023,Z1023⟩,⟨(R u36 Z2047 36),(R (R Z5689 u106 106) u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2961,Z6571,Z2961,Z2961⟩⟩,⟨⟨(R Z376 u24 24),Z4122,Z7574,(R Z376 u24 24)⟩,⟨Z1296,(R Z5177 u106 106),Z1296,Z1296⟩,⟨Z2355,Z5983,Z2355,Z2355⟩,⟨(R u94 Z3212 94),(R (R Z6779 u24 24) u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4402 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1536 94),Z5314,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2593 u82 82),Z6144,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),(R Z4692 u107 107),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,(R Z5481 u106 106),Z1886,Z1886⟩,⟨Z2790,(R (R Z6374 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3619,(R Z7198 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7231 u82 82),(R u65 Z19 65)⟩,⟨Z889,(R (R Z4770 u72 72) u90 90),Z889,Z889⟩,⟨(R u102 Z1958 102),(R Z5529 u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R (R Z7505 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1082,Z5068,Z1082,Z1082⟩,⟨(R Z2134 u106 106),Z5744,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6622,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4212,Z7672,(R u65 Z452 65)⟩,⟨Z1375,Z5214,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),Z6839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4510,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5348 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u36 Z2663 36),(R Z6199 u82 82),(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3464,(R (R Z7086 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7289 u82 82),(R u1 Z36 1)⟩,⟨Z961,(R (R Z4795 u72 72) u112 112),Z961,Z961⟩,⟨(R u102 Z1974 102),(R (R Z5577 u90 90) u112 112),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2886,Z6460,Z2886,Z2886⟩⟩,⟨⟨(R Z273 u38 38),Z3971,(R (R Z7533 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1168,Z5091,Z1168,Z1168⟩,⟨(R Z2210 u44 44),(R (R (R Z5839 u106 106) u107 107) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3119 124),Z6667,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4282,Z7765,(R (R Z510 u90 90) u106 106)⟩,⟨(R u124 Z1427 124),(R Z5243 u112 112),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2528 113),Z6072,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z6910 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z717 94),Z4544,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 Z1757 102),(R Z5398 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2719 49),Z6255,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,Z7339,(R Z87 u82 82)⟩,⟨Z990,(R Z4835 u72 72),Z990,Z990⟩,⟨Z2024,(R (R Z5639 u107 107) u112 112),Z2024,Z2024⟩,⟨(R u49 Z2926 49),Z6543,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4020 u72 72),(R (R Z7553 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1273,(R Z5142 u107 107),Z1273,Z1273⟩,⟨Z2340,Z5954,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6736,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4354 u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u94 Z1479 94),(R (R Z5294 u106 106) u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2546 49),Z6122,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R (R Z6958 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),(R Z4654 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1824 36),(R (R Z5427 u90 90) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2768,(R (R Z6354 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3585,Z7169,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z141,Z3827,(R (R Z7408 u24 24) u88 88),Z141⟩,⟨Z1032,(R (R Z4884 u72 72) u106 106),Z1032,Z1032⟩,⟨(R u102 Z2059 102),(R Z5702 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2984,Z6576,Z2984,Z2984⟩⟩,⟨⟨Z406,Z4142,Z7617,Z406⟩,⟨Z1303,(R Z5187 u112 112),Z1303,Z1303⟩,⟨Z2364,Z5992,Z2364,Z2364⟩,⟨Z3217,(R (R Z6797 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z632 15),(R Z4410 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1546 94),Z5322,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2608 49),Z6156,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z7041 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4706,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1896 u38 38),(R (R Z5488 u106 106) u107 107),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2794,(R (R Z6380 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3637,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R Z7251 u82 82),(R u65 Z23 65)⟩,⟨Z925,(R Z4776 u72 72),Z925,Z925⟩,⟨(R u102 Z1962 102),(R Z5537 u90 90),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2849 127),Z6419,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R (R Z7510 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5073,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2143,Z5751,Z2143,Z2143⟩,⟨(R u124 Z3101 124),Z6630,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z466,Z4234,Z7682,Z466⟩,⟨Z1390,(R Z5223 u90 90),Z1390,Z1390⟩,⟨(R Z2476 u44 44),Z6043,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),Z6853,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4526 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1659,Z5360,Z1659,Z1659⟩,⟨Z2680,(R Z6207 u82 82),Z2680,Z2680⟩,⟨Z3491,(R (R Z7091 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R Z7307 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z967,(R (R Z4806 u72 72) u106 106),Z967,Z967⟩,⟨Z1978,(R Z5585 u90 90),Z1978,Z1978⟩,⟨Z2897,Z6468,Z2897,Z2897⟩⟩,⟨⟨(R u102 Z291 102),(R Z3984 u72 72),(R (R Z7538 u24 24) u88 88),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),(R Z5110 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,(R (R Z5847 u106 106) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4294,Z7779,(R u15 Z531 15)⟩,⟨(R u76 Z1437 76),Z5260,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2532 113),Z6087,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4624 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1772 36),(R Z5403 u107 107),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2732 113),Z6292,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3542,Z7117,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,Z7361,(R u1 Z102 1)⟩,⟨Z1006,(R Z4851 u72 72),Z1006,Z1006⟩,⟨Z2029,(R Z5649 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6555,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4030 u72 72),(R (R Z7561 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),Z5147,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2344,(R Z5963 u82 82),Z2344,Z2344⟩,⟨Z3194,(R Z6751 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4374 u90 90),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u94 Z1483 94),(R Z5300 u107 107),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2550 49),Z6132,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4660 u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1831 36),Z5446,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2777 u38 38),(R (R Z6363 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3595,(R Z7176 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3832,Z7484,(R u36 Z160 36)⟩,⟨Z1048,(R (R (R Z4890 u72 72) u107 107) u112 112),Z1048,Z1048⟩,⟨Z2087,(R Z5728 u112 112),Z2087,Z2087⟩,⟨Z2990,Z6594,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R Z4162 u106 106),Z7646,(R u1 Z415 1)⟩,⟨(R Z1314 u30 30),Z5195,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2372 u38 38),Z6002,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u94 Z3222 94),(R (R Z6802 u24 24) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5329 u90 90),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2622 113),Z6163,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,(R Z7047 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5493 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2799 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3644,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7264 u82 82),(R u65 Z27 65)⟩,⟨Z940,(R (R Z4780 u72 72) u112 112),Z940,Z940⟩,⟨(R u102 Z1966 102),(R (R Z5559 u90 90) u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2859,Z6438,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3907,(R (R Z7524 u24 24) u88 88),Z247⟩,⟨(R u94 Z1122 94),Z5077,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2153,(R Z5822 u106 106),Z2153,Z2153⟩,⟨(R u124 Z3108 124),Z6639,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4244,Z7687,(R Z480 u12 12)⟩,⟨Z1395,(R (R Z5229 u90 90) u107 107),Z1395,Z1395⟩,⟨(R u49 Z2510 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6878,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z706,Z4533,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2688 124),(R Z6219 u82 82),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R (R Z7313 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z973,(R (R (R Z4819 u72 72) u90 90) u106 106),Z973,Z973⟩,⟨Z2004,(R Z5601 u106 106),Z2004,Z2004⟩,⟨(R Z2908 u88 88),Z6483,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z300,(R (R Z3994 u72 72) u90 90),(R (R Z7543 u24 24) u88 88),Z300⟩,⟨Z1235,Z5116,Z1235,Z1235⟩,⟨Z2316,(R Z5856 u107 107),Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R Z6714 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4310,Z7822,(R u79 Z550 79)⟩,⟨Z1447,(R Z5264 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4634 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1812 u100 100) u107 107),Z5409,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u113 Z2743 113),Z6314,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,Z7136,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R (R Z7398 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4855 u72 72) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u36 Z2037 36),Z5660,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),Z6564,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z364,(R Z4038 u72 72),(R (R Z7565 u24 24) u88 88),Z364⟩,⟨Z1287,(R (R Z5172 u106 106) u107 107),Z1287,Z1287⟩,⟨Z2349,(R (R Z5974 u24 24) u88 88),Z2349,Z2349⟩,⟨(R Z3201 u30 30),(R Z6763 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4380 u90 90),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u94 Z1529 94),(R Z5307 u112 112),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2570 113),Z6139,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,Z6998,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4678 u107 107) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5458 u107 107),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u102 Z2782 102),(R (R Z6370 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3615,(R Z7184 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3854,(R (R Z7494 u24 24) u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨Z1063,(R (R Z4898 u72 72) u112 112),Z1063,Z1063⟩,⟨Z2104,(R Z5733 u106 106),Z2104,Z2104⟩,⟨(R (R Z3016 u90 90) u106 106),Z6602,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u112 112),Z7653,(R u65 Z434 65)⟩,⟨Z1355,(R Z5201 u106 106),Z1355,Z1355⟩,⟨(R u102 Z2383 102),Z6008,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),Z6817,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5335 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6172 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R Z7054 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4752 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5503 u112 112),Z1923,Z1923⟩,⟨(R u63 Z2811 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3663,(R Z7217 u82 82),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7228 u82 82),(R u1 Z12 1)⟩,⟨Z886,(R Z4765 u72 72),Z886,Z886⟩,⟨(R u102 Z1955 102),(R Z5521 u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),Z6402,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R (R Z7502 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1074,Z5062,Z1074,Z1074⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z5740 u107 107),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6615,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,Z7665,(R u65 Z447 65)⟩,⟨Z1367,Z5207,Z1367,Z1367⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6024,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),Z6825,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,(R Z4490 u107 107),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5344,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z6184 u82 82),Z2647,Z2647⟩,⟨Z3458,(R (R Z7082 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R Z7282 u82 82),(R u65 Z32 65)⟩,⟨Z951,(R Z4787 u72 72),Z951,Z951⟩,⟨(R u102 Z1971 102),(R (R Z5569 u90 90) u106 106),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2883 u24 24),Z6455,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3931,(R (R Z7530 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),(R Z5084 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2159 u44 44),(R Z5834 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6652,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R Z485 u12 12),Z4266,Z7755,(R Z485 u12 12)⟩,⟨(R (R Z1420 u12 12) u60 60),Z5236,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R u113 Z2525 113),Z6064,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4540 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1712,(R Z5393 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,Z7109,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7333,(R u65 Z66 65)⟩,⟨Z984,(R Z4827 u72 72),Z984,Z984⟩,⟨Z2013,(R (R Z5634 u106 106) u112 112),Z2013,Z2013⟩,⟨(R u49 Z2914 49),Z6536,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4007 u72 72),(R (R Z7549 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1257,(R Z5134 u112 112),Z1257,Z1257⟩,⟨Z2328,(R Z5870 u112 112),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z6731 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4328,Z7849,(R u76 Z599 76)⟩,⟨(R Z1470 u30 30),Z5289,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R (R Z6955 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),(R Z5418 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2755,Z6344,Z2755,Z2755⟩,⟨Z3577,Z7159,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R (R Z7404 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1025,(R (R Z4879 u72 72) u112 112),Z1025,Z1025⟩,⟨(R u36 Z2048 36),(R Z5690 u106 106),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨(R Z377 u24 24),Z4126,Z7576,(R Z377 u24 24)⟩,⟨Z1297,(R (R Z5179 u107 107) u112 112),Z1297,Z1297⟩,⟨Z2358,Z5984,Z2358,Z2358⟩,⟨(R u94 Z3213 94),(R (R Z6793 u24 24) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4406 u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1540 94),Z5315,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2594,Z6147,Z2594,Z2594⟩,⟨Z3380,(R Z7037 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z766 15),(R Z4694 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z5482 u107 107),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z6375 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3620,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R Z7234 u82 82),(R u65 Z20 65)⟩,⟨Z917,(R Z4771 u72 72),Z917,Z917⟩,⟨(R u102 Z1959 102),(R Z5534 u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),Z6414,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R (R Z7506 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1083,(R Z5069 u112 112),Z1083,Z1083⟩,⟨(R Z2135 u107 107),Z5746,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3062 127),Z6623,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4222,Z7674,Z455⟩,⟨Z1382,(R Z5215 u106 106),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6841,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4522,Z693,Z693⟩,⟨(R Z1629 u30 30),Z5349,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u36 Z2666 36),(R Z6200 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3465,(R (R Z7087 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7290 u82 82),(R u1 Z37 1)⟩,⟨Z964,(R Z4796 u72 72),Z964,Z964⟩,⟨(R u102 Z1975 102),(R Z5580 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2888,Z6463,Z2888,Z2888⟩⟩,⟨⟨(R u102 Z282 102),(R Z3978 u72 72),(R (R Z7535 u24 24) u88 88),(R u102 Z282 102)⟩,⟨Z1171,(R Z5098 u112 112),Z1171,Z1171⟩,⟨(R Z2212 u44 44),(R (R Z5843 u106 106) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,Z6668,Z3124,Z3124⟩⟩,⟨⟨Z512,(R Z4286 u106 106),Z7766,Z512⟩,⟨(R u76 Z1428 76),Z5247,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2529 113),Z6075,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),(R Z6913 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,Z4550,Z719,Z719⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5399 u106 106) u112 112),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2724,Z6268,Z2724,Z2724⟩,⟨Z3536,Z7114,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7340,Z88⟩,⟨(R Z995 u24 24),(R Z4838 u72 72),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2025,(R Z5643 u112 112),Z2025,Z2025⟩,⟨(R u49 Z2927 49),Z6544,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4022 u72 72) u106 106),(R (R Z7554 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1274,Z5143,Z1274,Z1274⟩,⟨Z2341,Z5955,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6747,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4356 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u94 Z1480 94),(R Z5295 u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2547 49),Z6123,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,Z6972,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4657 u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1825 36),Z5435,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2771,(R (R Z6355 u24 24) u88 88),Z2771,Z2771⟩,⟨Z3589,Z7171,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z147,Z3829,(R (R Z7409 u24 24) u88 88),Z147⟩,⟨Z1037,(R (R (R Z4885 u72 72) u106 106) u112 112),Z1037,Z1037⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z5704 u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R Z2987 u60 60),Z6580,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4146,Z7631,(R u1 Z408 1)⟩,⟨Z1304,(R Z5189 u112 112),Z1304,Z1304⟩,⟨Z2367,Z5994,Z2367,Z2367⟩,⟨(R u94 Z3218 94),(R (R Z6798 u24 24) u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4411 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1547 u90 90) 94),(R Z5323 u112 112),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u49 Z2609 49),Z6158,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R Z7043 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4710 u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1897,(R Z5489 u106 106),Z1897,Z1897⟩,⟨(R u102 Z2795 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3639,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R Z7254 u82 82),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4777 u72 72) u106 106),Z926,Z926⟩,⟨(R u102 Z1963 102),(R (R Z5538 u90 90) u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2850 127),Z6420,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R (R Z7511 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R u94 Z1110 94),(R Z5074 u90 90),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2144,(R Z5818 u106 106),Z2144,Z2144⟩,⟨(R u124 (R u108 Z3105 108) 124),Z6631,(R u124 (R u108 Z3105 108) 124),(R u124 (R u108 Z3105 108) 124)⟩⟩,⟨⟨Z476,(R Z4238 u112 112),Z7683,Z476⟩,⟨Z1392,(R Z5224 u90 90),Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z6044,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),Z6865,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4528 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5365,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2682 124),(R Z6208 u82 82),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3493,(R (R Z7092 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z7308 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z969,(R Z4810 u72 72),Z969,Z969⟩,⟨Z1983,(R Z5591 u106 106),Z1983,Z1983⟩,⟨Z2899,Z6471,Z2899,Z2899⟩⟩,⟨⟨(R u102 Z292 102),(R Z3986 u72 72),(R (R Z7539 u24 24) u88 88),(R u102 Z292 102)⟩,⟨(R Z1179 u88 88),(R (R Z5111 u90 90) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2301,(R (R Z5849 u106 106) u112 112),Z2301,Z2301⟩,⟨(R u63 Z3136 63),Z6703,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4298 u112 112),Z7780,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 Z1438 124),(R Z5261 u106 106),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u113 Z2533 113),Z6091,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6942,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4626 u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5404 u107 107) u112 112),Z1783,Z1783⟩,⟨(R u113 Z2733 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3543,Z7131,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,Z7380,(R u1 Z103 1)⟩,⟨Z1016,(R (R Z4852 u72 72) u106 106),Z1016,Z1016⟩,⟨Z2030,(R Z5656 u106 106),Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6556,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4032 u72 72),(R (R Z7562 u24 24) u88 88),(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),(R Z5165 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2345,(R Z5964 u82 82),Z2345,Z2345⟩,⟨Z3198,(R Z6752 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4377 u90 90),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1492,(R Z5303 u112 112),Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z6135,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z6980,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),(R Z4662 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1834 36),(R Z5447 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2778 u38 38),(R (R Z6364 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3596,(R Z7178 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3842,(R (R Z7489 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1051,(R (R Z4894 u72 72) u112 112),Z1051,Z1051⟩,⟨Z2089,Z5729,Z2089,Z2089⟩,⟨(R Z2991 u60 60),Z6595,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4170,Z7648,(R u1 Z421 1)⟩,⟨Z1341,Z5196,Z1341,Z1341⟩,⟨(R Z2373 u38 38),Z6003,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u94 Z3223 94),(R (R Z6803 u24 24) u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z648 79),Z4438,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z5332 u90 90),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2623 113),Z6164,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,(R Z7049 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4726,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R (R Z5495 u107 107) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2801,(R (R Z6391 u24 24) u88 88),Z2801,Z2801⟩,⟨Z3654,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7274 u82 82),(R u65 Z28 65)⟩,⟨Z941,(R Z4781 u72 72),Z941,Z941⟩,⟨(R u102 Z1967 102),(R (R Z5562 u90 90) u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2871,Z6439,Z2871,Z2871⟩⟩,⟨⟨Z249,Z3911,(R (R Z7525 u24 24) u88 88),Z249⟩,⟨(R (R Z1125 u82 82) u88 88),Z5080,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2154,(R (R Z5824 u107 107) u112 112),Z2154,Z2154⟩,⟨(R u124 (R u108 Z3109 108) 124),Z6643,(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R Z481 u12 12),Z4250,Z7734,(R Z481 u12 12)⟩,⟨Z1396,(R Z5230 u90 90),Z1396,Z1396⟩,⟨(R u49 Z2511 49),Z6051,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),(R Z6884 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4534,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5369 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2691 124),(R Z6223 u82 82),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3500,Z7098,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R (R Z7316 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z974,(R (R Z4821 u72 72) u90 90),Z974,Z974⟩,⟨Z2006,(R Z5602 u107 107),Z2006,Z2006⟩,⟨(R Z2909 u88 88),Z6487,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3998 u72 72),(R (R Z7544 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1236,(R Z5120 u106 106),Z1236,Z1236⟩,⟨Z2318,(R (R Z5857 u107 107) u112 112),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4312,Z7827,(R u79 Z555 79)⟩,⟨Z1464,Z5265,Z1464,Z1464⟩,⟨(R u113 Z2538 113),(R Z6103 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z6950 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4636 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5411,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u113 Z2744 113),Z6316,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,Z7144,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3808,(R (R Z7399 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z1020 u82 82),(R Z4856 u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2038,(R Z5680 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z6566,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z366,(R Z4040 u72 72),(R (R Z7566 u24 24) u88 88),Z366⟩,⟨Z1290,(R Z5173 u106 106),Z1290,Z1290⟩,⟨Z2351,(R (R Z5976 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3208,(R (R Z6765 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4390 u90 90),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u94 Z1530 94),(R Z5309 u112 112),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2572 113),Z6140,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4680 u107 107) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5460 u112 112),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2783,(R (R Z6371 u24 24) u88 88),Z2783,Z2783⟩,⟨Z3616,(R Z7185 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3861,(R (R Z7497 u24 24) u88 88),Z194⟩,⟨Z1064,(R (R Z4900 u72 72) u112 112),Z1064,Z1064⟩,⟨Z2105,(R (R Z5734 u106 106) u112 112),Z2105,Z2105⟩,⟨Z3018,Z6603,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4178,Z7654,(R u65 Z437 65)⟩,⟨Z1356,(R Z5202 u107 107),Z1356,Z1356⟩,⟨Z2384,Z6015,Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6819,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4470,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5336 u90 90) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6176 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7058,Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4754 u72 72) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1951 102),(R Z5510 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u63 Z2814 63),(R (R Z6396 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3665,(R Z7218 u82 82),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33172 ok33172)
