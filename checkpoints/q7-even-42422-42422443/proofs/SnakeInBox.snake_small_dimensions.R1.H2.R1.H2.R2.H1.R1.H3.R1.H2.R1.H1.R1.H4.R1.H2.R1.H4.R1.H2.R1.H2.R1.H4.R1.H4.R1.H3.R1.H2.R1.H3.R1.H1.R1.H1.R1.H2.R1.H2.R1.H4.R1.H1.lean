import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s33530 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1080981565829988376) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 9298086860234290741312) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 7748461254658811691028) (lf 1974385) (lf 1974385))) (node (node (lf 5033517067) (lf 13423108168) (lf 5033517067) (lf 5033517067)) (node (lf 133603213598867) (lf 9150566931048665137180) (lf 133603213598867) (lf 133603213598867)) (node (lf 47834326425623) (lf 9298140915524447191126) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305946681) (lf 118758262505560) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 9150404794865009737744) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 13422461000) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398294557) (lf 122607492726834) (lf 51133398294557) (lf 51133398294557)) (lf 2056383)) (node (node (lf 10478164980977407000588) (lf 105557411594264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 47833655336967) (lf 117653516222508) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781927) (lf 7969885227341442498568) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 113260167282716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 647245) (lf 8855355999663247949896) (lf 647245) (lf 647245)) (node (lf 16577880243) (lf 91270471811110) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217805837) (lf 1080977167783411747) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 16912449580) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1004384090159480844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180837560) (lf 7969822195638356869162) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 83417800140907063963435012) (lf 7896125277042280857616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260109979) (lf 138552290541646) (lf 138001260109979) (lf 138001260109979)) (node (lf 138553297944780) (lf 1099000917913403462) (lf 138553297944780) (lf 138553297944780)) (lf 8657969217)) (node (node (lf 270359) (lf 963869282075574296) (lf 270359) (lf 270359)) (node (lf 1035941177416278150) (lf 9150404814656219037748) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726091) (lf 8117234002149041668108) (lf 15906726091) (lf 15906726091)) (lf 3162419))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 7084369465202851627036) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 7896134317226884448332) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 972875387053473842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 918820095555379338) (lf 85771570872336) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 93696104730989123407855638) (lf 131953475846196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 1004411578487455764) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 9003002001051137835064) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 9150548910053085855760) (lf 14429642899) (lf 14429642899)) (node (lf 138550948823196) (lf 864790088797028396) (lf 138550948823196) (lf 138550948823196)) (node (lf 942183) (lf 122610311299164) (lf 942183) (lf 942183)) (lf 3293443)) (node (node (lf 1564823) (lf 105558753935384) (lf 1564823) (lf 1564823)) (node (lf 50033081294923) (lf 9298140896832749518900) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630434348) (lf 8707610877302113878028) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3440961))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16107700368) (lf 7600977378459460927516) (lf 16107700368) (lf 16107700368)) (node (lf 133055538421906) (lf 1135020364117213262) (lf 133055538421906) (lf 133055538421906)) (node (lf 7986798647) (lf 990900780679266374) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 117660227125306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 122609640702034) (lf 121510733439179) (lf 121510733439179)) (lf 16980549853)) (node (node (lf 10537361555) (lf 11677319192) (lf 10537361555) (lf 10537361555)) (node (lf 2105537) (lf 927851479636181036) (lf 2105537) (lf 2105537)) (node (lf 7852597349) (lf 8117233999950018412552) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 10805813393) (lf 963882476215304216) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212746) (lf 8043708259921224646714) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1957999) (lf 9003001976861882023948) (lf 1957999) (lf 1957999)) (lf 3178833)))) (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 1117012562409111576) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629901) (lf 1116998268757901376) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952557) (lf 7969939277134040809492) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 14362632278) (lf 13624254603) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 12080021548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748167) (lf 122609103093823) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554777) (lf 1062970469345230940) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013756563) (lf 864770298930003984) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261812) (lf 138551887888456) (lf 136352328261812) (lf 136352328261812)) (node (lf 6241820749) (lf 1004418177973239864) (lf 6241820749) (lf 6241820749)) (lf 1958111)) (node (node (lf 10537361549) (lf 5637505048) (lf 10537361549) (lf 10537361549)) (node (lf 98531217785703672605851654) (lf 1117010363385823276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 8117513223126915891208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3260711))) (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 131951865233436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925775) (lf 8043708267617806041160) (lf 925775) (lf 925775)) (node (lf 9224480056519836713138) (lf 891806195714146346) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017453136196747268) (lf 810727101253746704) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416622741) (lf 11677630510) (lf 12416622741) (lf 12416622741)) (node (lf 66526426882133) (lf 1004413776973873164) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255266907) (lf 7969885253729721565240) (lf 8255266907) (lf 8255266907))) (node (node (lf 99516339626117) (lf 927820693713305616) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980123835) (lf 16643981396) (lf 16980123835) (lf 16980123835)) (node (lf 1827035) (lf 122609103339594) (lf 1827035) (lf 1827035)) (lf 17249050817)) (node (node (lf 516111) (lf 864791188308672536) (lf 516111) (lf 516111)) (node (lf 7047028807) (lf 7600959377255090946100) (lf 7047028807) (lf 7047028807)) (node (lf 16846250187) (lf 828752500785348620) (lf 16846250187) (lf 16846250187)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 864776895999770652) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618214931) (lf 1080976068271833164) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028021) (lf 1098976176620077106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3154255887) (lf 9664036880) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 109963377180726) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564376776) (lf 1004423673115541524) (lf 14564376776) (lf 14564376776)) (node (lf 14020102025499227553884) (lf 1062958370959196230) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 963870385950048390) (lf 9150666003643397701648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 1116992771199516716) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 134155384815720) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 8191210140627507527822) (lf 1116998268757737496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416455883) (lf 9150449851752004452406) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057873101) (lf 7969822179145682452492) (lf 132507057873101) (lf 132507057873101)) (lf 3162439))) (node (node (node (lf 9740205143287027277828) (lf 1335320) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 92487031301390908245950482) (lf 8855355975473992138780) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 9150666037728258162766) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 945866983428735050) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 900799095143497744) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855771) (lf 14966620264) (lf 138003407855771) (lf 138003407855771)) (lf 1056887)) (node (node (lf 12550627475) (lf 12885426200) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 1080973869248479276) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 828752500516913160) (lf 15906676901) (lf 15906676901)) (lf 3424537)) (node (node (lf 319523) (lf 1135019264605519896) (lf 319523) (lf 319523)) (node (lf 5167996941) (lf 7600959383852160712768) (lf 5167996941) (lf 5167996941)) (node (lf 7449927727) (lf 828752501322219540) (lf 7449927727) (lf 7449927727)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 10469343260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731143) (lf 8855419045659984740416) (lf 7449731143) (lf 7449731143)) (node (lf 7852679251) (lf 8117540251321749930004) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 13422362668) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 1004400582565707784) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283577) (lf 1099008062457282668) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 7527172381168909221904) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 119860458373196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241755165) (lf 1062972119954849848) (lf 6241755165) (lf 6241755165)) (lf 8658067577)) (node (node (lf 10805813389) (lf 136347495268376) (lf 10805813389) (lf 10805813389)) (node (lf 113812943986823) (lf 864786791604420654) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044872) (lf 9002983960264349253640) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 864776894657429532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 925773) (lf 981894675970031688) (lf 925773) (lf 925773)) (node (lf 68727597867061) (lf 990885387516477482) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112710479093899) (lf 918813493921251344) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 102266661453876) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401625) (lf 122604942589964) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 7969903268128231079992) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966046916740) (lf 9150512881256066826256) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953493661) (lf 138552827412566) (lf 12953493661) (lf 12953493661)) (node (lf 1056861) (lf 1004423677276291154) (lf 1056861) (lf 1056861)) (lf 1157563659344281792)) (node (node (lf 1319055) (lf 963870381587218456) (lf 1319055) (lf 1319055)) (node (lf 7047028745) (lf 8043699249423435006004) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 972867688861466636) (lf 1941613) (lf 1941613)) (lf 3309881))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 16174817455) (lf 9150449837458353291292) (lf 16174817455) (lf 16174817455)) (node (lf 102158438020456222074355730) (lf 9150548943038434689100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513076) (lf 972878685588357176) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745239183) (lf 105562780467216) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 117659958689846) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776136) (lf 105014501867558) (lf 16644776136) (lf 16644776136)) (node (lf 16980599021) (lf 9002984000946279481426) (lf 16980599021) (lf 16980599021))) (node (node (lf 48932092846089) (lf 864776894657298456) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 927847081589604396) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 6789032397843495747592) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 4362346525) (lf 109956800512024) (lf 4362346525) (lf 4362346525)) (node (lf 120410282221707) (lf 927841584434233398) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104396091597) (lf 9002902897670079692812) (lf 139104396091597) (lf 139104396091597)) (lf 3293511))) (node (node (node (lf 900799099506311300) (lf 360483) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 100617462112403) (lf 8855364982673246896156) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672078421) (lf 1117010363385823316) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 1062960573740580938) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805715081) (lf 1116971880478507024) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542169) (lf 12885590080) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029609626) (lf 1004413778718703654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 14698373275) (lf 688152) (lf 14698373275) (lf 14698373275)) (node (lf 15369576581) (lf 112155823800364) (lf 15369576581) (lf 15369576581)) (node (lf 1892455) (lf 972867688593031176) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 1368227) (lf 1080977167783411736) (lf 1368227) (lf 1368227)) (node (lf 6241755149) (lf 7600977398250670227520) (lf 6241755149) (lf 6241755149)) (node (lf 16175194319) (lf 972867689398337556) (lf 16175194319) (lf 16175194319)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 7600977402648716738632) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 765703207124287526) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740957921293) (lf 927851485340483656) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 14362001452) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1004423672310235144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284664) (lf 8707755006783841157158) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029701) (lf 9150485859658302554128) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550758555) (lf 13825114190) (lf 12550758555) (lf 12550758555)) (node (lf 139103053766861) (lf 1004421477447696454) (lf 139103053766861) (lf 139103053766861)) (lf 8658034801)) (node (node (lf 14832345237) (lf 864790088797028376) (lf 14832345237) (lf 14832345237)) (node (lf 127008023109831) (lf 9298140893534214635566) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 6789068428839538032652) (lf 7315742763) (lf 7315742763)) (lf 3359023))) (node (node (node (lf 1155205) (lf 3482023) (lf 1155205) (lf 1155205)) (node (lf 11142328850567594852390) (lf 1134992876326191132) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 598033) (lf 8855419050058031251528) (lf 598033) (lf 598033)) (node (lf 112434676557187077582389332) (lf 828760198977355826) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 112710479093893) (lf 981863889643962384) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 113261777895476) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901717) (lf 1004393986301149204) (lf 8120901717) (lf 8120901717)) (node (lf 16846250203) (lf 8117513249515194957880) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 1080943082922999824) (lf 3691192343) (lf 3691192343)) (node (lf 105565599989916) (lf 136355548954736) (lf 105565599989916) (lf 105565599989916)) (node (lf 876645) (lf 1004423677678944344) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 1269903) (lf 1080966172666970136) (lf 1269903) (lf 1269903)) (node (lf 119310502125705) (lf 963869282075836468) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129722466349) (lf 1098968478428069900) (lf 62129722466349) (lf 62129722466349)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 16107700398) (lf 900805693018800156) (lf 16107700398) (lf 16107700398)) (node (lf 133605361344659) (lf 963883575726997582) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982748852) (lf 1098979475154960440) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11745222791) (lf 9664364560) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 105015709827128) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249050861) (lf 8707854113463434182744) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 981870486713761816) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 1080969471201902636) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 738671711876186120) (lf 1990819) (lf 1990819)) (lf 3326221)) (node (node (lf 270361) (lf 1117002666804314136) (lf 270361) (lf 270361)) (node (lf 1053962173398221003) (lf 864793388674187322) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1080994218402152652) (lf 8117513225325939146764) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3244363))) (node (node (node (lf 109960827576452) (lf 12080930868) (lf 109960827576452) (lf 109960827576452)) (node (lf 133602810945683) (lf 1116978477548601372) (lf 133602810945683) (lf 133602810945683)) (node (lf 12544308438262711230484) (lf 1117024657037197396) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 2039929) (lf 115459727622226) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 7600869285471334072336) (lf 5570207763) (lf 5570207763)) (node (lf 11511308769138242387992) (lf 136352327729216) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 6241869901) (lf 1004411580500721714) (lf 6241869901) (lf 6241869901)) (lf 2105535)) (node (node (lf 10477894764999764770828) (lf 16643981336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 125358017413252) (lf 113255335444524) (lf 125358017413252) (lf 125358017413252)) (node (lf 6912794663) (lf 1098968478159634440) (lf 6912794663) (lf 6912794663)) (lf 3522845)) (node (node (lf 125356406513826) (lf 131948912214040) (lf 125356406513826) (lf 125356406513826)) (node (lf 15906480331) (lf 7896134310629814681664) (lf 15906480331) (lf 15906480331)) (node (lf 16040911055) (lf 1098968478964940820) (lf 16040911055) (lf 16040911055)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 1117010363385823256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906611405) (lf 963875879145603136) (lf 15906611405) (lf 15906611405)) (node (lf 7584194665) (lf 7969822183543728963604) (lf 7584194665) (lf 7584194665))) (node (node (lf 9597722763) (lf 13691543628) (lf 9597722763) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 9298140883638609985564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788998) (lf 9150666042126304673878) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66527500640313) (lf 1062968270321975384) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161191059) (lf 9297978747454954586128) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 119860189937736) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725718605901) (lf 1062972119552196658) (lf 68725718605901) (lf 68725718605901)) (lf 2023663)) (node (node (lf 10478164982626875768844) (lf 109955994976280) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56629748359175) (lf 131948912214060) (lf 56629748359175) (lf 56629748359175)) (node (lf 15503777959) (lf 8707754990291166740488) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 729663413244969092) (lf 3228009) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 102816082649227) (lf 10469670940) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583948877) (lf 9150503904843137646664) (lf 7583948877) (lf 7583948877)) (node (lf 16846315731) (lf 1062940782531280934) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000833945388945089052676) (lf 1117010366271782998) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322573477) (lf 98967723868206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 122606553497612) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 8117396148228301717546) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 8043699229632225706000) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 14362001492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510666272924) (lf 1004418179181199434) (lf 121510666272924) (lf 121510666272924)) (lf 1056833)) (node (node (lf 221207) (lf 981883680853491736) (lf 221207) (lf 221207)) (node (lf 1035945575462789254) (lf 7896071253637961613364) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726059) (lf 747687707492532236) (lf 15906726059) (lf 15906726059)) (lf 3277107))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 819740899725983772) (lf 16040452267) (lf 16040452267)) (node (lf 50033483997203) (lf 8855365009061525962828) (lf 50033483997203) (lf 50033483997203)) (node (lf 136905641320629) (lf 990889785562988594) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 918820095354028164) (lf 6641530507245635469328) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 136351522422836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 1004413777510744084) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 8117540278809540624454) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 9298122862643030704144) (lf 12282159239) (lf 12282159239)) (node (lf 138551351476380) (lf 98961684070444) (lf 138551351476380) (lf 138551351476380)) (node (lf 942187) (lf 1062972122370768988) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 1826967) (lf 963875879145439256) (lf 1826967) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 7600923349557583544374) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824868412175078228012) (lf 7453286323483111211020) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506497))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 918820091528314908) (lf 1466419) (lf 1466419)) (node (lf 1089990970954113170) (lf 8855401038958056620110) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986667575) (lf 108862657855558) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 138548129792016) (lf 1140973577) (lf 1140973577)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 118760074936408) (lf 121510733439131) (lf 121510733439131)) (lf 16980484317)) (node (node (lf 10537361547) (lf 12080021528) (lf 10537361547) (lf 10537361547)) (node (lf 12953526433) (lf 109956800512044) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 747687707224096776) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 12953329821) (lf 981896874993221656) (lf 12953329821) (lf 12953329821)) (node (lf 1679437) (lf 1080966172667183162) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 747687708029403156) (lf 7584211047) (lf 7584211047)) (lf 3211601)))) (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 1135026961187029016) (lf 127005338427527) (lf 127005338427527)) (node (lf 1062970472097464460) (lf 1135012667535818816) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140753663541484) (lf 8117513229723985657876) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 14631067738) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 12214255660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 1004384089891045384) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554745) (lf 1098999266364260444) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 8855301925681393827856) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 972882535221231672) (lf 8389369941) (lf 8389369941)) (lf 1958079)) (node (node (lf 121506572230797) (lf 117653515894808) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 1135026961187029036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044900) (lf 9002956938666584981512) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 136349911810076) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647185) (lf 8855365006862502707272) (lf 647185) (lf 647185)) (node (lf 2007157) (lf 909820594223661098) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098436) (lf 819734300642705424) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16443187381) (lf 131953073193006) (lf 16443187381) (lf 16443187381)) (node (lf 48934106603545) (lf 1004418175020449804) (lf 48934106603545) (lf 48934106603545)) (node (lf 8255135803) (lf 8117459206319666413624) (lf 8255135803) (lf 8255135803))) (node (node (lf 810733704834072708) (lf 7896134284241535614992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12550840477) (lf 16912449620) (lf 12550840477) (lf 12550840477)) (node (lf 1827031) (lf 1062972121162809418) (lf 1827031) (lf 1827031)) (lf 17249018097)) (node (node (lf 10551816850932691550222) (lf 918834384642424856) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4899528713) (lf 900818887158333492) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 891802895568650252) (lf 16846250155) (lf 16846250155)) (lf 3473719))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 7896071240443822080028) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026183699) (lf 1117004865827668044) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641205941) (lf 891813892295540792) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301985295) (lf 98965710602256) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644776150) (lf 122605479460884) (lf 16644776150) (lf 16644776150)) (node (lf 14020102025498824900700) (lf 8117540281008563880010) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 31337759285257) (lf 9298239956233342550032) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 864793387331960876) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1099008066416705644) (lf 1990885) (lf 1990885)) (lf 3260681)) (node (node (lf 1318945) (lf 1135012667535654936) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 9298023804341949300790) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104127639757) (lf 828739304229896204) (lf 139104127639757) (lf 139104127639757)) (lf 3211591))) (node (node (node (lf 110510650499207) (lf 117658683621400) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031319405306755432466) (lf 9298077833243826683932) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045651) (lf 9298239990318203011150) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 972888581193007178) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956873) (lf 927820693310373904) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558553) (lf 109964048269376) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 129755191214188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007735)) (node (node (lf 14698111123) (lf 13422362648) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1117002666804314156) (lf 680003) (lf 680003)) (node (lf 2007269) (lf 891802895300214792) (lf 2007269) (lf 2007269)) (lf 3490073)) (node (node (lf 352291) (lf 113255335444504) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 900825484228100160) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 891802896105521172) (lf 7449731119) (lf 7449731119)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 95667980976156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302181903) (lf 9150666030031676768320) (lf 5302181903) (lf 5302181903)) (node (lf 7852679219) (lf 972858890352525332) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 900818892459933748) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 13690830892) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 1004413776705437704) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 7969822193439333613606) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46730922074131) (lf 7600959357463881646096) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550824107) (lf 131955086458956) (lf 12550824107) (lf 12550824107)) (node (lf 8389369885) (lf 1099000916973879352) (lf 8389369885) (lf 8389369885)) (lf 8658067569)) (node (node (lf 14832378013) (lf 138546786959384) (lf 14832378013) (lf 14832378013)) (node (lf 127008023060679) (lf 9150449847353957941294) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860028488) (lf 9003001974662858768392) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3391789))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 59926403964941) (lf 927827290380140572) (lf 59926403964941) (lf 59926403964941)) (node (lf 630801) (lf 1080973869248577608) (lf 630801) (lf 630801)) (node (lf 66528306044981) (lf 93469495066666) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 86321394720901) (lf 927820693310210064) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148056213) (lf 105565196386356) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882121) (lf 1062972117002059788) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980598971) (lf 8117477220718175928376) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 9298086833846011674640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980123829) (lf 131956025983066) (lf 16980123829) (lf 16980123829)) (node (lf 761889) (lf 122609640210514) (lf 761889) (lf 761889)) (lf 3162371)) (node (node (lf 1564833) (lf 1080963973643681816) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 8855355988668131672116) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712109) (lf 990882087370981388) (lf 62129722712109) (lf 62129722712109)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 16174669969) (lf 9298023790048298139676) (lf 16174669969) (lf 16174669969)) (node (lf 133605361377491) (lf 8855419052257054507084) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 990893084097871928) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892722831) (lf 109960827043856) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 131953610063926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 122606687911974) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 9003002015344788996178) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054144109948558278664) (lf 900805692213133336) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564847) (lf 105558753935404) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 7969624018563054534664) (lf 1892515) (lf 1892515)) (lf 3195149)) (node (node (lf 270365) (lf 963880277192015896) (lf 270365) (lf 270365)) (node (lf 129206375243915) (lf 8855364996966898057270) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104127590605) (lf 7969903243938975268876) (lf 139104127590605) (lf 139104127590605)) (lf 3342663))) (node (node (node (lf 900799099506311300) (lf 1335340) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133602945179827) (lf 9298086840443081441308) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133264076821) (lf 1080983764853276756) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 1098989370759610442) (lf 16577781943) (lf 16577781943))) (node (node (lf 720655664502898824) (lf 1134986279256424464) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 117660629778496) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105591)) (node (node (lf 8043618171440365453450) (lf 14362001432) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369609349) (lf 963882476215304236) (lf 15369609349) (lf 15369609349)) (node (lf 7986815079) (lf 990882087102545928) (lf 7986815079) (lf 7986815079)) (lf 3440925)) (node (node (lf 1400995) (lf 1117005965339246616) (lf 1400995) (lf 1400995)) (node (lf 7315496973) (lf 918839882737614912) (lf 7315496973) (lf 7315496973)) (node (lf 16175194287) (lf 990882087907852308) (lf 16175194287) (lf 16175194287)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 105563585773596) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 918844280784126024) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 828753601907589158) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 1080973872671359048) (lf 42333143965709) (lf 42333143965709)) (node (lf 12148170917) (lf 14630469676) (lf 12148170917) (lf 12148170917)) (node (lf 8191327264458147414166) (lf 122604674154504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 8117540261217354580006) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46730922074117) (lf 9298059812248247402512) (lf 46730922074117) (lf 46730922074117)) (node (lf 16845856939) (lf 119860592590926) (lf 16845856939) (lf 16845856939)) (node (lf 121510733389981) (lf 1004423676470984774) (lf 121510733389981) (lf 121510733389981)) (lf 1056889)) (node (node (lf 14832345229) (lf 918833285130780696) (lf 14832345229) (lf 14832345229)) (node (lf 118211393151111) (lf 7084369478396991160372) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 7453151215494289850380) (lf 7181262891) (lf 7181262891)) (lf 3408175))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 7084333436405832597532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 925713) (lf 9150666034429723279432) (lf 925713) (lf 925713)) (node (lf 112434676557187077582389300) (lf 891810593760657458) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 702640716170477700) (lf 1080943082922508304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9002839869819446395028) (lf 12080283700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 1004396185324437524) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 8117540271112959230008) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 1116971880478834704) (lf 5838675991) (lf 5838675991)) (node (lf 138551351525556) (lf 138554572243056) (lf 138551351525556) (lf 138551351525556)) (node (lf 827459) (lf 122610042863704) (lf 827459) (lf 827459)) (lf 3227907)) (node (node (lf 1564827) (lf 1116994970222805016) (lf 1564827) (lf 1564827)) (node (lf 14564270217) (lf 981883680853753908) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 7453232280287582666764) (lf 68726792233005) (lf 68726792233005)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 8043681221830785957916) (lf 16107552912) (lf 16107552912)) (node (lf 133055538446547) (lf 981897974504915022) (lf 133055538446547) (lf 133055538446547)) (node (lf 2023543) (lf 909835987386449990) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 117657408552976) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 122607895871544) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249050845) (lf 9003002018643323879512) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959660571) (lf 1116978477548142616) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253865320480) (lf 1116998268757737516) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1089999768121016482) (lf 6789068426640514777096) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3457297)) (node (node (lf 4362346513) (lf 1135017065582231576) (lf 4362346513) (lf 4362346513)) (node (lf 981897982156300426) (lf 8855301948771138011194) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1135039063399416012) (lf 9002956940865608237068) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3260747))) (node (node (node (lf 1138699) (lf 12215148598) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 1134992876326518812) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1135039055815114836) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 1062964971787092050) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570453523) (lf 810727103401459728) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369947) (lf 1004413779524010034) (lf 8389369947) (lf 8389369947)) (lf 2056439)) (node (node (lf 85837127537679366701088780) (lf 16912449560) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15302459524) (lf 1080977167783411756) (lf 15302459524) (lf 15302459524)) (node (lf 16040911047) (lf 7969822176946659196936) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 125355399856260) (lf 136347495596056) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758980237) (lf 8043708263219759530048) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 6789167512429386874900) (lf 16040911023) (lf 16040911023)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 1135024762163740696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14832738445) (lf 981890277923520576) (lf 14832738445) (lf 14832738445)) (node (lf 13577380161132323242088) (lf 8117396136133673811988) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 13825761358) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 9298275991627431346204) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104419557713788950) (lf 9150666044325327929434) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950812216) (lf 1098997067341004888) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 7600896307069098344464) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780468) (lf 131954818023496) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398229021) (lf 1099000916571226162) (lf 51133398229021) (lf 51133398229021)) (lf 2023647)) (node (node (lf 86322065875085) (lf 112155286667288) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 136347495596076) (lf 47834057990151) (lf 47834057990151)) (node (lf 1108016365720617126) (lf 7748542312855034740744) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 117658213859356) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302231057) (lf 9298077857433082495048) (lf 5302231057) (lf 5302231057)) (node (lf 16846315699) (lf 801734203166572586) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017446539126980612) (lf 702640708586242064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 109962840309806) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 1004403881369075724) (lf 5973401685) (lf 5973401685)) (node (lf 8389615707) (lf 8117540263416377835562) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371454885892) (lf 8855355968876922372112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953542837) (lf 14630469716) (lf 12953542837) (lf 12953542837)) (node (lf 138553297944732) (lf 1004421477716131914) (lf 138553297944732) (lf 138553297944732)) (lf 17249050873)) (node (node (lf 221199) (lf 1080962874132037656) (lf 221199) (lf 221199)) (node (lf 1035945575865442438) (lf 8855301945472603127860) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943819) (lf 765702106002046988) (lf 16040943819) (lf 16040943819)) (lf 3309875))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 7379562406379015110684) (lf 11745419407) (lf 11745419407)) (node (lf 63227623530515) (lf 9150512914241415659596) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104664576181) (lf 97867541577778) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 918820095555379332) (lf 702640712344371216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101717107957927) (lf 138550545711156) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 1004418175557320724) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227619436) (lf 972886378143219782) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642887) (lf 8855419019271705673744) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 1135006070465789996) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 1564815) (lf 981890277923356696) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 864791189650931766) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623227781164) (lf 7305739392490930634764) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 3539327) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 32439284441139) (lf 7896125283639350624284) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076883) (lf 8855419053356566134862) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 1062958374717325382) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957193) (lf 837748699420786704) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558581) (lf 131953878499386) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 122610043355224) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345131228)) (node (node (lf 12550643867) (lf 12214255640) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 963880277192015916) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 765702105733611528) (lf 16443613413) (lf 16443613413)) (lf 3375385)) (node (node (lf 12953329809) (lf 1080976068271767576) (lf 12953329809) (lf 12953329809)) (node (lf 6241755211) (lf 1116994970223018042) (lf 6241755211) (lf 6241755211)) (node (lf 7584211023) (lf 765702106538917908) (lf 7584211023) (lf 7584211023)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 1117024657037197336) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8707809040083765051412) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 12482723884) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 105014367420424) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 129753378816104) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161436819) (lf 9150449830861283524624) (lf 14161436819) (lf 14161436819)) (node (lf 11584834533905444192282) (lf 13690896460) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241820701) (lf 1004421476508172344) (lf 6241820701) (lf 6241820701)) (lf 9445859000902036996286)) (node (node (lf 14832345243) (lf 119852807585816) (lf 14832345243) (lf 14832345243)) (node (lf 118211393167559) (lf 1135043453861691436) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 8117540244724680163336) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3260781) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981793255562) (lf 138548935098396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7583948817) (lf 9150512912042392404040) (lf 7583948817) (lf 7583948817)) (node (lf 66528306159701) (lf 945849391242690602) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720907) (lf 864770297587499024) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 136351119769646) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 1004421473555382284) (lf 5973401673) (lf 5973401673)) (node (lf 16980599027) (lf 8707755016679445807160) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 8043708236831480463376) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980074677) (lf 131955757547606) (lf 16980074677) (lf 16980074677)) (node (lf 1827023) (lf 1099000918181838922) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 1319067) (lf 927841584031383576) (lf 1319067) (lf 1319067)) (node (lf 57730333745223) (lf 8855337974269622157364) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 909817294078165004) (lf 15772246187) (lf 15772246187)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8043645193033766928412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1135019264605585484) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 909828290805055544) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956875) (lf 100065222246416) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 113261912113206) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354006221000) (lf 1062972117538930708) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245805) (lf 8707836091368343273546) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945329673) (lf 10469212184) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 900825483422728236) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 5460866824533992112136) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 2214830105) (lf 918844280247222296) (lf 2214830105) (lf 2214830105)) (node (lf 113813212455051) (lf 7600959378354602573878) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091621) (lf 8707691942095406694412) (lf 139104396091621) (lf 139104396091621)) (lf 3227975))) (node (node (node (lf 110510650499205) (lf 136350381572120) (lf 110510650499205) (lf 110510650499205)) (node (lf 92487031319406406267060242) (lf 927827290783072284) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51132995624981) (lf 981902372551442516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 990902979702521930) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 79170474704912) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 112163071557696) (lf 66524816023607) (lf 66524816023607)) (node (lf 8191345281055680184474) (lf 129757338697836) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007727)) (node (node (lf 12550627467) (lf 13690830872) (lf 12550627467) (lf 12550627467)) (node (lf 15369609417) (lf 1135017065582231596) (lf 15369609417) (lf 15369609417)) (node (lf 16443547813) (lf 909817293809729544) (lf 16443547813) (lf 16443547813)) (lf 3522841)) (node (node (lf 417827) (lf 963883575726948376) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 8043681241621995257920) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194347) (lf 909817294615035924) (lf 16175194347) (lf 16175194347)) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 98966515908636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 9298239982621621616704) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 8707836061681529323540) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 927840490224205876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 13825065004) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 1004418174752014344) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 8117396146029278461990) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29139004497941) (lf 8043681215233716191248) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824091) (lf 136353133035596) (lf 12550824091) (lf 12550824091)) (node (lf 68725718556749) (lf 1004413780866187334) (lf 68725718556749) (lf 68725718556749)) (lf 1056893)) (node (node (lf 10537312397) (lf 864786790262095896) (lf 10537312397) (lf 10537312397)) (node (lf 118210990497927) (lf 9298023799943902789678) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 1062924286098735112) (lf 1925227) (lf 1925227)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 164933992292394) (lf 85767544471580) (lf 164933992292394) (lf 164933992292394)) (node (lf 7583932433) (lf 1117002666804412488) (lf 7583932433) (lf 7583932433)) (node (lf 66528305913909) (lf 1062942981554536490) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112709673787525) (lf 79170474541072) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154597) (lf 109963242962996) (lf 16443154597) (lf 16443154597)) (node (lf 66526426882073) (lf 1099000914021089292) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 8707773031077955321912) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966516703364) (lf 963849490866536464) (lf 98966516703364) (lf 98966516703364)) (node (lf 16980123805) (lf 136354072559706) (lf 16980123805) (lf 16980123805)) (node (lf 1585337443753328672) (lf 1062972121699680338) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3187075)) (node (node (lf 1826977) (lf 1116992771199516696) (lf 1826977) (lf 1826977)) (node (lf 14564270279) (lf 927840484922605620) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 90169349570572) (lf 68727060930637) (lf 68727060930637)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 16174817425) (lf 7527172387765978988572) (lf 16174817425) (lf 16174817425)) (node (lf 120410953375891) (lf 9298140910026889052236) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498612) (lf 101166076461112) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222795) (lf 112159850332176) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 136351656640566) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398278219) (lf 122606956347434) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 9003074072938827055186) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252200188107210772) (lf 927827290380009496) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 963875879145439276) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8117197971152999383048) (lf 1990891) (lf 1990891)) (lf 3244301)) (node (node (lf 2214797329) (lf 981894675969933336) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 9150512902146787754038) (lf 120410416439435) (lf 120410416439435)) (node (lf 9298240007368016167116) (lf 909804097522712588) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162443))) (node (node (node (lf 109960357789828) (lf 548908) (lf 109960357789828) (lf 109960357789828)) (node (lf 102816485367955) (lf 981870486714220572) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610133) (lf 1117012562409111636) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 972892979239518290) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 6715425569931664982032) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 119859653066816) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 1004421475568648234) (lf 1810525) (lf 1810525)) (lf 2105583)) (node (node (lf 1286173) (lf 14630469656) (lf 1286173) (lf 1286173)) (node (lf 15302492360) (lf 1080976068271767596) (lf 15302492360) (lf 15302492360)) (node (lf 7047274567) (lf 90169081135112) (lf 7047274567) (lf 7047274567)) (lf 3473693)) (node (node (lf 1466531) (lf 1135020364117164056) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 8855355995265201438784) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 90169886441492) (lf 16040943823) (lf 16040943823)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 109961632350236) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071978770998018190) (lf 7896125307828606435400) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 891803996690890790) (lf 16443662515) (lf 16443662515))) (node (node (lf 42334217707533) (lf 112155823800355) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170901) (lf 16107044908) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061571222) (lf 1062972116733624328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 8707836071577133973542) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801155093) (lf 7600977371862391160848) (lf 46732801155093) (lf 46732801155093)) (node (lf 16845856923) (lf 131955220676686) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766813) (lf 122608834904134) (lf 139103053766813) (lf 139103053766813)) (lf 8658034753)) (node (node (lf 8117288054694580748428) (lf 927840484519739416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865450695) (lf 819754093865517108) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040960235) (lf 7748299120674179547148) (lf 16040960235) (lf 16040960235)) (lf 3457327))) (node (node (node (lf 1220741) (lf 3178869) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594819598) (lf 6715425576528734748700) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716463577138528272) (lf 9298239987019668127816) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 112434528969722038816768052) (lf 909824992270172210) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7526974222789667537028) (lf 1116971880478343184) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1004400583371014164) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846119099) (lf 972878681561825336) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 1134986279256752144) (lf 5838921751) (lf 5838921751)) (node (lf 1135012671697354908) (lf 138555109113976) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 827427) (lf 1062972122102333528) (lf 827427) (lf 827427)) (lf 3260675)) (node (node (lf 1826971) (lf 900825483422728216) (lf 1826971) (lf 1826971)) (node (lf 118760746303624) (lf 1080962874132299828) (lf 118760746303624) (lf 118760746303624)) (node (lf 110016824881924623630630988) (lf 7969741114352389636108) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 131954281660560) (lf 8855337961075482624028) (lf 131954281660560) (lf 131954281660560)) (node (lf 119861130453138) (lf 1080977167783460942) (lf 119861130453138) (lf 119861130453138)) (node (lf 8121147479) (lf 945864784405479494) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 119856431841296) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 113262180548666) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 122608835395654) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104664527069) (lf 1098997064119681112) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 1134992876326060056) (lf 6107144219) (lf 6107144219)) (node (lf 1581241) (lf 1135012667535654956) (lf 1581241) (lf 1581241)) (node (lf 1876069) (lf 7748299118475156291592) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 270353) (lf 927853678659469336) (lf 270353) (lf 270353)) (node (lf 1053955576194228362) (lf 9150449853951027707962) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1135037413930598604) (lf 972854492306014220) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3293515))) (node (node (node (lf 2885787659) (lf 12483584058) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 8043744272225569259548) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 1135043453861691476) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306077785) (lf 1098993768806121554) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 8855247882485865283600) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 112163608428616) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241869853) (lf 1004418177570586674) (lf 6241869853) (lf 6241869853)) (lf 2056431)) (node (node (lf 10478164982626875818004) (lf 98959536521240) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15302492292) (lf 1117005965339246636) (lf 15302492292) (lf 15302492292)) (node (lf 16040911015) (lf 8707691939896383438856) (lf 16040911015) (lf 16040911015)) (lf 3408159)) (node (node (lf 1026919682161262724) (lf 138546787287064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629963) (lf 8855365002464456196160) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040714415) (lf 7969795161945964691476) (lf 16040714415) (lf 16040714415)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3375457) (lf 548869) (lf 548869)) (node (lf 100617059360903) (lf 1080983764853276696) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906480269) (lf 1080969471202066496) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 8707691946493453205524) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476770955) (lf 1335380) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 11677319212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104419557713690646) (lf 9298276025712291807322) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643749955258445145505848) (lf 120957285761116) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161207443) (lf 7600923328666862616592) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 136352864600136) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605853) (lf 1004413779926663224) (lf 68725718605853) (lf 68725718605853)) (lf 2023615)) (node (node (lf 10537361557) (lf 113254932512792) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821735768226848834) (lf 138546787287084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 7969939270536971042824) (lf 66528037642313) (lf 66528037642313)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 129204361715851) (lf 119857237147676) (lf 129204361715851) (lf 129204361715851)) (node (lf 647241) (lf 927851480038883400) (lf 647241) (lf 647241)) (node (lf 16309182643) (lf 828755800930844714) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136398098442) (lf 9663873040) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416622757) (lf 113261375242286) (lf 12416622757) (lf 12416622757)) (node (lf 48934106603593) (lf 1004411577950584844) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389615675) (lf 8707836078174203740210) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626131) (lf 9298077826646756917264) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953542813) (lf 16107044948) (lf 12953542813) (lf 12953542813)) (node (lf 138553297830044) (lf 1004423676739420234) (lf 138553297830044) (lf 138553297830044)) (lf 17249050865)) (node (node (lf 188431) (lf 1116991671687872536) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 9150449850652492824628) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 801730903021076492) (lf 16040943787) (lf 16040943787)) (lf 3326259))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 7600923335263932383260) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 981896874993287244) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 1062947379601047602) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 8043483056850111528976) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 105565330604086) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 1004421474092253204) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020102025499227619420) (lf 8707836089169320017990) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 9298140877041540218896) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 864791188308672556) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 129757338239080) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 1826959) (lf 1080969471201902616) (lf 1826959) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 8855301946572114755638) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 7453313345080875483148) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))) (node (node (node (lf 9740205143287027277830) (lf 10939924496) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 92487031319406406334308386) (lf 8043699236229295472668) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327403610195) (lf 9298140911126400680014) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 1098987171736354886) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 864770297587662864) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (node (lf 120410684874907) (lf 122610311790684) (lf 120410684874907) (lf 120410684874907)) (lf 1056891)) (node (node (lf 14698127515) (lf 12482723864) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 981894675969933356) (lf 581699) (lf 581699)) (node (lf 1941733) (lf 801730902752641032) (lf 1941733) (lf 1941733)) (lf 3408153)) (node (node (lf 105563922071696) (lf 1117004865827602456) (lf 105563922071696) (lf 105563922071696)) (node (lf 7315497035) (lf 7527172407557188288576) (lf 7315497035) (lf 7315497035)) (node (lf 7584210991) (lf 801730903557947412) (lf 7584210991) (lf 7584210991)) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1135039055815114776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 9298122889031309770816) (lf 5302214727) (lf 5302214727)) (node (lf 7986913395) (lf 9002956945263654748180) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 12885426220) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 122606553464840) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 134151425392744) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 7748434236364146507923) (lf 9298023783451228373008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 117661435084876) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369933) (lf 122607895380024) (lf 8389369933) (lf 8389369933)) (lf 2105473)) (node (node (lf 10805813397) (lf 131948911886360) (lf 10805813397) (lf 10805813397)) (node (lf 127007486189767) (lf 819750795330633774) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 972852293282758664) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 810733698323677212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 630857) (lf 9298086864632337252424) (lf 630857) (lf 630857)) (node (lf 68727597867093) (lf 972870989006962730) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112709673787531) (lf 900799095143333904) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 1004423672578670604) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 9002902921859335503928) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966516703378) (lf 8855364976076177129488) (lf 98966516703378) (lf 98966516703378)) (node (lf 16980074653) (lf 136353804124246) (lf 16980074653) (lf 16980074653)) (node (lf 761945) (lf 1004421478253002834) (lf 761945) (lf 761945)) (lf 17248952513)) (node (node (lf 1319063) (lf 100061195714584) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 918833285667848244) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 945846091097194508) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178809))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 12953444497) (lf 8855301932278463594524) (lf 12953444497) (lf 12953444497)) (node (lf 102158438020455122562727954) (lf 8855401037858544992332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 945857087824085048) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 102264245534736) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669463) (lf 12214501430) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354006221000) (lf 1099000914557960212) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599029) (lf 8117540285406610391122) (lf 16980599029) (lf 16980599029))) (node (node (lf 48932092846101) (lf 85764859985944) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 918839882200645676) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 738667313829609480) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 2214830097) (lf 927851479636181016) (lf 2214830097) (lf 2214830097)) (node (lf 129207314784459) (lf 8855337975369133785142) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507057823949) (lf 9002839847275296391180) (lf 132507057823949) (lf 132507057823949)) (lf 3260743))) (node (node (node (lf 79174032212100) (lf 10940022812) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619602099) (lf 8043708243428550230044) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158293) (lf 1080981565829988436) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 111061681111114) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 1080943082922672144) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 113262583201856) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675162) (lf 134155385208948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093889000144529899582)) (node (node (lf 14698111115) (lf 13825064984) (lf 14698111115) (lf 14698111115)) (node (lf 13758963845) (lf 927853678659469356) (lf 13758963845) (lf 13758963845)) (node (lf 1876133) (lf 945846090828759048) (lf 1876133) (lf 1876133)) (lf 3375389)) (node (node (lf 1351843) (lf 981897974504865816) (lf 1351843) (lf 1351843)) (node (lf 7315628109) (lf 8855337980866691924032) (lf 7315628109) (lf 7315628109)) (node (lf 16175194343) (lf 945846091634065428) (lf 16175194343) (lf 16175194343)) (lf 3277139)))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 9298276011418640646208) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 9002983966861419020308) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 918844280247222307) (lf 1155085) (lf 1155085)) (node (lf 12416622771) (lf 688172) (lf 12416622771) (lf 12416622771)) (node (lf 135804116066455) (lf 1004421473286946824) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284696) (lf 8707691956389057855526) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190542357) (lf 8855337954478412857360) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856947) (lf 138552156323916) (lf 16845856947) (lf 16845856947)) (node (lf 68725718556701) (lf 1004418178912763974) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 121506572181645) (lf 819754091852234776) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007083520135) (lf 963865983540953134) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315742795) (lf 738671712144621580) (lf 7315742795) (lf 7315742795)) (lf 3506477))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 981870486713892892) (lf 1433647) (lf 1433647)) (node (lf 925769) (lf 9150548940839411433544) (lf 925769) (lf 925769)) (node (lf 68727329169461) (lf 1098971778573565994) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479126669) (lf 963849490866044944) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154581) (lf 112162266251316) (lf 16443154581) (lf 16443154581)) (node (lf 5973385289) (lf 122606553563156) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 9002920936257845018680) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 981863889644453904) (lf 1237015) (lf 1237015)) (node (lf 16980025501) (lf 138553095848026) (lf 16980025501) (lf 16980025501)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (lf 3195139)) (node (node (lf 1269911) (lf 927843783054671896) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 8855364995867386429492) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930605) (lf 1062939681409040396) (lf 68727060930605) (lf 68727060930605)) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 12886327440) (lf 7600959364060951412764) (lf 12886327440) (lf 12886327440)) (node (lf 133605092909203) (lf 9150666036628746534988) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980596) (lf 1062950678135930936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706443) (lf 113259361976336) (lf 13892706443) (lf 13892706443)) (node (lf 135801968320663) (lf 138550679928886) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978131) (lf 122607493218354) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050869) (lf 990910672257384536) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252200188107210760) (lf 85767544340504) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441187619047669792) (lf 981890277923356716) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925283) (lf 9002641686692668473352) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 4362346521) (lf 1080973869248479256) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461643) (lf 9150666024534118629430) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 9002920912068589207564) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195211))) (node (node (node (lf 109960827576454) (lf 11678277678) (lf 109960827576454) (lf 109960827576454)) (node (lf 133603213615283) (lf 1080949679992766492) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045589) (lf 1135026961187029076) (lf 64327672045589) (lf 64327672045589)) (node (lf 9150697582724241866934) (lf 990907377749033042) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 7379508356586416799760) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 131954281152576) (lf 66524816023577) (lf 66524816023577)) (node (lf 6241869909) (lf 122606955855914) (lf 6241869909) (lf 6241869909)) (lf 2105567)) (node (node (lf 51129237020685) (lf 16107044888) (lf 51129237020685) (lf 51129237020685)) (node (lf 13691846788) (lf 1135019264605519916) (lf 13691846788) (lf 13691846788)) (node (lf 7047274535) (lf 1062939681140604936) (lf 7047274535) (lf 7047274535)) (lf 3490077)) (node (node (lf 98967120789636) (lf 119852807913496) (lf 98967120789636) (lf 98967120789636)) (node (lf 14832738507) (lf 927847081992372288) (lf 14832738507) (lf 14832738507)) (node (lf 16040943791) (lf 1062939681945911316) (lf 16040943791) (lf 16040943791)) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 112160655638556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 8043699260418551283784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 909818395200405542) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957888517) (lf 113255335444515) (lf 24740957888517) (lf 24740957888517)) (node (lf 16443154611) (lf 16643981356) (lf 16443154611) (lf 16443154611)) (node (lf 9076798002144061472918) (lf 1099000913752653832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 6789203553321033809962) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 46732801187861) (lf 918813494458548240) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 136353267253326) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053652125) (lf 1062972120894373958) (lf 139103053652125) (lf 139103053652125)) (lf 1056881)) (node (node (lf 270363) (lf 98961684070424) (lf 270363) (lf 270363)) (node (lf 963883583378350214) (lf 8855256909476329340980) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846266603) (lf 7969660049559096819724) (lf 16846266603) (lf 16846266603)) (lf 3506479))) (node (node (node (lf 1351813) (lf 3195253) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 8855247889082935050268) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 927853679062138956) (lf 1728595) (lf 1728595)) (node (lf 112434676543674628493180980) (lf 945853789289201714) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 918813498284261508) (lf 1134986279256260624) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772796967) (lf 119858847760436) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426865689) (lf 1004403881905946644) (lf 66526426865689) (lf 66526426865689)) (node (lf 9298289549712696230074) (lf 8707836081472738623544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 8855401004873196158992) (lf 12282159251) (lf 12282159251)) (node (lf 138551351525532) (lf 864786790262095916) (lf 138551351525532) (lf 138551351525532)) (node (lf 876647) (lf 1099000919121363032) (lf 876647) (lf 876647)) (lf 3285391)) (node (node (lf 1237135) (lf 927847081589604376) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1135006070466052148) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 747674510937079820) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 40133852274697) (lf 40133852274697)) (node (lf 131954281660560) (lf 9298059818845317169180) (lf 131954281660560) (lf 131954281660560)) (node (lf 133055269986450) (lf 1117005965339295822) (lf 133055269986450) (lf 133055269986450)) (node (lf 8121147447) (lf 972886382169751622) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 131951059927056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 12482936890) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191309338) (lf 122609103831114) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980549869) (lf 9003074076237361938520) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107389979) (lf 360472) (lf 6107389979) (lf 6107389979)) (node (lf 1581217) (lf 918844280247222316) (lf 1581217) (lf 1581217)) (node (lf 7315726437) (lf 7969660047360073564168) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 532513) (lf 112155823800344) (lf 532513) (lf 532513)) (node (lf 1053962173263995018) (lf 927843783457488954) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1135039063399366860) (lf 8707836057283482812428) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3342667))) (node (node (node (lf 5033271307) (lf 12886237248) (lf 5033271307) (lf 5033271307)) (node (lf 133602945163411) (lf 8855419025868775440412) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426781003847) (lf 9150566962934502342742) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 990910676283916376) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 7084369458605781860368) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 113263120072776) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 1004421476105519154) (lf 68725718605909) (lf 68725718605909)) (lf 2056415)) (node (node (lf 10478164982626875817996) (lf 100059182366744) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 1135020364117164076) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 9002839845076273135624) (lf 16577781959) (lf 16577781959)) (lf 3440927)) (node (node (lf 1026919682161262724) (lf 981902372551442456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793849485) (lf 9150512907644345892928) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 7453313349478921994260) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p33530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a60f98228845b07cc116422b83e608aa275c52909d510662968418882f14b420b441d8a5a107216dc35105b50b7e1a882de85c30d441704323869e0c8a10ac1f1042908460f88210842f07c410b422f83e608ba141c1f505050a1e0fa8286841f07c410744a18a56128224fc52b093d1276295849c85b30d4416c42dd86a20b72145c1f505150a160fa8284851307d4144423183e608c224cc52b0931126e295849a9deb17c477a44f38a5213ca277c52909dd13b629484ec89e314a42784feb8ad23d2a5d0c1f317410ae62b682b883fb07bc0fe4f238a563c8a7a0c1f51e813cae1a88f2a9fd300f47844fe7833204ba7f2c15510161da642487688427160c109477d8efa06aa3b0c8050ec2048a7f1c5510ca11fee40887fa8f5321243d44f0d9e1a09a27f0c241011608b27efcf8110853f762c086989e23159c7884fdb8b8e17342ad4fd982de04d27ebc0590b060e927eac0d901aa008a7e9cf5b1f6d3f4639185349ec310c47b04fc78e4612ec28681171f6e3d6c7e34fcf9f7a182a7e6caeb12d60bac5644fcb8a1a3ea27e4c1ef00623e542a38f049f8f07440ad817c8ffb05bc06681c88343056c7e084410ffa1ffc42e88530ede1fdc0be81a109093f1638d84b90a1a3edc0e98fc3902605f43bcc7c70ef13ea60ef8fa89f83057c35584dd888213727dfc03306f53ef62f785ed0ab53eee0b080229f73202c423c849108d3ede0e9850d0a693ed67da896905da25927dac2f705de2b1a7d9c1d11f51364e2b78d929f631bcc37d86e49f5b189c7d64fa39f4625e27d7c52b0ce20e4c24f4fad821a117a7d5c7271e8a3e442ad4fa98e4614d47a686589f4f16b42ad4f2780723c9a3c8c7bb0f213e961fb837c9f472be41758ad49f4300fc1be4f9f820611827cecf911f293e6e00c806e9f3311a41dd8ce49f2f14ac2654f95809a08527c9c5290a56116a7c8c5810afa1c32134c1ed04d13636081845e9b0f361c6c484691b19361e239846d1b0d3d163938f449f1f15a47824f8d8aea01142c780651f1720943a6c8050e993e2601780749ba30b7c0a18074974f37442078dd6974316b4049822e973717ec2fb855a844307ac03e8220936b26d40a8814d1b3126d66e4814b1b3d269e3c68750932f26d44cb89a717360bdc5d049a785d60bbc5d34997936a269c4cb82ed13313e1e37d86f10d3d3e160f58081044107fe0f781fe83fb15bc01f81fc9f0715b43284f81900a1d820fbc03703ed07fe01b81fe9eff1b8432947638f761d8a7bec6fd0de215a43054d93807e3c126c5cd9308ee11b46c54d939b1211bc6c94f7b8a9e154435f4ef78b063bda380c11f02f9082e38086fd041609327bcc4b90a690d6e38a834503be0d6a7b8c71706b10ae60f782b91ee13dde03e8f369eeb3d64392870c9ee714b429583a48f43212c3d04f71807607f27b7c0d301e53db6086846285830d241604f6b894a12c44ef4ee1868a3b827b4c05301ba0e92109c1f100b2091c1094f67894a12c44fe427f80463bec13f82dc9ecb02241ed4f638a56177c011816103913d8621d842912393d7e3de879990ba1e627aec1b3038a03ca7adc8090ee3214c3b84f598d5e3d5e356855a818b16942ff40c1818200440624f5583e2084a7a9c08907b93bde0f88ef69ea3057426f441b8a5a037420d4f4f81120f7a7a6c7c3101f20444074f4b806e3c127a4c6ab02be0c3a7a3c34f0d763d162f6870c9e8714a41a786bd0e193d06313810d050d3cfe30b855b0cce195279ec579008e0e2a350c0ed00dd1a7635086f30d393cee39386e49e731c9c35886e48feb05543fa885d0ec9170e36183f50b853cde01383f301ca029279ac6c308ee18fa799c02d01da02fa798c599046616fa797c319039120ae422882a9e5b15bc7284f2b8cea051c16e4f298a963c9e202837c9e4b11bc07c81249e4719d40a3849c9e43074c0d585350ef62174403475f90661d7a2e2c03906f104d635884ee825f04d4009812e80f3021c05d407780f2003c03b400787ce001a2e0c5c50a721702095cf1d02553c7e2d6809307b93c7607f80fd03913c363d0884b1079106e2fe841a9de3015c01142a583ea0a947784007800e000c7864f1b8a5a106a3eac78b0fa320143e847c990961f5239ac7350f913c662cc85971c551e36425878c9e2f0aa47874f158f961f5a787c35d06111fbe0f78f0e8e7f1cfc3f74f13800e00042ba83889e23100c1be48218b1e1ce639c88209e1f0acc0fb41fb83de07ea3d1c73f0f451f2e39c87ca83f715bc0fd4f0d8b2e0f12156c1ef055a07da785c7430f1d1e1e42687869e1315ac1be4f0783de07da3eec10102651d0e3a187dc9e0b07bc0fd4f038ade36d23c2c84b0f093c060f781fe9dff040c099475b90721d6a77ec1e1016606722efc141028a008a2edc5df0a92176a77dc143027e008a77cc6b102ce13ba77bc05904293bd629483c9083506a60d481a50d4e0c443648bc98f6621744274659868a0d6a329c6590a96194a4dac9b517920bd417489a8979326d45e482e7139126d617982e505e226d2779c4bb097212945014ef1820218741434c5193ce12c46284eef82c6059c1ef4eed8d0605444f34eeb88762442774c433122d3b9e028805503913b8e01c8ee29dcb3b9477380271b2d3b9e6ac8ee5805200ac6a74ee387f60df2770c1df06b1) (ReplayFast.packedGroup 6 0x1212861c7b510b543062148986a007144c5954c3b9df6008c13882dc94e330ec21b8429185928e621b842714e1280e2148a5c93b3074c0ae84fd200614d24e8c9d113f612dc4ec49d39406274a51bca37171613f451c4a3789f6144c51b4be18d4e1a945f04a038986280a85fc5b70d9542f60a384a092bb13ec4ae4c3783b2055a4e9d0bd186e13144e950bd895e12c44ec4a03898212b450150bb8cba1a12085c4c518a1041e0858107039142e6287851109f22a0a61ac4c3097630d24e8c4c10972274285bc1d70e2e0bc41ac50b58e2e1a94281903aa1670d3c0b281c8a0b3036c2f89058a163059c1e784f09277317c215893aa0d3142c25d8fa8987730ec2138c68929308b42fa9068926324c44a4842b18d124c621d8429126142be2fe80dd083942b60b1901b81ae406a150c2a1208d42ae0c78f1ca15300f409850a78f6a1efa852c5a30459401e0ef9006a1471084219842f1225428601680baa127424c0b58282a13f010c102509d837e0b82849cf4121260a1284dc54b03fd42662d5822ea12f04540e6817ca12b1a9436447678f6a1d9a818d0310305424e31284eea12304fc16c508f84ca3d22845c50b03b2422a846c147093d422e25d90898a6a3fcc36341a9843606a2843c3d102de13c2841c3c9210505e67fe8178a10b05ac0e450838de21bd4840c4f103723c6a83fc77902fd40be0ad86a7205e05fa80ec7690ef53d463528f51203a1b2283ec035017541ee1a387b30e8a0c3c09b826305b941e639c8816a08b41141e347538f961d4a3c7c7410f1d418e3939062a0ef12ec7e850759e3a04c2839c02f1f3a008a838cf9d00dd41be7f98534a0db00cc1bb506b8ed21f041ac50698b5a3c6a833c57f074541961c88418a0c717c4830c5d10c15417e2a485550ca941762b681f8a0b71fe440550598722107282bc7ff1011137e3dd84dea0ab19640bf90538eee1f0a828c0b31ec505860b081630045413e0e482d1049941362b58654a09719b438646218c421c32824c5eb0475411e01d8f00a08b1d0c3c050438e060932188c15b0d4e0c42820c5a3045540fe2b5837aa07b1c5c81dc6590d9240e642087bea06f086c18850358e7220a2819c03906ed214e1ac876b02ad1e3677d82de8cc3198c09e84868bd31a9c0ad83470a261c540e9880710121ecc3b8884106220c3c0be817f0d921b1c429807d0b32184c07b809b0b7e209c3c687a1102a087c13486610bd22062140c6b702d20a0419150318ee61da40aa41a1822e198c0d0502f8d921de63bc8858a05b057c3558310a05701347aa50298ace0dd2813c7170cb140962b481f8a047059c27850218b060e8a80fc1b901e540763dd8856a0370f3404a50198792106a0d2c8350f321ecc0d2823a83531a9c36481a9109e405e3cc823aa02b0f24809c1710d7a13c2808c38d0831403e08b817c90070e3420e8703093d1db60a9876d100540360e8900b8e421962804c5f30c15401e3918658a00b106c12d50039eb605fa3cfc80f0f3d3bd60698ef4a003056c0bf4fff8112030a41dc7c510753ff63b887668ed71dac3e141a5834a0c427fdc15d0d4a13727fcc35d06853fde2f5823c9feb14d43648ff3908220227f8c0b703393fbe3c887829f6b04ec0aa4fab9032201a7d1c08b01263c6a7cec049009607227c6c7410f013de60d5881c9eef17c420e4f71805a02ec7a2c01700dd3cd62f8860a9ba30e3424f486580623c1a431c71510c3144c29a485f9ab211bc6bc47b98f72204a42ec10d0c4e0a22099c00f003204ca429c6c70ac61b22428c1f11f55068628081a084ff0d4413f484d86a23742425c3af1f1921260f88f9c908b1c6c7bc48398ac63cd22e1c5630b851ff629487fc90231abc7a248059f6a3e8a400c3451ee11f1e1198f7684770d2c11d421f83d6087a1c3c367070d0e2e1b3838a85870d24161420583d20812101c1e9040508f61a5823c878b0da41e24239869608e2136c1ed04d909ae0f6826a84cf07b41334359868a0d621abc34506ad11361b5844c87130d9c1c4445186d611423bfc7c70efd1f163e387c48f731f1c3dc476d8f8e1db20d5c81103551dde40887768f772044400476b90221daa006c7bb00191d663dd87588e9f1eec3a747a78f761e9a3a0c8050e811f9e40287e68eaf20143ab4837907220da3cec8390f391e5641c87948ff321243fc484190a621423ffc8530ffd1fce42987f28f6b214c3da479390a61e4a40cc85d10311d1642e87448f6721743d94833906621023f2c8450fc91f6642287d88eab21143aa47e3909a1f8a40ac84b10291cce42587328fd7212c3f546ef90ca1bba42dc85f0ddd207643186ee90372184377481990b61bba2a2c8190a89205e40b8544902b20542a24783903a15123c0c81b0a8906ae3c081aa8eff1e0c0d5477b8efe06aa3a2c77b035500363a2800c8e831d04006473d8e7a003239dc73b00191cde39b800c8e671ccc0064fed807a0df2186c34706190c3e1a3830e86230d1c18843c386d20f0a1e3c369078d113e1b5844e9fc307cc7f04fd98a523f627e8c1df1fa104d629481349f2b07c47ca4fa783e63e9a0fbc1ef03ed3e163918ee08417166c7c240d981b2082a7b6c6271ed93d261a38f489e7b0d9c79e4f2980723ca277cc51d1df10ab601d82ac849b0d4c12641f983de07e220fc52d083d)) (q (ReplayFast.packedGroup 6 0x16b47d3822f045a0c6c18982430c52378c33683a29bc73f84117841d1aaf433c1f0437386e6110a625c72b17e71a5c42fc7030c15110e01f8033007a35621e3c43f09ea2fca1b9c44306e600fc019837110be312c6b686e30f1235942cd8521007e00cc6b6807f08de184407c84d3089e1fb43ec83e9078d312e2d0915c90bf00cc01f8c8f08de0dc4008843f1ae605dc42f8c4b1aae0f7c77c83f114c5355e6b9843f1ada13541f58c47191b1ac42754c4b9ae610fc2cf85a11ada2fce27584d507d6311a42fcd73087e0fc42ee859f0b4235b427584d5188d1e262d185dc8f0f168c2ec45bf847e42922d9c5a107b9110e07c8033007e0dcc2378d7708861fb441583f3007e00cc6bb8d750c0600cc01f8011189235d42b08d770b66182c39587270e5e312c6268bf30cfa1b0c7d445b38be217cc2f683dd1ada1e3c119822d1ac9110e01f80331aee35d43088011001e1134227847b09a60fcc3018c49088616fc30585f10b660f6c6b645bf8db614822d9c5f10bde0e9461f840f1ad5110e2698d77191a323c6b986c309aa31346b68fb110220f7a1c0c5ad07bd0dce019803f1af10dc601c8033007e00f42b5856706e60dc41c0844310bd162e1f986030b7d110e0078011004a110c2c5846f1b71162e0078011004a110c2378e8f1d220fcc1d88afc8887110c6fa445189a2225c395870c888735642a4855d0a8e365c2218df71bf215242ae836b0c2237b41ef83dd09a611441198d571bca378c117822d03d215dc021830b062608dc6f3820301f61e243c287870f46207c40b826b0b6618d42c54451881a18442a38f371fde209c228882e9e6f103440f882508a31cd43f5875722fe37ac1d1847b1e6e11427f7c55d07e60ec430185c10c5e164a44bc4d10cd21322221cdf71bf2184422187c90e86209c1f6859706d6225c3c085771bc61e3c6abc2331bca08fc11648978762225a221c3ed0b2e01fc1b5863f078e10342208443074237ac2ba83af008a0e2c44b91268f1f165c301913287031e3c1c08d591aae365a781c5770086080a6abd1771bed1e4618982888c7f01fc2cb8f02844316647f782208703152c2a4855d0a8e00940098011001e03e46ab861122f635dc6a783810fe21fac3b18791107a18fc14682931ace0a2418583130442359231fcd770c223c9431f883902ea1b042938d7287030dac226844f08f6134c1d183df1ad635b42ba807f0b2e0fb460d889d07023e328bfc575075e01141c451799ce23c562ba83af1e2908862cc82330441427e2bb909e9aaf45e48bd8d56a2fb0ec4301858ca2f70ec458051799d2235e48bbc3f30762306a781c3ed07891e3e6fa8e8f004a004c0078e8d0a9615742a38f0301f20dac6ba9177051a0a4c14a8e451caa0a1c14482c506160c4c7108e3303d2010c2cc823300fa1e3c11051779aea184407c9177089a1fc43f58763107a3c9431f883902ea1b042938e86a2ef11ec1d18e6307e60eac60d4f3780163cda85ec675217945d600e80c2a1b70d3c1a682ab21b545ce15586529eff0aac3498f7ea2e3074482a41ab835620728b7c5650cad1e9e2d085dc8f0709ac3d38782a2db1c741ac516b820604b28b4c6e122c5459e2a491658aaa193a8b1c2b70ca53f7e7ef8124a2c3004c00e80bea2bf005c05f515d8dc617728a8c54b0aaa177288dc4012235170e2cc85c2a23f13541e34f15808a3c52668d11f19a2101c38586f90c1645428adc5750c060ea42c6515980c63e2c2c64f15881e0e22789c14f0245001e20780071e2a3c4a88ac7d91045334666890d71eba44528abc5750b19455678a83c4a2a7003c1bd515186a60d3412c514f8c36117a8a6c2b70261452e30d855aa2931f443c0514785de0bdc5a351458a9e17728a1c5650c9e15542ea51418a8e153c2ec513f8b423d4a86cd0d9155d44f633f8ac2a27715543285139801e00640985137869e0d4c89ac5ad012608c288fccd106a20d4c88f8547042144ce1f385bea263166440a4c5198a2042c4f0512f801e0de2896c351069a2012895c59b0789314623d84af18a144a6007837ca23f447c66851238ac20a4c89147cf8e7e1f3a4a0c941096222f20d5c0cb0355449e3e58736a24b22ac17688aca247184c88751218c2a205288fc35106a60df4007820ea23b0d441a9858300b2085a88dc5a11e9d44662b3837ca22f0edc7df511586a60d3412b5053a0a605f2889c04f07454446040859b078d33466c98cd0a21f19f423a863ca21b15ac793510b880e0df2884c3371461441e30d864ea20b0434313828aa20716842ea510180660de287fc03906f943f62038378a1f715b478250f9869e0d4c8764b4996b60bac5a450f7869e0d4c82050f582463f7c31e50f38c3a0a12878c693060943be1a7834d067543b60438228a1d7159c2018374a1d30ebc2ba80450715439e2b58fbea1cb185407d844ca1c7040c09850e18ad6437e1dd8fbea1bb039445450db8dbe0cea86cc96305d62aca780c0310ada3c0286bc35106a64356026820ea18b12d48624917868e1a9c40c4913922e10ec2148912922f245c2158c2aa1a7115c25046218c4a1882868c6a70d9109e613c810f0c360aea778c1c9020e3bc2867c1710d7a13ba844c7152111433606680cf0045432e33982e0a193198c09e82c2a18f086c188417f8a2605fa862c13b0cba) (ReplayFast.packedGroup 6 0x1b842924409802e02ea0ffc8bf1a7627fc0e3852b036a14a426484091a66277465881ff1a52279468e83b901e6326c07288b9088222d20ffc9ff081234cc4f1895503fe1c2437b852907fa182c4ed8441133527964ff84091a66103c4f1c5290a5a27bc22089ea93bf039420788b293bb07fc2028954881325540ff8409080a32c2204c5291f261554296852b08ba00741f08d2906d2154400c8f731a3a449c665861b1a923eb4680829303da03d42a581ff08121b042928175117e34ec015807f02421d74399804521be326a45fc9dd22ba10244ff89df13ba18ac25186f70e0a22fc34f82e3088244cc1ae89c093bf14a425289f693bb128c37b87050d2e22fa4cdc429140d255620486c103fe14a4290440992aa10240ff89ff0a5614a4291852113ba278c4ef84411a663e4c7d691270c3634046658d4905260cdc4cd49dd8a52148c6a3899d1a520fb40cd8cb0933b14a429683db07b200442a4837c932f108421489e492b3277421889f092ab10240ff84f513fe1c2437b852d12b2332c4cb851f0c16276c1fb8d2913d2255408f84a5133a3ea419989be93d3103c68e89ff094a10a42138d3b076a275a4edc52d13d610a44fc4997881214b44fa87090dee10a43058a0e92b327fc29491271a662564505844113f9256645f81ff0a3e04bc3248958917f27fc29584cb1a763bcc45f4959a24e34cc37b852b0e0a35241548d0f0d32132c69d84670d0227ea204c5290a5a10247928d2912b2282c4fa83c113d1256637181fe917f12bc4fd440983fe1b8c0ff83fd1a5210244ff81c7036a14b44fa840f0856109c68e88bf13b603cc1dc8f671a7507fe0ff8d410a5213ec8c5495786260cea0ffcd410a5207fc8c28a0a83ff265c37f86f719d207fc81086e483ff33a47dc8ccb141235040da81bd0a5215b40ff8cb1033a05dc4ac84f70a52255a8c1c52b0a523db27dcca090dfe1bdc6748fb905721b928c0c101215128264cb82a719d1268e15586e4932f350437b87050a52265c34c918313460cdc8c08a0909fa256a8c0cd0f0dee1c144cb86991a921a047cb8d3a9347265c37f86f723061b946a48d0f1a82268c14a91811995268e294852d1346267427c899b0ba210a44d251839a82461c6a085292319265e6a08529132e460c8c791910fe31fc427e85131415464629585290c9219147c984cb1a6634ec232895793ee13f44ab518f932e460c6a08529066e461c8c6ca0b2317142c4fb518789f6461627b89fca307350429489a309ee267a4cbc99719d126364c684fb1325265e6a08997230a0a342b691872305462630e8656a30f0a342b69046a30b0a3429487f119d215b40ff8cb102ee411c66549979a82265c674828d0a5215b40ff8cb1025e332c0bb895909ee255a4cbc28d13fe0cd44cb864723060ae467449979a1e070c29587050a5a132c4cb8d3b05ba0b7c7d68fd71a6611f468e5183836a06f40ce81ff19d141260659048a3031bfc37b862b0dca3ee46744a058a5614b450289eca2f714ac296917798b210ac49a49218a5614b48bb8921084224aa8bbc52b0a5a10ac2198c40a2bb447c69950c38eaa1d22847c6ab2186423a4ffc52b0a5a27b44c589ff140b10a450049ff940a14b429589ed0a5227fc4f0917722ba0f046588d471a5208cc78f8cf6940b14ac29689ed0a5227fc38486f70c1610ac2d885d1116e281412a84fb1386077c4a0515d8a5a14ac4f6852913fe3c948ae51778a5a14ac4f6852913fe3d948aec9e1078234a2899c1df0e461a9427d880120721b1a893c52b0a52443a88fc61b1f25443e081845ca0771b8c0cc8524a04315a415381f8a03f00c47c74fef8cf23e5a182c35d06093ee62b490469f0315a479bc2b3208d3c96294852d1bc716841ec4a398a521b8c2904a03809e0e7a365c7150d95055e32e813b0e3a0bdc1ac87c10ed21fe44238157090e0ebc343495d89f629d24a0c7170d4a40ea44fc0592041210e285862f108a3ee4342482d9472280c52b47f192ba25623edc72b0d3d1cfe083845e8c7306b480f45c1898a25022b1c561221d15160238202889b01fc1f5911e8887359c1498d588707150c2274123806600fc0918d7886e7103c494422186262e82091c44306e60f8c019803f004a1844237812307f2100c07c8d6d1ae601fc0bb84d5089e1fc43f687590fb2028c21583c28247110c237861101f20dcc019803f00260dac1c185510ae235dc2b18221024611343f6873f0fd61f6441e88391ae60fdc6b685970c7e151420781e91ad6160c6b1412388de184407c836f006600fc012800f08f6048c41e88430f923e0479281771ae60fdc2e0412388f6158c1b78033007e00940078839024635cc3ae83f70f9217066b6863f081a103c1cf8d6a8443158c14682931ace0a2418583131aca07ac110412388f618f40918679096a1f6a1c1c033007e35dc019803f1aea00942b1844306e60dbc1f1837100720044007843f0c060e0c1fb8d730d8618e441685c10466378c6b2463988de184407c88330e7e18e422686790cfa11ec3edc4cd1ae10e0e2b18d6d0b2e227c31f87db0f92209c3c782330706359244fc40d081e0e846b543839ada01fc2b1846f0c2203e41b587a30e7e113423d83a31ad6103c31f87df0e863cdc114841b113e309c00683830f013cde18583131ace0a4c1354de38816))) (q (q (ReplayFast.packedGroup 6 0x7fc66284d5012e071c0da8529078e11fc6608ce9191603cc1d8848088ff14a429683a9081e30a21e3c097038e06d4294852d076a0eec6608c8b01e6283a0ffc07f06d214ac2948f6d197a3e4c22e81ed0aa2152c07a801921be3dcc6458cc1004e103c02287370f9645fa030c411012e071c0da85290a5a07fc893806108fe135c37783b5077603cc1e38d17192a103c072892909ee24b21e3c41103fe018423f84d70dde0f1c23586a88ddf14ac26446a9812e071c0da83b5077634840798c9f0a67103c072892a878f10440ff806109aa11fc26b80970dfe071c0da85290a5a0f1c62d840b0ace437c0798531885624da26bd1270dee1c1434b852f09ad136664a8ce91a2d135e2948d3f1a5e11ac3bf447f83fe104403091271fde11fa240c0e5122911fe295852908fe34fc69b846518d911fe085867d1a5e11ac6584449889219fc33e8d0c889334fc3418d128543103c62d406180c20a8469691271a4611ac6448097038e1bdc29581b50e0a14a4296869709920ed41dd8d15192603cc0728929116a24dc49a841302761aa426c847f0ddd0a86295853109963492030c533224e348c696861102161584235836b089200f404b86ff0dee0fc415087810fa21d3403085670dca34ac20586c3189901866448097038e14ac0da852906f6437c1d383b5192603cc68a802701ca24d4022917f090211fc2098061126e136426b86ee854307b444e8cdf19f60a8420544498a5614b42bb857519e23f5c68a438588920e143994821904220fa63ac52918e9332e026807498db13542578c6c8eff135463a41ff8822349c0ff89ef224e34c408587090dee14ac2948d4307da182c3018c53189e110462441ff9a8a025c20591271a62349c04b81c7036a14b401e856706f60e9c3bf8d3921be0ed407981fe8eff119c67942a18ad20a82208c4110efd32662d185d6882315ac01e837b074e447c2088533199634e46988cf31a72025c0e3852b036a12ec2528cf71a3633a40798c9901ca236a67bc52b0a5a103c4f64cf380fe0da4295852d19e6352468d4cf3812e071c29581b50a5214b47eb8ce919e603cc64c81e9008645ec01380e500c624dc3a384490e65332e88f8ccb0a5e34ba665ccb108ca0ae46724cb189aa14a459245339a4a14c62978d268823025c7f4840b0ad600f41bd911f038e14ac0da852d21c20ed40798ccb1912348c6938c931a2a32c407284d909ae13dc49489350a6214cc208841308fe12047bc4ccb812e071c0da90e101e615ac01e837b076a447c2968ccb1a6207fe64c81ff1a35332e04b81c7036a4384079856b007a0dec1da911f0a5a32c426a8c951a2e039420784f7125132c62948b25012e071c0da90e101e632c436f85290a5a142c2158c66996314a428586df128d1dfe88f8097038e06d40de85291992330c0ce8cc509aa1dfc53a8465198e438464580f301ca231a3bfccc31992447c66284d5012e1bfc294850d078e144c63b86df08151bbe0ec877f0ddd326e23e840f193531c6262852b096231c264dc52b0a5a12ec62c41ff81ca103c49589288217042c2b5911f1a660dac0ff8d411a1e332c01e82b706f604c409783a701ea04040ca8d01196207b46948c9b004e442c69d83b51a3a039402280630e8e1ccc03f807d19ed442e0ff918e9a53042c8708d289a1f343c694c52f1a7507fe085911f1a6607fc29585290a5a1b84292852103320fdc6658d291a1e34ec234814d193633a468e8d4988fa103c62c4d0f821607fc29590e10996326c349814b1a1d351e57882eb159d1bbe20885310ddd33de67b8d288227011c2bc83888217042c1f1811319620fa41f98d291e4a351a085c10b022746146a081131a921c2437f86f70a5a317c6a386e50c161b0c630842918f5317e01c85672215046e7c9854b06f9042e089811b13d234ec38286f70d2e317c69481ff02160fdc8c7c52f1a81042e295810a98bf33a468e81ff0a5614b42078c5f096a31624f4c52b0e770eec264411b9962044c6a486ff038e1bdc0da8c9b023634a44ce80f307ee0fe40728d411a8e1b94361893c8237046c64d8cb10226071c0da80f301ca103c68e89e90e76350438486f7123e10a4201860b127131fe295852908ba3e4c00c85511ee51cee27a84d50e7634ca4f4c52918fe0ed421389148e77350465881b5037a449c665819d02ee231208dcc9b1962044c0e381b50a5a03cc0728928822735240ff852b0a52463c665811b08de11d423b81131a6634ec6a08f6d1f26117426489e91a02152c7948013076a0eec6a381ed1f4a32c468e8c9b1a520d9c022807f081e1cec8c8c7d90c7d463e6a481c70a5606d48938d3308d6119c6a08d3b099246141da83bb196203cc68e8c9b01ca24ac20789551a5124ae29585290a5a24ac220892c99ef277467b477b8ff21dea63fc1ff0dee14ac38285291a761a5c26284b118fd463609d81d909621c548c5cfe50a69461e2a4822ea30b14a4202915d8336148a674c52b0a5a33a28a2c547228944ce2148c729f73101c7f44ce9809e0edc1cf4a0f81ca103c4964a09812e06d40de8529022205dc0ce84d508da29d24ffc40313df159c7f649e98a5614a42378d331e222796009845c8b8708cc2e149e38a5229ec27e8c7693bb14a429689db812616b41f0499b8c3a0a224aac3f7133922fe07288c49173) (ReplayFast.packedGroup 6 0x100c6928a7d1a792816632911f09ae1c2437b852d0a5e28146558d3100c2255422584030a66348c69a8a7d8c16103c3018c5c940b14bc26b8c6508fa29f40888061198632bc66a89551952326c5024a7d89ae11f42958ca10a662c8a532c52b0a52299427c8a7c98cb15ac88f8c6509ae443487f8c890e121bdc295852d080e182c2978d311a4e350c69dc603081e11f46314c65a21a322488f82a109ae14a42968d251a7234bc26a8c5f19aa34f4301840f18c925162148b60917f12bc59146518c3a1942150c4d70e121bdc2968f8f075e01147cc853300520a842d8855f0c16456c301882518ba1d34215806285433e647c7856b21c234ec88f85330222135c0e381b5037a0a840798945081e3d944aa899d033a0fe465988bf1a853d967b28ca8928b14b449480e519450a86294852d1e4e322462f8d431a5625141504f999a76330c67680611f1e34ec2af84d722b6207c39a917f081e328c7c9cc8919bd3e3e8708c8f1a770ae4299803f1a7614b47b9cb1908522c9a7b2c0e511b13d362b285a31a2928862148a2093b31c6c4ec4f1385563c3a49ccc5d085624e21c1c4d50706113245fc177117d3c3629585291f2611742a58f0180260dea51cc4031471333607b86131e1a448a299c5330a9615ac2b78f9319de11bc67045338a66437c7df8d931f3233946708475223e33ba299c4d7038e14ac0da85290a5a33347808f2712aa14cc22e80131e2233540798c8f1946337c6a08cec8a67323c4aa81c7036a328c66f8ce101e614ca780cf0119ce11b46704f01a23e339c23b8cee9c1f11dc2398d3e9a9311cc2368d2e999b33346a2c2b503f9333601f837b09ae0dfc1de8cf119993506072840f0c0624ba26bcd9309ad34ee38486f71f1e182a26bc52b0a5a135a377c3b50ddd34ce8a9839e9a5325cc25289709a3b10e44644d1b856a3c0268ac6df0bad344e0ca907c98e331c44fd403180623c12687c0f908d23c4a680c427163933de1dd8033199518b66c9862c99e70bf42654cf1854e07f2157c2af03f9335638486f70c15065e0cb812e99a714ac29683b50739333637b852b0e0a1a642654cc986ba0c0a316c52b0a5a18b2661cca1057201847dc8ca29983021c1164cbf832a1dfa65ec195025d32ee3a787d29973316c2858c668d43013401686a09963159c01c90fc99430ae465b4c8b80720dea644c5290a5a0fec7b243ed806e283a15cc2b9230a0fb2643c3ed0572065c294852307da101415c4c858b12165c83c4c83903e162215cc3ed00c2328415682b898eb0ed41bd42b9994a27fc659810b0dee1c1415c86990c060ae465a810b0cfe27fc38486f70c16449c655852b0a523214641844118f1170e0f5855f22610fb61f685c298db0bc48358154928b34ac26a8d348b8733242e18ccd128a333c36186ff0dee1b940308ca1006e042c3828c6d09ee283c65f86990cfe31f2636c061194200dc5078ccf02161bdc3828529197e1a6433f8c86941f0a9c783494580c23284490c03721f5170e0308f811fd63282030c061125a170a417c01d002204b23f7c42b16fd170e0308955124225146638cb700c2277465d87ef1992283c66785c3105e15bc86f87570f8e322a507c10b0fde24844a28cc7012e1c240e386f7036a447c66290e10c16322c079883f8c06039441f494580c22554490852f199124863f7806107da255467389210a5e3392490c10b13ba33542cc82330abe162c41787570f8e24823f7c7ef199924fe1ae825e926b0a34097492d87f23c92495c35d04c217441a1492193d2323a41fc52b0a5220fa089c40f022522c60178f9b026122860cc889d855204ba41fc939128a110449f47ef8fde07f467647ef856633b239bc2dd1009018639b80611b2633b20ffc1990a5222e2030c1ff00c20fb466f44478ade411a1f6c03b0fdd01861f685970e6e01840ff912702161c2437b860b088e042c301855f0a5614a42968d9319ba06647eb8ce90a4a334c64786c10aee0ec42de90350b19111e301859706d2157c29585290a5a15d4207863f18c6228463287430f02111c40acd9319c1001e1d480068e6f07fc39b80608eff0d7415483428e6f14a481d46a98b4608ba316c5770aea135e6698fd719b9120654783c783be1c8c1ac8f4d1fa107fe0308cc3078e07fa23fc35d04c1112e29486e10a4110462578588878f0da408583c70e121bdc29585290a5a0fa420783a90822100c666860b0abe165c301863f185622846328c630fae1f243a1836d0e72209c3c08c5d0b1216f430684470c5a19e43608f930c9e383a208c52b0a5a310460c841119160eec66384a5187d104604b81c7036a14b402e80e501e624720ffccc300c2025c08581c7036a33040ff8ce91916104466685670806112c1da8cc701e603941f488b109622482225c52b0a5a44bc1cf44118a5a14ac7eb8cb919d2322c021802718fe33140f4807f06d20f1c2af85970822207c8be44118e66112c40a41ff998214b42958fd7197207a403f836902160f1c2948ce918fe07fc662852114721b846668ccf0abe165c1f68611208907fe645809702161c240e386f7036a14a420180f3199a182c07286031289018604b81b5037a10440308cc9198606740ff43c78a5614b42bb857519723f5c66041ff999e042c37b870503fe331c34b867d08e231d427e8a7883ff)) (q (ReplayFast.packedGroup 6 0x47ee91f82e0931326248fd89908e03056c380518b83b212ec08e850b231548fe0db832290870764421523d8b3a175a91dc1f103ea0b6a91cc5a7198148de0e68535101620243b4877123d747ac0aa51478b3a176264dc5f919352d960a39147217912a638587091e3a04b2253c4a716ca2dac2548b62a28f189c1704fe5970a42f25c4c0350259051624e8499028a0e825a4d14716912e160fa86270ab5262625c91fb1311062e0c580c2970309cc16e44bd8976076408b8fe51f6d12ce1d2805705c1129e25e84b3094e2e1225ecb81097a2e22055c0ab12fa262408f894ea46b177c24f52338c361952918c51909e148be31a8631165523ae284850b16ed23a6475842711d1480e24f9203093148b6045822ca457117c2795229823a288a3bcc77902f9489e09d8852a44b18dc561477da18e056c3be52238c6218bc55d477d8f6a1df2910c421085e2fa2837d06f21a12dbe910842f084e2dba910cb6108422d7a90fc50f03b228fa375c1d9108618bc375908aa43b045c0c0521b862608aa847c65f211d486600e801901bd485e0a382e0a0fb10cc83e5215839a1c4428984c5147f41bc365413d827a1212517d215145e28fa90ac115022e2ef2517c11d14ed02ae90a80ab145d485608a81171685423e1a4908ea41f10ec9075213827204ec568521185fe1a62907c42911d548367ad8534a4171c6c59c4a3d947a045c5ce5209897629e2903c04521d232ee65d80628f170ca419982888a8b1e2c2a252058e2a142c29a520382821182792c01d02c63c92800c1d3200131a627884eb02d6117a62bcc690842315a0bcc139022a05e2900c76b1a4d47fe32e848682f307340bc81549f7702142a680b31f7531be2588c6ea33301148cc9156a3fb3c740a4431f863e07225c3cb870a1e2dc28fdc4bb098a2e1280ed01d02a947e608481c8a3ef05c40b48460a3eb051c16f4071803201c22a2c5790a8947ce26291a6a3e3042461a507f82ba41fc84a51ef88422c4a0c0c181033e060a8f6c15b1f8947ae0d1817ca3d3472c02c85fd1f41479e5db842b11f92f5e189833e91eb066c1a148ab97ae23d445482e9115523d617782f511e92f5e4808ac305ce22f2506ca0d15862e7c17789a4941b283417a82e9136528365eb82e71419479646f842911ad478e2148aeea3c30cac06151df80aa08528eec97715ee0bac5694791853e1e428edc47b0291214e0eb8852a3b3101406147d1810a1f428ebc85d05c147564bb8b39096a2cb28e9c97709762c9a8e8c2a710c946ee28983c698f346ec50684bb18f12ff65fa842117f9473e4e484bb181147360b88322a39701647aa51c9884e2ff28e3cd011609471615591c38d260c228e0c5b70b722c5a497cd7107623a02221c4431af124964978421124946fe2158bfca37b0f1c60351bb898a12e44fc51b98cbe210a8dbc17102ce0d0261ac3150511274661a89d085831da43d48847058205541498684a36b1d1c03151b38992118425051b1845a46be008801700e946b6026804b05c110260078408a3570bc4547498b895e262a8d4c2f51511469e4c884b117111f460c480ba8f171e2c3e88f3ca34b02140c480c2a3472dac17b8b4c92ff0bb44bf51a1863208ba8cfc2ef1515467626089828feb1fd4243519b95162a7c177895ea3333e2c031519796862e1c3188b84a063007405d4a35839a40c2055c11d1469029e4af84b11531000e0558003014d46562158b7aa3270ffc7a9518f88522d42124c2490bfd45f604380bea2f718dc31a8b8ca2b704141435153953a2c4c2dd8b3aa263013c1d0426981ee09a2891c0170459137e38b84de8e7f447c39f50798cda41e20abc4b302ad210e38888428b17157c2c550bf8e2642fa0bfc1d302fd422e38a908a9093435c4244cc383a6330a850c0ed214134562b28d14999b0a4c666510b8abe456a3c7c55f0f1d44261999108986b131461a4ffb8a023fea10fc233043d434e33690d2a163146c85850fd83a2409a643c111190d3be60698f76912b14a477c4893912a109c44950b5867642361a181650645421601c83fb1ffd41f62158b0a843f01f42cc821ea0f315642ef8023072a127a83bc4f720ed3fae33a908c908712e442142c18cbe0b02489cfeb122541ae0b384eea0ab0a546bc50478e061bf43148fbca06b1ad481a504580ae0e7a81dc1b7035e067281ac16708a6146c2774fef8b4a0f827f5c439086e109c4974fb98a3611827d0c57b07413e6602981c8923b10bc21c842712393e3e21c8437085e24927b2c4b7098627aa792c1310339350e0f080cf039134e631082889a6314b406981c89a4f075c0aa4cc389fa14d2435c86b0ab5228e25888a2995f12ec2868e10993717d42ad4c6583a61c8c82a4a7d8c3a193a532c087045d298639286968a0714a484244df8a061a9484a90b510ae067c26f4a0983c202dc7b74a0583a605f24f2c1d120010fd61f3840f18850fae2b78fa0870b0eec78642698c2609a2150c29319ad046e295852913ca046a054c4d706ce06d40de85290a5a0a8488f8c65140a32b46978061005604442998a7d033a34e40bb8a0914ca0fac69289dd07b63c9467a807b1a7a07ac11983f50152299c53083850ea10fae26a83eb14cd28260308d3902ee1c2437b852d141229b469283f90c1610a453b4a7d8e121bdc29689550896) (q (ReplayFast.packedGroup 6 0x11dc7b942039dca080a29dca9d08522a52101c63b0a7a14ec29b92dd00c61d1c3c287330406368c03e8e188c774b74031874b0e9220cc3aa863b1b7237e47458e37232701f40bb80a2a2eb4aec5cd4f8b9cee37cc2378e8a97072e0c2148b789ed74aa424a92ab233a1c0c1278307161f0a5c1704a358962318a4f2cf6b161d191643484b111111256322919301d203bc12a8039092a193432492bf06fa02dc95e44959b264764385870900721bf437a86e5080a46940e48a35254a04dc19b917524e613d41969085258617c41d3809701c212541de84a31e5249b44f2845f1f1635a496f92d09f173e2c96492d192da2c5417b8aec892b17c437e8494946b04dc19b86f50dfa1b94202917524e64b0c3818a3525a2298251ac6fd0dea0aa417183370dca10148ba927309ea42148ec8d93258617c41d3809701c21c0c95a928d077a128c794845f259228d496fcd77259f0f9c6b652c9946a3e2e96e8f8b1bee0f9c6f64f8b80524b240318f8b259d4b7602180451c394b3e1f38e6f2216396a964ce65259e39c42078b18946b287c5868a3512d9476601c85f30dfa1bd40f892d7257e005c19b91d90dc9464e3038645a3260cdc19992c90c8a192496cd2bd25b14b2696491930dfa1bd479386e4a5b73ecc5478fcb14214b665cd8258a5af15f47aa52d58bfa0962969c57d048e3d52964d193080e451a8c9c64d0a924b0c38586fd0e121bd42b38333066e1b9407480ef255609642fe919306da00e493991a503924b241de84958a464a3424a84f2a59300e4961836d07d60cdc3858709234a07248ba9273258612a496492a525a3131c17e8148a593193419683330a962fd44f292c8a59f39ec2378e9097eb0c1c5fa4fb394463ecc57849e58e064ad415d91f513c94b362148bf6a5970b7c40252c9a592132a8bac01322e930ce6198429184d4b2617e92a4a58f0b8418352c5937a12ec5f552c3a06602d462f92c30c9a0dea961c6fd0dea101437252c18bfa4aa295fc64d257d214638586fd0e121c0c42852bf8c8a3ef295ec887111e12e495dc88710fe3f2c43752b99f522a3a95bcfa915ed4ad61838297242d4ace2fa8f4f1b1d4ac6582842915fd30ae2108c2aa55f13042618978a55b19245304c23983612e461152ab848e4aa61998258946b045c51a49ad85da26b2950d2a10466180c71952a18c0636d2937c5a724dd4a5637a87032541494e21489eb98b212c44f552379be2052c72851ed83ea4a520a2cfa1028a00642304e99808a010c74c490d8c4e2432609c29d246d2fd64f282ba93471bf437a89a297872fd4218843717cd2d2627e8c46949f304c52791ec93230bbc5e1497f969225fc4c84dcd9b9a0fa475a4a699892143453451cf82b649424e0d1cf098a27028e4c10708b9468e00a801f01850516381857b028a4a125fed1a313052fbe08b8152949f271c5fe8a4e940b057427e8a0497d347245f48beea39310dc8e452378dfa1c0c9295209885230624d5c2ed05ee26aa4add20912b52f3e08b9236979b2f3c2148bcca54f075c0a94239843608e28f6ca4f17b647b46034be988522fa27e1cfc30a69270625c89c0995f045c6574bf597ea10bc5f74837906e1812952c6f50e064a8e3248698a543192434d4b6b9322130c5b5529f8792106241dc7210c0a20ec8055293815e02d477d5269a4d23b5a8cec1af037e03ca241c65d0905315e262919c8ef31a9c0ad877897cb1bf40b4929306451de63bc86c893cb4a4c14549bb83ae07444ad418393ca060c4dd811717c931166228c56a52f128c94b50898c5e12e42859088a53b13cc290529b90ba42f2102c0470409403e28b900e90c31c44262886090030bd426292428623200418852999f5e156a94bd23513a54a569498022a24b06440f34fe58bea0e347f2490d821a1182480d0a3123a244247fc901224a0bdc17788fe9203243445e82eb1201290e2138932947b290c51e5257886e495a61ac70b0e121c0c17081c9252630d2837c51320dd4a4e3858709020a47e2948c72106b14a3e2688f2ca51b15ec1d24ec58c3a0a1a6c7c0d30831311621884291889016e067805a9b03363c1d883a91b01363e6c783ab1d894a2e0ef81d303b22542944c4fd0a1a30c2943cfeb13a548de38f9236a50b15ec1ce4bfd822e301a5f8cbfd085210c45f852818b4a0f7283ec0850106072246bd07d2502235a941c03901753cbe385870924be48b479752818842235293fc42711ad49f60848315050549ee2d3822ca4f314445865277811e072293ac0210ab21182939c00f002e030a140c02105023ef2910d22117e2109c5f35271828e2e14170526f865a08aa936c03501860074096526b95de108457652698cfe3b6a933c2f7098a14441e35265822e145c38a84bb246d498e353908a897f0bdc25f47458e8a1d92400cbc921a112fe25f8800a41b005c1d0417f8a2648340bf526183ba46e292fc5a7045549763fd87c2a4b7012c0a44a43822a04745215259822e2aea92bc429139d495625e81a324a1494e3228628a4a3045c7e242c18272197c160518b8e2a462a927c43911d1493600d83a0a49707441ac52498a160f1a3a2c15d0e8947ae2a885550bfd200608b81d70a2e20043e087c30ed21ddc8f5524785e22b0a922c2dd05b6050c7aa52438e2a04542899236a4831bf4381923f84fa) (ReplayFast.packedGroup 6 0xfe404a84a923da0aea436c70324760b6c139855a8a8b1c0c402923b05b609cc5cd44cd8bfa06840e583330e060b7c4028e51076e127c961420383960ccc12c85fd046e4aac0d086e3066e0ee41d38703099611ec8fa880504063a542a28eaa83971c0c0e584cd255920ce009801900e913360d0886d1ed646bc7ff89a3106617bc2f891310e06132401980750bbe00648d941cb892a20cc2f98fff24de268c27a82a710da06845fe82550be20b8c38184cd03964ad409b89d3167d21b64198b931ffe268c27a85f324de0a9c0d08bfd04aa17c41718703092a4ab40e592b5026e4aa459f486b90d6228c436486b898a12bc43541839de64a2c4e083570f861ddc45f895b0142060a59fc32d17ba47a41e3910916962cfc5a8871b068e3c828f4c3c716b53ffe3038833a58220ca266c333099920ce15581a11ffe3a647ff81a1006620cc19989a30e0601d400c804d0096072c53091b380660ddc7df85190a9646ca7ffd2c123d10ffe1ff8ffea4d74aa45ee51e98e062e4c0d092ad255620cc4d182a705c60cdc1968333256a03b48f78a4f8e064ab427a92c317ba293a2d2c5a507b1473e1198e32949f0f1c8c78a4ea38f2c142188afc9f8f49c47914c43886e10bc2138c4290670ccc4194f6b802a006c03a4833a5aa20ca44dc42911353a660278fa0906720cc1998e98980f301c25d89c69d333a6438186df1ed649b27d9ca4909fa30127b5c1a1066e0a5c955806d0b3a1c0c17e82e1036e06fc07691ef0ace17641fc8095257a3bea254c02f09513a660d08b931c5f159c7df4bfd809a4b5a5c9c3bb0341291e7b584311d31125607681a0840745d42868f728343068424a8203233a291c12a8703255a181c2f985ef0bda2e4c5fe82df100a364c4e88e5097fb1c0c95681f123d228047f5832d170249144e9925f0ab60a6c6c08f2d17fa2f767178e829727080c24a81a11b2617bc2f983bd2396467452382550e064ab430383370e060b7c40285f3065a2f7492f8989161f471c72b4a478406095438181a1092a080c9568307161e181c15482a70be649bc4d182e30be217bc38587090bc2467431c81cb065a08048f492d71fd6350c4e98d81251613d45238fa917262faa587c7030342125410192ad0be617bc8ce83bd04aa472c0e5cb0f060d06860e581a11ab5072e19981a10946080c2f88607134613d40e58fc718df109c57741cb89ea3ea20d0c337040612540d08255233a181c25181cb17bb2f7427a832d254a20149654bdda54a1bf437a86e517b34af495f41cb8dfa1c0c952860709461bd41968b8105be214432686e509ea473c7d48a1a8343080c12a8607094617c417189a309ea0cb40e58307098e0cdc637879f0a323ea45638fb312d22b6457981a115e91e7e7d4926a8397125410186390be6181c937832d134613d415382e304aa1c2c384919d094617c42f082fd161e080496b80cf1a860aa407981cb148e3ea45c98b5318122f645c88bf70e36086c06585350f3e08ea5c9d2d913922f745ad8b93022e086c6f252d9908a1c6c40392550f3226fc4ca80cb0479291e7d48a51148e292451d80cb047a1e7c4224b0f8e062c3a965cc6f239f3ecc7d4896915b2473c57c4c6f878e286a571c15d02b62b8a500c57d042127e663789f9094a2802637c4bb18dd3c860ad80cb1e414b265758b0705da2b2295bcaeb160e0bdc4b552a99de648264b884c5165109262be8248a38f389c1198da89f8f3ea45754945928a2da2101c33304064aa24d5c96d15da0bac56542039b26080a3e3cb1513562bb210fca8f12be0bdc54f420384061f1c19984950e064aac12c91ef065a08dc06880f303c2471c7e3821f1e053f1e547895f14222a347e38a96843f389c10f8da88407364c10151ef84860962101c7c704064aac72b8703092a0ccc8e3d2a5238d1f1e38187c724113c0e7818d4e9c5f38bc1198db09ed747bc58e4f038466359274cc4291615269e1f983e71ba51f1e24a92ab040603847b5830104b2090c74c421f8f8e269c10f4e99854e0cdc18084a3134613d496d92b725420a9c1548ee5046e0e9c6bb83b51d32018c3a387851d1a3c0c71152bb9af60ec475e52a984b217f4419c833256148269568f6aa38f46749654d8796722bdc17b89769ab74a94268420384060ccc12c85fd1066080c19982590bfa4ac2609d25713ad133638192b50999055e0eb8156906710dc8e34279a4123082101c6df0b3a159c2ec83f906de20cc6c984952556080c31c919d0dea038438183370666096411b85fb0bfa0344121809525521a6c16f92d9100a304c15d8279170a356c6c38f7298270cdc8b58c1284f315641d38ee504f241e4011804100c61d1c3c292bb25873bcc7b952bb9d263c0c75e52a9892a0ccc9558203233a1c0c14b82e124db2984183512b810244aa7ecc46908e63b4a705c47508e2119c70545b39fb216ca8ecc1470995080e36f8202a2eb2884514514789ee289a101c3331b261c0c24a92ab233a080c16f80e1254a0e9c265880508f636a46b48e55004e481c1da8e4a84070a9c1014833880614f62b39146840712547b583010cf24aac360828d0dc60aa42b3859d0bb20f8c12c80d101e6078412185fd046e18e48ce84a3074e03841da836f07f2016c04a91750c1a156401180f5040614f231dc0471f1914f66bc8d591ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x115e24e84570ab54cf672a867d1cb10f5e1eb8f1aa67710ac4f853398be24a321b8c37706e20dd299bc0d325cd4cd654888c900be257a90bc675242d4cce1c692e4a6631aec191530fa61e3f5a94dc0930b5a08b289ad1f508c141fe2b58656a09f0a348274ce38a0e41fa15ad29b1e55071611480d7226907062a485550cad06ce0d981fd19c506ce67181c1038a1be40d981bb06a21c1c1a682b5054e342c34d8804a65f1d0c8f7504b8a56412a8b8c0a122e143d630880f921e94cb61228f54932f0c54145495981a6200c1c6919d07f6363a081c02f02051fce4cb895888f314d423c87f310114cae38b815d0a0e45c2994c66f05be0b841398308854332dc1508ceea64308a4115801d26414c9e1c68d8ea64b151c2a88656a2470844107854f224549de114808b24ed4c8e17f866b0d3d4c862a7855505124912911d22315894c7e55b82f516294c7648690bca6370eec83653198e062ff416f53178b420f7a342c1d70d0947f68fe81c8a62b155c2a685dc92ff25fc5475313962a161c58949a7934e377c1f48ecca623093412c4f2183e63c82987cf231ded4c367f585450f0547e61a8813f23f24c2e33582dca61309c416c5307807e15bc1bc497f86aa25fa673cd9319cd4c160f5807d0e6542c601f90b08c7707a431d52a1802e4a8251fc715147d440e2b39102817b0fec01c80bc945f28bc4bb53038e5e182a3ffc66909311fde3ff87f68e8b1d140aa530186a617ec386416f856e04ba0b5c16f02d54bfe42c86c4a5fb3cac4868f22a5db105c9768f1a8bab15942ea52fb8c32186c835485990b21f1432c4dd18cd2131c6e852f98ad6193a97bc56b19354bd62a685590c9d4bce14f8f2aa5e315ac1ba52d98aca4b62977d1ef0c36185c0e0849c9a4f1bd43798d26a5bb4b741be416b82d6008a976c1b9082a13ca975c1e11edd4ba627986b98d6a1ae42ad52e78be23c6a972c0d308394b8e01e837aa5c30ccc12b52df802a008409652dd80660ef296dc03306f94b662d0855aa5ab1f943e647e38c0e1c323ebc7e30fad4b2e2f892c18e56182a95ec72b0cd21a5a799c0891e654a5e0279296a557006409652a5877601da641c735190501ce01983b700e54a86008806ea533022405f47e98032117a3a7c08301123c6a031c0630e9e1fa294bc3b700e94a5620380c08207040c01150a386da4a627d1c02700c530662f88fa32149240648090a30856306289ad25f226a3c6a942c6410c8e326a938c3510cd61c321c0c0930701493602c924ca4df19a434c4ee79dce085a936c8cb00be258a926c583074148be338849ea1330c6c84c52258c420a128ffc62f244947d6311861f0e1947ce336870d0c4612825e4cbc90d8d47be30c86170e1947a635983229fef049c0948fd49a1b032c7fb4d0b9a1a342c0e451cb8cce19942ad50c58e563f6c33286410d311a1e32e84b50d0d349e1c68dd1037e10723b5cc370ed63e12342c13b0cba1c741ac87c10ed21fe44238d27218a11bc34251b3827612d48ff4ed381ba17f4769841a8d5b1ac435686fb098e2984323920307263d627c4c7250dc93bbe1c690ae88b31c9c2f8906101a6472c77c91b3009e11642f88f1b0e4e182c2e38eef1f12475e0f086e30339472e07691b388b2034c0f080f30be21c9c658860a88b317c439384590c1541663208a6088b317c40f085cd0b8e3be41c7905901a63c6c8d9855b076e03cc05680b32236008c22c8894a36717c477c85d101a63c6c2e3838d003e0f7c44a85590042117a8d3c7270c1501a6334849e80cf01a40008066a2cb0e7494291478afe1c32827d22f209d442620590d38ace0dea858c56f06f5413e5618b290c6e2cf27ffc58715813c860f8824c9da72e841264d5ba0860b8263cc54706f5076e0ed865889ff18dc27f84411da52fd62b291650bad014e029841697b3186c22d4b938aa649325c0c5470a9e175a029c3a300a63c6a039c04f00e52d960e7809920fd2cfe01e837694ff167c2eb4a4f8dfa1bc43054781828e3fac791854523ad1d0e054810a888b0dac1e287df0e8600342228780949b143427b8a4c9383143427b8a7e934714348a347538ea6000a124c5a70491256e3378b80917f19d45b247838cea47d22a2c583239513360a090d2892b1ae485841cb83da1e0a0d0c353209d060e0e58495252a060c19981a10e0646bc7b5803300ea0134027884d100a4a5c7968fbe895317f42f88258892b060c0e58d5a84071b7c15d418383420edc37a8b930406072c952806b06661bf43818d93092a060c402923b065a3fac96984cd0be64afc92f84a8899b364c37e86f504b247bc2a2864d09530cdc37284f525522f7496d4183892a364c0d081cb254a0edc5c9820300da01ac19980eb01e24b4c0c1836d099a17b42f78e51066e12a45ec870305762e1424c92a8899b47bc7288989099a31e20c1cd93076e4a9445f818312b521b61f983e71b8d060e2f785ed0dfa1bd4381923b065a3fac43692bf1e5a0cdc372898918a213d40c148bf9b260edc952825923de22fc4adc95b06f9262e8d391f31315256e2a5864d066e0cb42548bf4917f17f42fd85f70dfa1bd41968feb10da193419b8a4f0dc9228e38d8534899b4a8472b42038c0e072c95286df040612540d0901f00da01ac0e58333066e14f495580eb01e209648f784cd036e) (ReplayFast.packedGroup 6 0x4c2624c1d718d92e2e28584f71715251e296894709ee13ec630842b1279251e294852d126e10ac65c4937926e142c4a34bd98a5214b48998c5a9623337c26a8ce0933b14a44ce8b10969314ac294912723062f641504b11961a13dc5884a6b98a613dc6244a67969229ac27d8a66969313f42898c5494c7298c2868b4894c7299c27b8a629a5715542a585d8933b26741f28d2b07e2317c65444d78086011426b515f801e457a695c3ef07ca34aa979c2ab25e504f6331813c8fc718243f153bf8b92173c2ad53bb8a52060c32487250d621b9438693b78b96174c8e5539786620962995c02d20e14b8632586430ab548269048b29097625e287ac255100921f62a28fea90f330b426289ce90cf0a540a590f4847708ec37690368efb219c3be889090cf4edc43c8877046e4b823bec86910ee4edc43c82370efa21bc19882568efb219c0ea93c110e621dc06493b710f20d2c04c932b064a1df443e532b82ea1b0443f833f26564e5c44553b7a76e0b8c0fa81f110d20bd4173888f270621ea9dbd3eb10ee4eec1ae832710e64edc9df53eb803e005405d8877046e07bc433887310de095c04c835d1b514fa671282331c8d4f9e1198e9098db04ec63653bf83de07cc713522782ba4efa25ac4b5244d3fc628d81671fe13e6602b8f9896cb141c5b253e582c206727f8c1e11fe14f8e7d48af29f1b01147c653e181b6008a9efc545083649329eec3fb1ea6152477153db811200e41fd80bf210a159c2d085dd08b217628a4d14907114f6615a924d0f05480638186f50d3112ae08e82f1095604ec90083568b2702bc0794591807a438a29bc5930a6e16428a3c57b228d1fde3fb8ff28d9740e436553d78042005409853d5896a1daa9e9c3c927853eae9a492c0913719747d588609133226c44c53d18a9a155c19982550bad4f3e27e8c64a79b03dc30981caa79321dc11b81f503e2154c0f993c8a797060c83053c985b249140db86fb06454f1e90b8306a78b19a426387daa70b06ec9c2538b89960ef2837c1d320dd05fe0e9817ea65f074c9c54f498e5a3d22977ccd1265d247629592ee9203247448053a584863cba13fc55904fd4c260b493a490bb0bf442e49978212265a918c6b1246102f604480bca20704fc984505987f2440a2fac66520b10f5e2fa83d69fab08dc43b8fd4a0df1c5483742c185d20b0290fc715243d05e61738178a5674acc972500f839a403a797c5a71e5d3f962fc8fe4a49f0e9c92752558e364952903c3af240d1cfe30d873e84ff19bc13f4fd988ea3f62430c1cd10c14f0e0698f1aa78307d40f88139027621ec90b8888847b401c7af823ca77f141c84b53bd8fb244aa9ddc877046e095a9dcc4bb078d07460e8903ca76f086c43e53b5a42e132a435c55903ea15342ab81f10aa6485c9da82fd10d54ed60fa81f1242e15642a685570aa64e0c43553b39bee0a3c723487790ee3f067e093b30856219a7e0cfc104a62214214888ca7673f0444253b1897248128f4d1e9067141863939060a75f060c19c53ad83ea07cc0d681b106461bf47904fc181ba17f479047f78fee3f029d5c7130b6e1b12868c71321a14e5e0b89396a75317dc12653a7a71e1a743358302834b086c2f381a50c094e9613d8322a74718e40598160a7431cac7e7539f847e09629cec6890d1e1c329cdc43b11f54e6638186f50d2d18ee33385848af315e431d539783ea07cc35e8322a72b13cc27686b10a4d349e6938f34a727288c57891bb16554e46725840f1c994e3e3958696a71b19ac3ed4ff38cc63fca9c5c50d0e014e262078e6ea5471c9495153879e0635da8b8c66b05bd425638a85348e8b045c3a241ab869606aa421c65f108514160ae850522e1210e1778842a0a71a9c0ef90889fe7110409e4fd18e2a3f447f9909482fb13f40be45eb8e36330a0d5c5eb0355076e82981da8d8f1a9438b86c6a70b06f438653838cd60b6a0bfc71502fd4e0627d918c840b15e4102505786aa09827fdc51303a61c542528ffb20ae14d29bfc4c9112e12829bec2cd042943462db90d0a6f73a2c72182911ca54de62f8841690bb09bc98541359336217408481349e930bfc335835105ba0b6c0e1814325a61c320bec15b03a61c6c2578cc31016201c40488470f661dc47a4817d051e0a4c85d5377898e4af259fd033167e06727dccfb903394dd6325869ca6e746ec50e5371943e46ec58b536f84de0c2253ac4f90a22142453a536d8afe19a4889536b8a1e14245954e998be23a629b4c8870a12220a9b3c2f105ce2b1a8a5c39322964d022cec59d0b3e1c329b2c50b162d4d8e8dd88c0a6c30bd45594fc78cea3f1a9acc63709764d629afc61b0cad4d7621d88c6a6b712e455d53598a1628fa18fc2d1063d482625c9208a6af2c9c4bb8caf14514d56392869ea6a72f1c4bb53518e2a144c188534f92be2a3c5088a9f154213148dd519588364c3a477d19511dd44ee2a4913a963b10ac58e4ba5a42e26ce0868f22934b26cc4d282eb05ce2e929a6c61b08c14d2e045808d0b5d4d2638186f50d3d0f5e06b83d6a68f1904323855aa68b3a0433f8e84a6471cb49914bc796720bd456049a5934a0b944e34b9f92da131458a49b3973e26cc1788bc6a68715fc33483a4a68319a424e513f880244fa99fc0d3019a0f7222bc3930282115a135c61304d5)) (q (ReplayFast.packedGroup 6 0xfa08dc11b0dee018438281990d2e1c24305810b0a5a04843018d4b0cfa3112090c11b0dee018438281990d2e1c24305852b23a9046e0cc803f021618b438486f70c1633a403085290a5a046c69f8d191a5e34f41b386110c060fd469289dd19120f6467a8cad0b2a08cc0904199a63600fa0b7c02d01da3d1405f41218b86209c2c540a98a5614b44f540618172339c88f803f0a5a43846748033221a15ac2258f1106f63e941f183a702161d0c66a862d03d202a4030802b02de048468c8d3d1a4a011c2cb855f0c0601fc207844518b905be01f805d09b2348c69a8113081e46443e64121807e02e46738ce900663c440858cd50a56048445e8d1e824300fc05c8ce7223e4384674910d00663c442b58fa502160dec66a80a900c211a407c836b00561d0c0f483a7033214ac296892d008e11f43e787d3001a31645dc88c70ec601fc14c8d0f1a0d02a6295852d195a32cc6548cab1a76329a01fc12105c600fc37b852b0e0a05bc0548ce482df00fc64781210172339c0e381b50a5a05bc0a586ef230a255466e8ca301e6277c66f416f807e32dc01f80b919ce044403091851945048601f80b919ce1c240e386f7036a14b4090816f191e328c37789550216337466f82b919da03cc3058d40857302e451c8ce68243048401f8ce482df02e48c28ce68243048401f8c8e824304840b787ea832f0d74183416f832e05bc37b870505723284158869685730ae40a68970857305bc01f8cef223e0ac467084691941065e37b87050c561a5a0b7c03f0dee1c1434b911f19c2065c0a684690332267a090c03f19b502a634f92a880cb10ac577403f807e24d42958065190e132c9548cc702de34fc64b802902161584224884b13f634642378c7f1a5d019601f89350dee1c1434c403f821624d405c8ce7223e1c240e386f7036a00fc0328d09089644342018ca501e6182c41f8d1080cb06d415c874b015200fc26b80290172339c88f8199038e052c03287470f0a427c15f812119fa44341518cab01e64372090c12105711d2e1d390b0824303e40a584d70052066405c8ce70a5201943a5875f024205d445c403f815207a431680b919ce447c0cc81c7036a325401f910d12aa42c41b58f1119aa324c07983a7193a157c301859712421634151881f2242324249ac3ed20421c240e386f7036a182c079847e8dff00fc78843738aa219520ffc07b045906660cc828d204a06640ff828d0e12071c37b81b50c1611fc0fb91d101e5066614680b919ce3f9c49a81990dfe278c6778cb702160dcc23783a90172339c2968955184e103c66f437388de02e467381c7036a14b48c283bb12aa328c64780f306e6337a4f1c9350a5614b466e8cd3076a151c699493599ca066437b87050d2e1faa0ccc0b919ce1b840ff8f7f03320a3438486f70a56112c2b586570806042c30e860b1a0633fc45ec60313f10a8689d8d14832f02e467382b9194201840cb8ca2833306640ffc1ff13c6336a0e1c4690f9d06660cc811104c60a340e1870513c60a843a1820105c233223e7c3ad0f9d22de45b84af117906660cc8ca086e703941b941998172339c0cc893483ff07fc4f1c28d03f907fe0ff80b919ce278c370828d19420a3c66b8a0f8c3a41fa4f1ccef052a32da0ffc2e30e0a1bdc0ff86991f2e0b8c38281ff0dee339434d87eb8a564aa20ffc0b903fe339a1c1c7c90fd60e0a3e7c47d125a1f3c87241bd92d60bc4575416f838e070c0da81bd02dd267619a8260925b11f479e49218a5a479a37fc5290a560a847b68ce0870b161c515416f9a16325c0a58cc6817305bc05c8529144613f4592416f870a1bfc23680b902de3282463ccfb081e33e237fc385223e02e437f816f19891bfe1c2856b0172248488f899d1a92438464a86ff19560fec01c8d2306f6103c50746ff838e06d4294809702ee039407984f7118d0e164f184f50dfe1bdc372892d0709278e05c8a6d18b6278a536c4f70a52251e28685318a162a0a1c2c0b9070a14c4490840f128e13dc2868529084e296a490c9210a0229b2298cd2d08d614c2536c5290a5a14345374947928e11ac2328d21076a34fa298cd23224e14c24a3c94708e214c48938d2f141f0ed468b49479a6e31fc69049218a5214b427b8a6e8a6311dc65043858172316c4f1899d0ba20e1427e8bd8870b26742e880b90a5a29dc2148a6c8173267427a81b5037a14b462a819d016e251c4908385197214c44908b111a5a327c4ce84f5037a06d462a819d01720a5466f8a0f1a0d2c4627a81bd036a3154644819c921324242158bf6924313d40de81b518aa06744908f930a63383c4a3899d09ea06f40da8c55033a02dc2968531169232e2298ce0f077e267427a81bd036a31540ce80b70a5214b47868b110a613c364a384f5037a06d462a81f703392d26295852908b6426c5a44e0f993e13d40de81b518aa06742368385223e24846704385993e0e147074cb9976a10ac47d4c5b8a5213ec59245318a62316a64fcc551941251e19b894698db14ac29480f501f2117469b4947933a13d40de81b518aa067405b8946870b13d40de81b518aa06744ce852b0a52328423b846d1a6e460c22d8c7f1e1a0fec20383851a0a183469083a71a5a352c64f81ed06ce01140858597081e157c316914898ab321c0ca811100c2328a629c011003a) (q (ReplayFast.packedGroup 6 0x1d8a859d0a519ca43dc06681c8a163472c34b50ab852e0c8a84dc6df0aca41f62ce85d6842f3f7434c866b042d41d69b6841ca0a302b48284f7f8b563dfa839c6bd239941c63098da699eb064467a5067805a1f4440a50218e0a030a7f3c5d30b9622da7e8c169039204141914275815e02dc011833f02d209d27cec5570a9a175a7ccc8cd05ce229a674c01719d13e5e0e48f93859e11127c8c00d07493dfe18d822a9eeb1bdc22f4f6d86460cfa7b0c3cd1e35125e24b841503913d5e7f886be92431cb44904f478e5a3f727a2c00d07453cc64ee820e9e3b07840ce462d89b218b2683c6d31a0d3c36634845a9de3171c3938ee78b9a1b4475cc8b70889383e19d827d2119354e17e92e10d31354602882149a9b4ebc19f4d4b9cb238e41498de89a1f0d4c22286751a1d352616f82e1052e0c226a1c9d315d64dcc5844d41a7324d2497083029a7f1c943104cb59e0e07e40078cb49a7b17cc11b887706a61cac8e584449a770bac56b4d3989464a1a58bca2d15f625ec59e9267162d34de26c82149a6b111426c88b7042934ce16684449a5f079c1838d2d8596072213ac275064534a62cf8d258d6e156a691d04b0ce2156a690c4fb1fa10fd61fa89710962300a68fc3930b090fd625d83f49a3307649ac4d178ace1e2268ac5f3046e21dc1a985cd192524de49b84f709f624f2456c1d9115934469a392008d771aec2ad4d0f86a620447b44929885224a24dac9b51a9a053c6a94d0b8dee3426083845e9a0f1b6c2224d05936a354263ecdc90cfa372a53ccc7d0a2629e2542c50b1509340e40883a099ff3814760846f1d7122de339866f0ab517062e088b699fb1ae467dc16b09e124967b0892499f31c9411b88770d161d7c9a34cf5a2c202fc0a48704924b10cc4924cef8392412c0a44ced8d161a442224ce9803a05225eac10317a9339e2a0818f030e3252672c319011e1aa2670c3190391337e36886d90889337634686950889336e66085491e95335e5ec81c894e7109c5394cd5830648f224bc057092d334e7ab85dc999f1cac9708cc7a3961a62662c6fb254502ee04280ba996f19dc2ce4cb58a8e0852659c58126f932b664985d699570804668858b05a616742ad4ca98e9e3f5a0c5c0850315329e33a81470e0a30ea652d3db227d328e10a81611df60722650c6fb0de21a625ded39b1779327e2078c9da2fe325e96a843c992b05240e44c93a396119a648c039080e02fa647d329060d3226377855a990f0ea47324c7f89220e7a638c0430aee4562636c705017d23ee3ed869d0aca472a462cdb50cfe36e2461c1610391211607780e90391120e252884520b6120a45ac56b26bd22a645a88c31152047c45248c3822e047446148b5916a23ec08a88c498c736dc2af8db498bb06e40df810e96c33d6437248e996c223a25ebc34317ae0aea62dc16b09dd2ee621b8bb898ab1ae42754c45852a3a125a4cb4922092ffe2768f7a97b304140a44bd5a20a0aea5e9cbff05d62f525dcc42717a52d86927842b16c128ce289842714652ede2c5828694db29b42138a6d086e2eda0d5c715035516a62d483e089d313a49c24ba991a610ac57f4a43975210e45214ba9923610ac6174ba58d7213c23aec6b102e5049607c817700560e0c3ae81249693404c7b64b2382d60f4404a4b118e5a1a6a53bcdab1cca08cc7144a6f9c6236cc1198e8894db2eb42148ba894cf144c27d8a5a947305b40b4802293f710e493f4497892e419a11cc5e7047127ae0f0853293d33f5412649e3847e4a6a4efc3b10b19277602a80510391061609581850391255624e8141026124d60cc83c6925b023c0e449218cd64842463c3dd07b616a427748bd8aca45bc0e086170c321f8c2eb48b98cd2131c34f47818cea051c3c08ba5004643340b681c89093212445c8151029a37a245ccd69029e3562424d2371ae120fe58d84fb164100360068f98904300348384815801a4caa408c00d228d1f8e00687e28fd700349ce47df801a48922cec00d0b391f4e0069134863f003418f47cf801a47f23c8c00d20e91d8e00692768ebf0034980474b801a47e23a1c00d23911c3600691f28e13003469c4705801a41f237bc00d23e91bbe00691ee8c7b00348b2462d801a3b9a310c00d24e1187e0068d4288a30034228458b801a18822a1c00d1de1150600690aa8a6700348594107801a041a296c00d20e5068600681a08a5700347ce4529801a204226cc00d1f21135e006884888cf00347ba444b801a3d1a095c00d025511260068f1c888b003438641c9801a07221fac4a513850ae669484bb09622c8a031c3ab081e0114031843c838f00347cc83a0836b1584410863c833342e45334121805637a208dc02907e203948c9410b8aa2187c81582e0817314fc1e240098a8615041e28009071102a63018f3080c3150c1e2403f8c3a1e42006c03f0172339c0198f11024200346c98ce4801b003405484670242018437b870502161a5c33e8c708153003405c8ce702360fdc01f8ce900c21c2437b852b0a5a34846a58d2d08fa103c085860b0c06318a006c0b919ce046c1fb8405007e33a403081991a42352c65a8d2d1a6e0d9c207807f224e460c31f80a9199e341463687df005607b4085800d008e14ca0ccc12100c21bdc3828815224e042c65086970cfa11d4638412193d2) (ReplayFast.packedGroup 6 0x3bec18f8089259d0f160c48315067d0c7e94992d0800f3b2407780e9063e001a134c21904d10c7e04381f301de03a401c81eda4fe3382003ccc10a9e336c87680870072072c4028e4b19b643b4660854f03da4a6c070822d1c9a001c72a426995fe2a945758dbf161108b66b683e7078907b6108831f2489072e0f99245063e1e32031c72b0e4e1bc412a82530c0203846438d93045a018c0e581ed1d1a29dc9c38db7004e46640ffc55d0ac23a441558651216907b6732929b01c23a346db8d771ce215d402283e9081e325c1c441cb80c608b46c9825304aa1c9c3958c870c0203840e58a77270e07b46318db523323b94154830883db038475641cba33a1be464380e1253607fc6d58e631ad6396c2af802706d2165c03f8dc71c7607b46388e1d060e0af41848f13051a0aa48c18e671bd60cfc309826901ee0c2c3d281cb0e8215c40208f5483ff4a6c8ce8c8701c20c1c0ff8dad1a9e36d42cac3e7193d07fe15e836725361be4070886d1bae371c02280270abe15d41848f13051a0aa48c1833f06160fcc31f8e3d1bda39cc0f6826901ee4f343d2859503fe1d0289ac86d2656375e9b68e6e90db4db46b64063845a46746c9825304aa1bcc37c87270e56321c30080e110da018c7468a77270e375c16e8db7004e46642ae856114fa3a42766c3e90fad375e6c98dd680c7364c72b919d00c521b6116919d1b26094c12a86f30df21c9c3958c870c0203844368a77270e375c16e8ead18c636d48cc80251dca3b1e0808ebf853a04c2756c233004e44ac7194dd78e5647e2436d19d1b26038494d886d00c7371c39b4007800e0f9c0314dc7862644d43b1486d9ad221b46ea8dc71b8a372c6318007233137569b98e4a845b364c12982550e56321c0198dd71d5a08b494d8e8d1ba60eec8fc830917ba0af4666cf1305520a5c6fb8e91199a391a116cead1bae094c12a86f90e56321c3008dd51d6a0c1c11683bb241a3b1a75ac0eb01e20384183822d07763fac1dd8ce105964aa476689a724e23a72756cdd7006603ac0788d9304a6095437c872b26fa3afc53b8ead100a3ad467083bb028e4aa47634ebf9bae00cc6c9825304aa3be4379872b190e18048f08b0f100a48ec91b83bb1fd63afa91bc72b0de609546e151e181d603c437c80e119c206dc8f083bb246e051c75fd2a91d9a3afc207938592de2c7c17b8aeea46f20147988dcd1d2d478637c803323c1375e07580f10e561be477c825504a618049cd8dd52536375c72fc0331b263384025830700ea051c1dd92a91cbd3756129872b0066364c6438dd49baf0384300825304aa1be43958ef9190e03c4075939b26be00cc6c9830905520a5c1558d9b19c237566e983bb270a47e26e9c72b0de6095444091f91b87332c91b4dbd94720cfa6cdc03300960c1c03a82bd0596051c1dd8dbd07ce269c6e18dd71baa33346cd4dbda552374c9388dbca6bf364c119935f19c24db4715535f8066364c025830700ea051c1dd935ea737364c3798c8726fa31e453b8e4b100a00cc0788d931d6a0eec9068e5ea6fb00cc6c9929b161e20149be83bb270b48345ee537d8de6332c4264c799b26038463c8dcd1b524dce31f8e4ca6db0fcc31f4c79900a00cc9b6884d18f240aa9b6c8051b2603841dd8feb26be4db495489a6a6db4aa49688dd30816103c27a8fa915dd4d7e1f9863f255239aa75ac6f923c13a5e75a92711d2d4cae013912b8abe46627afc5470aa2193a6dfd0491ebe0d6a6c1cdbf24e23752643cd831b26321c7464d839b063b266c98d959b2a398c1d88d6a9b2b0ea41d58d749b07364c433c86714ee0ea48e74d639ac63b241d88d829ac70ea41d58d9499d7219c74683a914ed219e1d3822da35e08b42a48fbe8fc34ad418443c581c235ac6b692711ac5002e01488668013103c15e8ceb087a1f8439a87a10f920e24004912b0a7e38d41e290ed063e002c185826d1c8d1f5e207843d0fae44aa980c88f0972221a96ac3e724e14a1e002826ca4ff3bec1835277816a008a6b1c0ed1ac549c6089840f192d45562cd9154a49f0d0c19f829720e54556040840f22aa044a91bd1af244b3bec6a44c1d983a12c44e6522185d621ea908c421110948367f592a8a3fb0d442ad88b70b1649128fcc25523eb43d41838b0e8c7f103c31f87d7087947ce4b889691f9625326e6c86d1b9918f639586970e0e18f28e7d1cf1b6947be1148ce90ec531fe0068c7f039118f63958697257a18f28f0c075235e14ac18c82288c7b1bec31e4f9797ba4c344e94f939f260d447bf83191f2d3e4e1a8822b0ec616ac7c942f392c625a41798978a3ab2b144bd82f5167947360a3867504de0b828e4c2070045468611582290a9e48328c9c5c70b9a3d6475c51918da2167c2ee51858e561b442e68cdd2161460e0f0832b0ec5344e4178d12a2cb0bbc4664d05916e0b724dac9b51a09456601e90d2a293023c8d0514791c2017c583513f844a0c4c45b82e089271ae42798493088944ee2d7855aa1570d0c855833ea26b078419f5079811e08ba22bd07908ae1332899c1e1031202cc30f8ca2a24f24d49104f6d85c24ca437d8fdb1ed944868728342a23f1bbc32a46bb86461adc35d51058a1a29e2872c26f067d437604485aea19b021c8f090ec936726cc7954d25869e11142258d24a1731adc1914ce199c2)))) (q (q (ReplayFast.packedGroup 6 0x364c0048e65000a00246b18639233a001c305870b0dfa0954129860101c2011c50092d7002e187c93d93871d1a36dc0138d4d064609bc13e834310a215748cc404786ce358c7468047270e01146db8e231c6a009c7d18c71240e1d1c2b0847b0f0a4c14748909f01ea453c15e8e7b01f603e472382a51bed011e6b1929b0ae236da004c005000e182c129860101c23b246c9804714ee49ec00b92d71cc636ac2af8d6b00123872023c60104a60954003860b000a364c7648639233a1c2c37e80e1008e280496b800f002e187c93d9387239e3534191826f0fba3b94895404786ce180412980051b263b24070804725364e1c8e785752256442c7568da31dca207c6d287350f0a170c874909f0c1a11ec15e8d8d1b5e184430a8db9054a369a023d1351b464b546d64009804e31c2002c0051b26399412980070c1617b400285631b262ff42f78ef904aa180403180091b6e1c0c0f680331b2603c438580e10ae2011c0c182ab0d2e0eec8d780751fde14ac0b3924e808f1c0c0f680eb01e21bf466480470676383c84682c71869011e38181ed1992364c07580f10ca20eec39b4009800a364c0318e8d04a6001c305856317fa18040048c630291002612980070c162ff40028d9300c63a341b386fd0e0609547118e3503d2011c03e800906120a340c182ab05520a5c0ff8e911bee391c309802b01ee1cf42bc87a3043a09aa004c0331b26095400445718ae20fa4738406384a6001c30580050ac600cc6c98bfd0e061804070929b24f6018c8d783bb0d2e15ac1be83e30ae3388c9388e7080c7094c003860b000a158c0318253000e182c94d870b000a158c12a86011d69018e12985ed24be4a6c0f985ef0e0609542b880631b9915c60198bfd0bde1c0c30080e11d2e4b444029245109a09f41b68fbc8ac7364c67541499b82455c40f8785040a0af48fc400584a6001c3058bfd0bde17b43818601000a364c4338a7703e64a6c93d81490cf246bc1dd938f0ad6156c306826d9cc6387472d855f03d215dc1b48c84829303ac003860b0e1603c40028d9314ee094c2f688670bde1c0c12a86011cbe05240318dc482934a6c07083f31baa018e90d9245100900160318253000e182c5fe80eb01e21c2c37e870304aa18042b186791b2607b44338005239e157c2ba8589103e1cd40a4826d067642341a18be5062a368c299852b1e7a0b1c8ed426d8aea0d9c15582971b4a170c8388db882931c0c0f6870b0dfa08cc70c8f3d08f609b419d908d06862f9418a85330a560b1c0a4426d83da0aac39d8696800b00cc6c9867904a62ff407580f10bde17b4385870304aa180407081f3253649ec92f807b003a023c8d7830b03920eec9c78d4125c215ac15e82c702620df42ad83e30c1a0d0c0ba800518c6360c2ba8589104a1f9c21e840f1b5900166eb855f0aea162440f88250f421d5c0518005005609b46f3456380c60d9c12980070c162ff407580f10bda1c0c77c82550c0203846438d930ae21d0418482a9051a0aac14b91cf0abe15d43a88da503d616646d18db91b4e365c30985c3102e20f43e585631e7a2f7423d84ca8ea3364c1b38bfd0e1608cc9af83f31c3238dc7128de503d2011c07b861300561d441fb8a6f02ee20e423b8fde8ea34a041ec807b249e1ccc0ba875101451d060198d93001115c607580f10e161c0c070929b24f631e4047830926be072418382c705560aa46cd406384a6001c30585ed030621944338bfd01d603c42f787031df20954300806303da15c432883bb06061cde5ee8feb0571194638181ed006622049a3869700ea0c0c86f804b0a9630d22b8c703006607cc93d9347002e01d41dd869683db1a64870869e83974da47d44063830621944338bfd0e060c240198c792536002658788050f0621341dd926a800f3be412a82530c021bcc37c872b00c603b4003800900b7364c732400981c2002402d8d931ac6072c2ba8e3503da163440f93dd0e6a45e20f6c0390aba3b8c1be8e7107c61f5a0e5cd931d19016e6c98d768013358c07780e901c207cc043929b198243b466d854f03da01140e5803924fe211429981690186008c1f1805b0422002473841cb9982153c66d90ed010e00e40e588051cad07b68768cc10a9e021c0f980ef01d200e40f68d7d03962012003c06301da1cac39386f90de21bcc77c825504a618042b88d93000e3b240708d6b007238a473181eb0abe194465f8c9d1bd6396c0148369010231c470e81f10f4a21140c483c5234a0d0c19f8e3b04ea0a34155830b01ee0104733873d0f4609aa328ce4b0ca21cdc42246518ca21d041de45718c02094c12a8ef90de61bc437c87270e56018c07680071d9203842b88d93197e327464f886d1cde37b42af80292331327e6c983e79aca0f9c6b64c9d80720fec8d28f53108a155c64b43e787ce1f5a64bc1b7215602b4059927e8f4b0b2c1834571800e3b2407085711b261e94422886d0312421439b8e4c90db0f9c3eb840f193a38ca39bc3c50e6d1e9607080e901de364c32883bd0e8239542af91990052165c6f44741a3b22012328cd93007222043288aff272210841fd8afc8ca34b240a3831f1df634e426783e7011239aa2cbc19508922e222b8c0e10072364c6b28d6905da15c44228189234a42141f187d71ad90bb643f888f24760bb443d4571900a) (ReplayFast.packedGroup 6 0x151403e800703d2010c3958f350c1617b42f7923903fe35341a18149036e05c442e822d09460ed47e68aeb1612299c1e3422d8d2e0aac9a441ff80721bf40ff80b703363c247c441ff830600e437e8d4d029206dc8d28315080a0b847c48cc90ad631d434f41498dfa03bc422800d038e0c8c1d283b503ea051c6a04145800e094c021872b0c1648e42f786fd1e6a07a407780ed00fa001412a83a71a06071c01c8019031246941bd8b891a9a10142a5856b062a41cc8fb8f890292051434c84a305c64e4a0f4c6f90e16182a0a4c149076239e46fa846d1d0d05266c58d58808709540a48309060e0b8c021800700fa094c0028545256a35240db80572672182c3788727192e42ac954887f112202dc1e3850f110505266c98253000a151412a81491cae20143c192a909963a0a0a4c00704a600142a2807d04aa052417688050f060b7c18f80570b764ce4305872715f62cf417b897a829300140a48d93000a07a402b807d04a6151412a81ff1a920c1a0ffc1e90036005c007807d04a600142a2878d21ea395c00380ed03d2006c12980050a8a003c03e80170f1a43d46b482550c02038472a855f07622c1c4b58aeb1592075c38e83590272197c3e087690f5227440aa82c3005231c20f4c043000e03bc074800504aa07a40f781f71e9600dc2a38f7d07420e8c79a93370df21c9c0448f6304ea030a0f4c07d04a600142a2825503d20c1c6a4825503d20c1c0218007000a051c99c83a30c16154c3788727192d07a600381e91e6a4cdc37c81ff108a0fec8428fbb0b8907fe0038253000a15140f48f3513a24cdc044872700fa09540ff83a3099e154c7418e51100a1e3418f9293016616ec58b41ff84a600142a28783092243d472841e9800e03b412980050a8a010c07780e904aa2e4c7d0839f0c161e0c37c872721ea2744728849118fe1c149d189d1078a0cfc839816924ee449a021c00701de03a4129800521f2010c02b8ce08087094c00390f903e6021c660854f01d2252400283a5008203bc67040418072177a003c005000e1cac79a860b03d2001c395860b1e6a19e40208253000a151430080e1233a07fc6c98e8d270e0ec429b88250e9a08b40218e22845b3e8c6db41ff8bda07cc93d8017251a3e8426381ff26ed07a62f785ed0e56094c2a2825501e2013c74c928d00da0ee445c937703d215347e3821d855633220f4c70b25c21e046a040f7854e0c2202dc29b10c9001e6c9804100fa094c002854504aa001c1838309057a03dc02d81e91d1a33345ee83b9099d016e12a8007060e01f412980050a8a016c0f4d19d1a9103de12a8007061201f412980050a8a4ad2003c07d04a600142a280f70f060b7c8ce800703d20ee493541e9899e3e5a003c07d04a600142a280f705be001c8ce40f7808243d472b407d8de6217a020cd9304a600142a280410e06178437a86fd0e1617b42f785f100fa07a478191cf0abe087407b83b517ba4d2434b856b055633247e382b881ef467438180f6843b0ec431c919d000a0954129860101c2340c5758aa515fe003c00c861f019608f4638812d1dc907a603e919d008217c42f686f50e06001412981f324f6005c7d0928d03d2131c34b81ff8ad6452a0f4c07d04a601042f8800524f6005c7d0925f233a1c0c2a28255008e0c1c87a8149876a052203ec041000a0edc74c40418c161bcc395807d233a010407bc253000a151412a8d4923e9010603e919d0c161cac39386f90de6094c002854504aa03dc1298255000a182c37987270e56010403e929b266e09a41da919d0a8a0b7c0c2d0f50293482472840f79b8e4b1a07ac54f074901f6020860b000a016c1db80331ba5018e19f834304de0c8a02dc005000f0edc00340418082016c78183b1239d016e8ce83a70c161cac37c86f10de6094c002854504aa4a6c99b91a1008e43d418392af08a23942023c2df26de0b82020c3a7000a013c0198074800f0014129929b266e44c42a791b0800b010402d8d93000a03b40208d63000e182c12992390bda3be430080e1001238d46bb8e8d0aea39c420787d707ca45fc7448735221a207c74885610b1901066c980070c16094c002923901de03a42f7870b1df2095430080471cc6157c03181f114024b5c15e8143001e010400b89dd1c5207ac2cc9133234a3534185831502e238ec7f78e5b06d202042028e6100fa03dc3d0928701e903de1f188270b7a142c289895c81eb0c5471d830b01de03a43d0873304ce03dc14681851bd501f630686131f7a15ac7334063800e182c00280471cc6157c0768d6b1b2a03bc074870b0c02038470e8c710052165c6f54047800a03b4003860b04a648e46ca80ef01d2025c2f785ed0e163be412a860101c2018c0f88a0125ae050c0078017003227740ac80470abe01f40049133234a353478c83e3080a0c540b885951c5639b471e80f5104e16f4297850b02fe257207ac57506ce1cd42e190e90c1a185423d84631cd101f60f8870b01c244cc6a681711fde0f9a023c60104a6095477c80070c1617b400280ed00c61c2c07792d713ba005c50081432472365407485ef1aea07c438580e1008e44cc7f781711a99018e6ca80ef01d21c2c07080630abe0024116807d18e200a42ca85971bd901f62ca8e1e80c748e46ca80e11aea0024023c86d1cdd00261fd8f52800b)) (q (ReplayFast.packedGroup 6 0x3edc29847478f7a1e643e087a90e8243245e88d0d171d1d065cb8d0d18b11cf605b873b8c723c720e5c0050292173c2e482670e56072c39d8f6b239607b239dc2670292072c00285d10b920eec385473784a600142e785c903e643dc7bf91cb0fc51cce32888bd198d1c2e32888fa8397052400285cf21be072a382c9a91796499452046c9972a28ec93289948ce327dc27d89fc8cbf04e43b5465190fe221c448906910d1072e002814904ce00cc869840307f20b8c2e785c90ba20d9c39593770d2e42c437d866518d2072a2e2c2ab11790d9e15590db1179072e43f88910c8a222c27d83c68293072c00281490ace17742d0933704ce1cac1b3860723223d7422285c52051184e14390b48b8b19a431c85670bba16848c891510b860ef425189ef06fa004c91585211e3a0b243cf45c3a2524d0a2dec6391eba3dbc7c845999ece2cc22cbc09103ff07fc011458d932e335a2b8c449025911662958c94829305240e5cc5f0009052600286d10b9a171c133872b0292181c7ae84450cd2472c441857108b248420a4c00504ce1b440a483370b1a00142e685c70dbe099c3958303274e331c25181cb10fd16361a8866b0fc5052600285cd04ce171c36f872b02924ddc2b883bb216115c6441887f10de19142888fa888c714342858a2c85db29d453142c98592287c2848a228593143493c4275801e0da4006426784ea099c164846304aa0c2415482e3000a173c2e485d106a216c420383f90806181c8ce8639266e3c74129860925160cfc8098571116e0bb42228d490d4608042c1858d0b2e16642de871b0b8629347d945c38d92215c40788a28b7b30244e4926514a116662d88357207a1c5c3df88410d8a13ec2cc862f272516668828a808b2f4a2c2cb8a531816305c92a89ca8b2f0d5c3de8799078e16546338d0d1731165627b84fd14f5163625183bd1a7115c62318309000a174443585708af33d5c19f457183e207cc18482a9233a18e443f8d4911221bec7d484fb21563fc44454463800a173c2e485d106a2095428a88b70926118c68287e30ac70c5c7bd833f06760a747f8451583e207d49e482d9067e02dc8ce44638ab6124c2318d0489274a4c8ce446392b6114613e833a87cf2cf44bd8afb16562cc417b8684863f3d54007836913b90b261338255063e099c1a880050ace464413a84510fc619d412982c90a8a4e2a164c0050ace17742d093371a2e4c541a891910fc619d4339825509260e9423182c907cd124e00283510ace46443f186752715114600285672322099c1a8827506f2003c3f186730cea133c4e983a31b023be422843e786a20014007814307cd118e0029145262a094c2a2878308c6124c1d280d3266e14540f092eb015a02cc135451586860cfc137907305b2446c8ce449386a2003c0a1836905b2187c89044639832429400b83a4863f001418f804288a32bfc2108afc87cf0da430f8f6c84cf001413385d10c0e182413a84071eba114431c919d04aa0c1c12990f5241239441da84cb0e1a124c9df83e70ce2083c26c84a10032187c2318460892721a443d8891111e210c44344918dde193a228c26704ea001412a85d121ea134418389d125761142231c6bd067d1146575896b161241a4580426784aa09d4183800508a2182430390f508c6159c2ee85a1266e33642b39191088a124462f914522a219dc2b383070c72193c13384a3091627bc78e8b17272600dc28a8cfe84cf0c1c72a8e591ca219f41338b9e892345148a885672322111433b85dd0b424c5462f84450c721244245929c89230ef4249852088c740a4002445184aa114418fc88f10fe220c18f886924ce11644374451860e43d466c80050da20c1c30387270b9a171c87a87e31a460f1695484cb1ca10da68d2863884eb0014304825304ea435c815854709b246441fc825304ea40ac2a3800521ae182426c919103e2013410780eb01da03c4303825506d200cc1354275800a0d9c1fc827485db22dc8fe8d2506120cfc1548f1c84eb00141b385cf0b9203ac07680f10c12181c12a825300ba0da401982ed04ea22dc91242ed8752095402e90f505da21fc43493c126021daa1d4c033252d0bb600283670b9e437c87a8255060e00141b382530c0e182407880ed01d60da4852860101c20f141d483a725520bb21d4c00504aa181c304836704a603c407680eb06d20c1c1e290f508a2274c75483a91d79114687a8255060e001412986070c1203c407680eb06ce0da4852860101c20f144e982ed9d623aa41768ea0878b173c2e883c5001e0f9c9df866d1a4a126448e8bd506750f9e3388584878b177c91a922f0cda4efa1b4c0050b9e17242e88011002e007400f81c721ee45247bf90b3088a22dc6778ce90ce24efa1b3c00502920d660369118863f484444142ed9d9a3722161c55b0ce2347a13ac1f510fe09a490b88692782223c9ea888884d70d4402180231df607fc0e4426990fe21a417b888e84cf108458f423d905e0aea0ffc16102d20cfa0e3c09502c205b419f4149800a05162b3910080870d4430486070b8e3b9a01bd37115d9001e1a781c8800b01f400380430e56001401b90fb07da1a62002c00704a6010c395860b247217bc2f68f3503d201f4002854504aa05140ff8149031208f20a4c0ef038e05241da822d067508f612a800504a6) (q (ReplayFast.packedGroup 6 0x1443982530a62128c3c081e10996485c18f86eb0a8e08341be93a30e8a3bf23c0c531076a3be41b48a4f04aa08b4183835106120a5c0ff82e3000a21cc129878101de00e48668c9720411e0612a833f149e094c002863906464a6c251852709e224d45a88421169d14c6116825506120a5c18382530a621d9643e92168a6308b41b481ff0a611b2694d83228a630014439825504a601f4527876507790da61b4840303fe101c7ae85c90ace08b4171800510e60954184830713121bac15488b70e7a1f8c19f86bd0d920f1a1b4c5670bba168499b878923224514304860703fe08b412a830706a2111433a938b06d20e92135c005131507fe11682e3000a21cc12a825300ba03c407680eb00d601b418383a907760c241a88feb1df20aa44c5826b00fa293c298836d0dd61e0419f879d03fe17bc696858483ff05b40ff479d80ba0b8c8158d49026e06dc1e3876b215613d43f8929b19f91e060b08f1d0e8b13d41e346eb96b626045ae86eb16a514c64c582e30e8e269c94d859703920b8c0db8745215613d478e426b8c0e18242b3826b1f26071c140c3f90f4d08b6171800510e6095439587810a62182c03e8a4f045a128c1408343199207843ce849306da4e9470793a08957075c25542818f021cac298860b00fa293c1168693098e128c00288730bda0b8c12a825305520a5c3ce836d208e1e7c19f87a109ea0a04660929b08150a06839828108b91e861e387a113022d4c08b8a308f3f1cf4240c4f509011e7624088eb170d08b62f6872b04aa094c9c7822d0ad6195c30e8343216a0784660919d1e5d14c63c0872b05c60014439825504a6181c2b3879f21de0d0c19d85c526ee1e7477c83bd09461a3466e8d251e86464431d840304021cf408887a1131a2e2c2988b528f430f1c5aa8981231a2d723cfc5670c0e16c43c082e304aa094c00282a905561e741de84a318be3d7466e86a31efe4644201873d249e4a2c36483c706922d723cec5670e5600144398255076a4e3c85886fb0e0e168c2e485a1266e4d0c1b4c00f04ea0da40f090aa8f031cac171800510e6095412980f101da03ac035806d07520eec3ce860b00fa07a452785ed0bde08b496b93991a820d0c19d87810ad6195c30e8533211a029c1be81372536102c27a83c713022d045ae918b16a51e76439879d21de17149d3479d8ace1cac15590b10b924b723c2c3070c7246749758d490df642aa3b2c545060e35240df919d0286325c66080870a9e25241d24747930a2dcc09d87468ea302440114747930a1dac5a747458e8a0f1c2108b508e8b3ea45a740059b26001213bc27704fa0c0a39bc20119a203bc42292931e611cce584851314391c2e1c9839519f91c160b584ec8d931c147d986c912ba29ea382c4f7128d049623681248ce3197c331d0031445197e27b850b166d0d9e7d483668ca306dc04a8efa8b2b02b405981aa8a2b45c426544ff8642042414542678b9a171c30491cb198e1b343f141cb8aca193a0d5c3511df6008c0e4810905c105262b28490819719ac2ce8d52800b09540a480cb039600142e881ab04ce1454434887f10f6220426182eb0cbe0ec472a42678196099c39580050292173c2e48cc70c5623ec25191cb03561cdc0e585d1099213fc1a1833f053e333c1a790730ce21f8c35185630e8106ae00281490ba219440028267029217442e480cb0e16128c0e593c50e6e1cac12985cf2396331c31584ff06860cfc14f8ccf069e41cc3f186a30b2a1c140d585639f52401c81c85628357198c0d5470589262172331c66321162bea2cac38f1df1158e2d887230d8a165463b850d150513fe39580050b9e172466391cb0ba202dc7ae86070fc61ccc37782b7065615e2065c149000a174432880ca86cf2bec1a4c7151fe9032e133814903961cac12980cb06921a3400286070b9e174426484ff06860cec1818f431a4a188424985510ac60b842a284a11f3e0d9a27fc2670292072c39580cb0692132434684a3000a181c17185cf0ba213fc19f8f431a4a19c4382874198de2baa382c70527263f2c8348a7314bd1c163f883c68d9313f48dd8c768ce30e6477c44ff85520d9e201873c869300142e785c90ba20d9c39590b1257a154c00d8881074619146c040cb84ce05240e582e30e56094c00285cf0b9217442d886070ca2472c065834306760c0c8778a091e86349431084930b8a15442b182e126ee42c422d82010946100c39e8111069219c427f81d90d92055409d8c0f26b22e8a364c7650ed21e644059205180234345ca44ff938a270c4e584ff133119c6601897118164e046024349869219c40eb83570f821f0c3b4880f02aa04ec8349077190119c60ef83570f86203c1e3920509ee282a1a4c3490a63075c1ab87c10f7a1da43cc8fb50e810d263388fa8819700140a485d104ce1944303872b04a6173c2e482ab2162032c87b8f7f19b9032e13382ab26ee0bf415480050c0e0b8c0e5872b0292094c2e785c90ba2472c85884a308061cf419f924f25160d3c6928cdd0d460fe41da93370c76080429881ab0e0a1b241a4866302721d1c5fc8c0d1496032c3a24747a1921eb43d587fb0f3a3fcc6868bfa8cc727144e189cb1ff625420d5d28b178a29246018bf712e2302c5c88c050272198c0ae81aa8a630d5c3e1880f078e1fc4391874720ee) (ReplayFast.packedGroup 6 0x49320b8c5a102e11fd62e38d148fe3001466a4593819a164a312d3d10ef9165631285948fcf074c43147d78f964efa27fc62509fd1f2e002877c8f5b152c23047ab8b9a171c002877d0ab509d610082748f53001412b41db839e076a3d3d23b18751e9620d85448f473a947618e9b22aa3b2a343c0050efa1a1a3d0c15b212d1e7e16e923b1df51e7696880368f1b153c00b8f548f0b2ca457882f712e11e061dc930e837b06f455a4745a4761e3234dd3470d351d0608481c88e6f351c4b8471d8e561a62374cd3b12f51b2637b8c548d0f3ef489d4685820e1f4a32fc4a31eca273c6138caf14ad12b660e84ad0986278231ec66926a918ce69184448c3f26044c991bb129d17d62f98a008b8b0aec196828a8b87472c85886cd0889165618b828487b702441ed457993ba3d5225ec0ad0166008a25ac34313d60cea225c343067642d4163853282172434085846085830784075806b00da230a094c1270252008a12ac71d0e2e2e32129c04d0c7506160f080b701e505c62b383f90bba0de43588011262d055e09d81d9097a045c37487f48233257c25d8a968197139c2719108800b00140658a8904aa2a3c0b8860101c2257c0eb82f106ae1f043de879902ae094c54f871d098a0b0408c818484a7001412a8a8f01962a244af82f103ae0d5c3de879902ae05c42bc8253026e04e48b88a8a84a72a2417881d706ae1f043b4859502a9055e002825308962a1a08cc71d05e2075c1ab87c1108e1fe40ab8c49217646cc34384b5023218cc8cc4595823a2a5a2bcc0050946158e3ed8669014d14c68f48342889708042a28d0d1df22a520c2ca990f062a2a065c1850896032c0b8825504a6001454f8aa10a624ae42858a968a63128c257930d1531112e00288730e4e112a0c2c1852796032c0028a9f1516257c5508843152d13665478a9f12be2a643428a96830b06142518255000a2a4c95c850f0a222a8419b8a10892f05846de4185819605c46c981848927315c5b54369951e257c1758a8a8197001443981710e56120430584970b6209541b483510c4219ac2ce80cb19423e1c30c91450c560adc251857906563d0c9458a37147e3ea45ae4369800a21cc0b8872b0902182c24b85b104aa0da429884a30ac619a4937864b056e190c24985c921be136419f928b069e3d0c3f186a3152e197c1b3456382e20014439872b0902182c24b8369099214c6395800510e61204305869d11f617249784497a18a199c951436982e20da4251872b000a21cc240860b0b62095412984930b92173c8e58cc7199e18ac15b8643092e136419f928b069e3d0c3f186a30ac62d745a98a4d147d136619580b70af23d7422244938946124c547936b1f51125e86a83b90b0912062f685ef25c248021b4c72b000a21cc34e93490fb64dd4321860b0cce4b649df93370b864b7218fc201042209d666884d882e309d4251831f02e21c9c171800510e609548e2836906723324359804309021b921b4c25502e21c9c00288730306125c1b48306892f05c40c182750e4e001443993cb0c16125c98d8c5f1eb9125e30385c70dbe461213ac25502e21c9c002887304ea0c24183844b83060da6021860a84eb001443982751992060c39392ad0bea182c3338fda863f05c412a833706120c7c0b883371992001443980430d26128c1718255149e12047c4431f82e20cdc0028873199209d63358a610bea1b3c3238fbd1a7d09ae0c4884483d320447a2417182e20c7c268827504aa0c7c18381e906860a5c0b882e304a61d941358255000a16543d08427146e3bd45198b7e863f07a412a833f04ea05c4171800510e61cac1b484a30d1a0c7c2258741154246ec508444b9df217c479a83990b9e349218fc255000a21cc13a81e9063e0da6395834305560da434b85c90b9e472a0f4c27503d205c4171800504aa112c18489d10dd60aa43a2444b800a09540b8827503d2078405b80f3019a3d748ce86390c3e2824395853109461a34264849705fa0cec2258fe10b8a1cf431e83e1007a442231ec6bd0b2241aa2e2c33b0e56146c2e290b50806293a2e2c317121a340c85e459596da260c5a6906916c514c639581e904ea02dc7ae919d0c72187c50481710a6201a47d0860b0b8a18f2298c1e904ea02dc7ae919d0c72187c504800502e20b8c12a80a7073e36045b68b4d24922d8a24bc2e319920aa43cf427582e207a4298827509a209541838309052e094c002876516de095412993371df24a6c2a2924f0f0a3d3c939854f074509d612a8531060e07a40b8800516de07841a8800510e6094c06993371df24bac2a282750312125c2ca45318a6205c439580051e6a2dba298c1712051124e4c28b77169e41a45b8431f82e213220f4c171000a21cc12a91af063e07a41848307052e00cc665927f1b86432c99493bf00f908b627a822c83d30c7c0b891af01da03c412a82530e5600cc03a85310c1607a493d852b0d92493c249852508151b260b3818d0926102a298c1711c5d124e3058f351fdd0da6395834305562fca18fc17120d908b61e386ea83ff1394290417186d207fc11682e3000a21cc12a825306120c1c1548297063e124c29884a300fa293c6a486eb0e8a0cfc1e384f50d921cdc0b88a368d9318e4364840a8e8b1d1439e431f84aa08b4183835106120a5c15481ff05c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b403580ed000a0b8c02e8feb04da4e7c95482cf09ea102c7d88bf10fe60b8409b876a859f112c00280eb0752106400183071fd64aa4035806d030609b415480f105c610840e482cf1a0e39fa210c4191fd64aa412c823710ee023c01181070db509b60028259046e21dc18380f101d603b4171805d0ca209340e48cb31616102c9618bdd134e1d1a0bac23710ee2d8c19f8497044649fc0e4414180d6001433a8147149a485c39881c925a613a2001c2a901d60ea420c844b00da01ac07880ed000a03841d382e30cf209b49cb832b066e08dc43b82c102c24f9409b842108f6131c33487ff1ec6050404a8219273e1a5c387805d148e13d40ba83e30a363ee4306878f00061d9e1e3882518222f6c4e3902d0ece30da412c429180226fc5f085b703b20d223c7c78f1dc220942148c06904b2fdc25d89be8f1f1efc42087bd0f661e3c41284bb140e40b44dc482598e640b45f1478f88521e3c25d898713ea43444db478f97be2de48688c60884301b413682a900d603b40788005272e08dc43b82c105fa03ac1d4844b05c633a421082432132337407880eb0582496c083806d00d603b420c93e509ea001436d89f91122494a210c23710ee10849f246af97e21fcc4f2876a884313d420c83bb05722f7443d83c7231d09b60368005075209b40f982590842131c33492350446298419f442184da001412c824305fa03ac1d48419089601b403580f101da0b8c3c78421039211646748107213213cc66e86af134e10c44fc46af8d5e3e2417689e51dae222c76c46af89ea2092210c259048607cc1719149092e1abc66e8f8909ea20944d387f308621082412cbf10fe60f1c2588c4f085231023c7c419081613d43c746db878e1b6c96691bc8f1f0ae47b983c723e6286c5e78af68db739d46f8846f1d0909b6075806d01da0b8c02e826d026e06dc04a86db0bbe21fc434876b0976221a36dc26d036e0bf4075844b00d603c407684590042041c3c786db077621f47c490aa8db7001429386db03061b4c12c895d04991e3e20583bb06da4e6443e85af09e642c439285248eaf131c034426d81e203ac0e4806d00d609b40f88cb3092e1d4e1dd8a6084db0eec00280eb27324c42001cb5d000638846da87531cc5000e301855f04da15d42c4881f104a208c39a875710563cf4001878f1b752d767328e231b6e1d4e3a98f3c89c313841fb83d8955f153c7ca93a8889701b403580f101da00141d48aaf04b208dc43b844b273e168c1218b6b16ba0c225b6c31b06752dae0028259046e21dc5b5444b955e001412c823710ee0b04035806d000a096411b887702c203c407580ed16da0c0c09f82cb049a1bf4225813123ad2db611b887700da01ac07880ed000a2dae154833727ca2bfe20185da955f01b407880eb000a0ea412c823710ee2bfc9cf85a304862d7467281c9046e21dc183927f155e088c19f4aff87762bfa5b1c23710ee0cfc24b832303921bf4165824c95ff001412c823710ee01b403580f101d603b45b1830706122d4c2b383f90fe2194457f4b63800a096411b8877273221f41268cb314c2125c8554b5d8c76159c6564b5b800a176a5a9c56725b9119e518846696a34ce43054b4f84ae40241304b37800a096258ec2c7062a072258bc2231df52c2e683849695ff072411b8877155e125a56ac4a925192abe66f82cf059a0724672824c89b7057426d44918c12173c2484aa588562d420c9cf69275106360c9818d03912a0e2138b7a950305ac27948b3916610ec99d41ab8cd606aa53dc64b25b929d60c88189039129ce8ca854494cf0d443a0909094c7151c7f14a5f95862abc177896294a74c74265494b929610ac6354a5180461d060828740949b3c8c1dc90bc949717bc2c246f98e0e1be434f4a498cd61a5a520c96505ca25a251dc6d709ad28de55a82f512d528d62b2859d0d9a175a519cb2b097625ea518c2090c750a4e6f68e73052638f2342c6cf0cad13a6274868482133b1430e800782120414003828494172b0c7ff8ab494074c4c57e4a0191720ae24fec2e715a927de54f91a912bd27c6392869893db195c4f5d1eb0ddd2786465843b1581272e5808437164d27268e3843716252716593843b11b1270e21b8c1a8b5316a47f786209353304c92b842713e12666219843111bd265e5858b13085a235213ccc4304f123e68f3843b085223e24cad1ab12bd264e55c84291581263650191130bf24f0a179c2f3131a0bdc923498da6c22be24c2cd3f0605260e0978cae93031b3c43e495d8c4234da4a8c41b10c522ce45d84291165253e8d68302928f16ac2d38cec926b188418148c391864a6a210c421146921464288af6923b1c9466348ed86a23ae2374c6e915f523ae1e583a4918742bc78f48a3a1ca0aea448c4bb094a10a44f6488b8c062cec57b91bb14512226809833e90fb1bec37886968c531c0c37e8629193521ee1e38b5890db25bc56682eb15dd20fe214883e84a71df403782530ab5170e39285c290d7152c2eb4385870a28a2433ca29167641bc5724863a3ca2c7421d91e490bf326c20e485d8dfa107242bcb1308762352428c58715f11de60e681170a2e1de2426cf7b04e9211e0098f9a90873f9c41ec18319bd20e66f8802b1b6120be476842b16f1205e0df93290fad02a62af80a8801711bc00547818f02) (ReplayFast.packedGroup 6 0x28543a8c12f0dc232ba3a3c5b70d5b07643158a3f0a162aea348c14d0d3a3e1c9a486910d5a34fc3b38335025e1be44b8894d0a1a047c3708e108df31b843a846ad8d22053434e86ad0df225dc4b4897b0b6e3ea469084f50a2625d483f92fb12991be61788af715f616dc3a346ad8d3a1be49a4872d0dde41fa348c14d096f1a7482e8e50829b1ab408c81bd029a4f1415c414d837a1a74348862b029a1e3c3f9897712d225ec25b835a8fe70bc4350c4bb15e11a463928a00829b1a7431587f30d421fcc8e984bb0d3a18ac0de8691102e05342db8b2a829b19a434e8d7d029a381c45a8fe906de255240bc69d0fff0f648b747f3837a1e3e3968a008ecf4d9c52047538a1625c23a3cd1915e11abe121927a8d5b258c25d8aba8d4325dc4b4860d12f51a461fa860d0b31191664d93c28c1b3e1425bc7bf108214bc85f4253886e2a720dec1bd156a1abc3228ab4837b06f44e88253096e1a44350860d000a1ab2306c1bd096e1a444e882530c1a25e44bb85871dba0a549a286db888e384a306c4b7037a18343484253837a27441298ab525761abc3a94253837a274482e82530f1e4aea129c9d10d2239420dec1bd04a61914357c0050db5094e25b81bd04a610dc357897684a73e1c9a482e704a60014395862108722332129c2530e8e1d9a129c2f104a506f60de84b7896e1c3a3c7c7530f1e1abe00286ae8f1f001417a843911c11d4e306875289373c8c77b8499093616048ef43e1869a0f823b3d32308723e620dec1bd156a25ac173932315911d4e21b89768ea30b9c69f9367159e0cd44c18a168e8f0b9c178800504a64c8c21b8ad28e1f3cb40fc8e508db710e446546ad8d5a1abe21c88a68d5b0bd48a346a19b220a546b884471abd1a4651b8b068c8b10dc560460d886e2f1a2d2c72d0b4912de25b896b09762c0225bc4c3096e25c22e0c2e715a1147628e872d0c422a244af82e7151516ae068922c8b4b1cac13045978e820a2228ec995151113868e0915289b3326c20b44d788762382233d1d10005042e0a3810b1499097e857825e8007000c1f0c35304af2cdc12b42598cd60f82065cba10835000e001807701e220cc8d78f6b00663efc01185490a56032c1838ccb00ee001412c80eb1ed6370c8a490428197000c03b80f1235e3dac4198033004614ac7df856b0a92332c002825901d6032c9cc91490499032e001807701e246bc7b588330066008c295804b1f7e152c1bb83a901da1a3423384a101961182233c0030991112e273846087c32e6c23343d98aaa21aa19ec3c717cd094e21b8af6828326a408a882c8007000c1d48253000a095c0a08f12859f17cc002877d0b921f5c45b82090b09094e0018f1304b2000c1d4856b0d221a2c11b887704a6251c121939f0b0a3222129c0030d2615ac130823710ee03ac12993a9049a1bf42fd8b9b1a82490467c92e10675094e001868b0d220ea42b58261046e21dc035820125a64bbc129830308ce195a129c2ab0005050634580330ad601bc0a086430c3a253a0a0c06f009a211c7ea877d173633b412685ab04a5000e001830902820eec9d342c1805a1a844f4426d88661702001c141058201f4136830700064a843be803300de3bec0268d488583000c1d4826d0282095c303884725420b04019856700de3f54026824d0b4608bc19685dc85831824303830725421df42e785c90f5222dc476909905820b1e026803300dd0b061268585102d09b60a0872b04da000c1d48b4f07762d4a136c0030efa098439583bb06da312c2e490b082eb252c214843b12650506130800387520b8c00280eb01e201ac036844b000605d4184830302820cf41608259215e09b40e482cb058e09349d482cf0dfa169419d83390a3a3e22167d073045a0f6437e92e485830eec00280eb01e201ac036800302ea0c2418182e302820cf433582c114c20b3a19ec093273e06aa160cb1d05810b3e07680eb01e201b43c8806b067a0fdc9f242c190fa08b619193090ea105d6001806d00d603c407582e305820c1c0ba8147149a05040e481070ea105d61dd844b00060b04954806d00d603b41718175065a2e845ee84d882eb001412c823710ee0c1c154829701e203ac07682e302ea0cac9f28ba117ba08b2160c2a9000601b403580f101d603b400283a905fa096411b90af10ee0b0426386690ffe01a491a81b701262abc1ed82cf09c24f921edc66903061c943568444859f21f485542c1800a096411b8877215e0bf4154806d00d603c407580ed07c20f6c19582c127ca146c5d08ce9059d0f8611b88771e3e09b455781c919d20f721edc3bb000a096417e806d00d603c407583db065a060c3928ba1049a260426b43db846e21dc85782fd0b2e0cfc0e4845919d2041c1fb90cf13b60b3e55783e084db05ac1ed400380da03ac076800505c6000c184830302820964167826c8843131c7f542cf8cd61d4a136c4b506762c5c328414180ba07c40fa887f10d2485c9e086450ed5000e07583a9089601b407880ed000a0b8c14b82a900060c1c136939706560cdc11b814110ee0b043288219059e0b0409b806d00d603b407893e501d610641dd84f5000a01744d386af0a361d9c11642cf81d603c41838141255109b60018307052e03ac036806b01e2001412c81750776060c0018307052e03ac1d484190896)) (q (ReplayFast.packedGroup 6 0x182c96c8a7b2686106c97682570a420cc40cc8e7e806b364c01a4043808625aa01ac00503f206cc01d8035045604b45ee86070c1205c4136823d125e4ada11ec1f9007600d4115812d17ba06cc303860902e216c40028331064a0ccc497823c84db35ec95d8dc901ca234a11ec96b11a61ccc5838a1d03b22c2456d871b013240ba0b8c0050efa0ef42b385831dee151441691931fae0a0420d412d806a04b40b88257048a32c400281f90076394495b8805224a081c2f981b320123604393889f0f1e4bcc0a386be82e304b404b803b006a00140fc825106620c942a2840901824b5c98185b10ba210046c084170f1a05c456d8b090e6628740ec871b205d05c6616842b123104b601a803b025a095c12280050efa07e40d98e51100a449410380390fa2329c0e488371df504b61288545077900d60fc803b006a04b411e8257072e4aec40287830be63604136824d02e21bcc16f82db208a09bc06541718be609b41268783000a1df417685670b4623b445b817105be106c8224397a56e394211ec331125e08f2176c0051e6a27ea11ec00511a6287404c8db0825b00d40fc812d04ae32c401c823c81bb0374126423d8be601f472892b7100a36041368745010e0932110c8a711c20bdc468412d806a00140fc81b300761cbc198840901820f8c6588039210a101405d8079149e3cd42788d031b02287494487a280872b241778b06806b07e4728812d100a1e0c12b85f3006a00143be83bd06fe09b4126823d25a208840218d16844301f44d3822105b508f6830878507ce142c7d48af912d22bcc0ec91b320b64252096c03b066200d40fc8005077a04b43038567066608f42ee91910b42149c46b8e7f21020bb211ec5670c0e1cbc19880050efa06cc1b7840307f2124411e8e7f0ce21b242a8839702d613b47d68d8d05751b26002877d0d921f5a11ec5c90e5e0cc4002877d072618cc3eb86fb0b1608f422b403583f200ec7288005007200d412b88050be6440c7ea824d010e324403e8744806b00e404b80050efa07e40d9803b0e5e0cc494a908508120304202836d077a2d4401a870b109221aa136c783037e3da433982de825b07e45ee8005007609441988325038a08a41368011003a04b4424486b92f225344ec89748f1b22bc21589ce845708fc12b832504561e341144837802e0ef499c8ca8905b0ef41c98ef719563caa0fcc1f9241109b6453842b12dd049e1368c50806b00d42dd81270162008a415c90d057507e60fc87db0cd20ae2412c49d2551205e11f91228cef11144088676901b005c0b989dc8fe708543d2c00f25551e3e0f8829d006a11247958ca900451d4645b82da8e1f31a40b946f984ae0984068824c8ddb36e49f38e368d9742bc12d46bf94ea228a350c3170d7d1a461f085ba8c6b078c130460d8e820a2a2ddc0351a2604b407480ef089103fe8b5812d01fe13ca28ec33104c2120e12b80d1030911066c9884886b71e947eb41f9a41200ec0fc91d30d3a18ac32482b9146619a42db869f0e5a11044b889690a161b2c1ad444189764bcc39b41f980761a7431586490572474c334869f0e5a28cc30686a112d106f66bd80e5085610cc6e48a9515260fec20d414d88562df201dc5bb03f200ec002814d037a229c4b1897903ba1c6c1de86911b260dfc17982e904a24c344b989710c6a147423c8483188a047c21f84410ca6253444a89748a3b0bcc285850d0a3a475236dcc7d1b9d07e60a68691007600140de81f905ea232c36d800505ea232c52f83bd05e61cbc3be836d0856094455c85f1071e3cd42e491fc83f306f40a686910076001447081f90db710cc98f41f9800a238456189fd077a0bcc397877d06da10ac58f85f1071e3cd41fc85c9083647f201dc14d007627dc387814d131200ee0a685bb0d224d4c01d81f905e60cd45618a1512c62aec928815b0d5b0ca455841f992c64d4c17991d5158605f450a81d915860c9c55886a721122aea0bec5b703b21c6c2898861242a0d24406867f0dda20da01dc14d0d220ba417985bb036600ec4bc81f9066a2534356905d0db625cc37c828f1c820ca4370817d12cd1b6e394930d0cea1e0c79589b313361acc123844482fb05f409a89748d5b0bcc19a894d12f21ab408f89708d5b1ab470b84471d091ab633f86db0df107e68ea85b70c6207e482e82a11d0507e676f81f91c2e409462241f99f023a1201dc14d0d220bcc2dd82f50d5a0cd401d8a2b0ea22ca201dc2f505e60cd4515811500760bd45158115025e385a01dc2f305221be478381f9002600ec2a5878b1bf91be60978df08d5b0bd48ea85b71a322ca2348c70f0b770534904451d866a2532174c51d12f20ba44b2451d85ea27f225bd35b1585053634e93491f0e41740a684b70a3a394225bc14d0d3a41749a48691000a1f6c33286670cd61d1c25b8ab712c6232c04e8e5121b216ec5628335025e03044da45bb8b761ab225bd3490d221f6c33286670e8e19ac002814d0d3a18ac7c384b70ece3e643c786f9066a25c44b6812f0182253404e811f1b3d1e3e0028f9903ba1e3c4bd896d0b76143c51f478f85ce2b5c56585bb243d1d1e3eb92c08d23053434e862b1f0e4d2434889631582076425b87471566436469f8621158a16dc6908a3f243e2afc27a8ab72106264a3a3c9630d3a1d1c56283351576) (ReplayFast.packedGroup 6 0x26ca54ac8b7070127064e0850d09ee4d72542cda11bc211bc6ec4a7b8d5e111207ec0fd0941261e79584ca8703194416e40dd8702037204dc09b1525116e486845b08c2485c12281068497092c91649819302261a53cc5510cde491206ecde3262e17f406e801704291c1e379870694c31d04141476783b21d9a52fcf691fae09324dac38f0bf2105a47ec0e5126d058e0b180948c5b23f44da8bac8b2b165493e862c93eb106c2a289f49483326c78d49c79f1e271a51bce111db611bc7674a339e46274a23cc50b08f125563368954940f063c0c3852a80e3004c03841f9891a122c0fc4a01939e107247ec437087223f24f3c34f0505130626084c313cd242e01189cf1ec1241e483890a93fb34a491f466386a2162c84e8f1a88c7118c33149fb94f2143454249c7938e10c4774427984f210c461549f58832105c06d92d6924b24944cb4907885210ec48349d9987a10a461748d391a610ec5824999887210dc46f48579332215a2ffc5ff0889273e06b93e0938f3e3c7758c2093731bd42c245b38b66378a4dbc5e70bca2a9a4dac43b11ed17fe13a85fe936702542ef432183920c842cb49b19df60b82426c84d1ea9268e37b8d8c932b49748d9498f977e13ec5dd4987977613e45d7498389ee142c5e049818a1213dc5d8494f8de6253a4b2c16709d925469da8306929f1bec381863292970a148f587de860336b48888da480070c0400147078df61c0c3838632800f001c1434947a15e3bdc0cc493385f6119a3aec8110ab5084610882750d6608046688211041e3cc413a801700321d72497c013003a461c782492da09e488c5614919a6ca2c3246ad0c300cd233e21c88d4892b125481a855a914b14341e3408b811624b2451c0132061002e33f85610015227e139875091231b3c3f5426787c2099a445c72b000a1df432086471f9d1206240860a90f70e3c1cc84c890eb030405f801719e921c638b92fe90d7086480b409d813a287c04c88d4909300143be8481258120de1e388d0905b2304471906f119d206e468936311c5203626880348fa327ec5d44651837e19423d1ca2b05de285a3c7ca13043628623c6c5851a491dee46c842b16311d9e0ee81d311491d1e571817e8e7b392c7138e1b22aa3932387c2e513611b269c185788d7f0df400987d28c4b1bdc22d45e99af20a446b342e985d2297a2dac00f074515e63b390d88ac700644064521953a2a842da8a928a3b2c142db8b0889e309d42bc4397a49a0e5a0a4c3e102910d2e3978f34844f081c12b41bd86c23dfc22241b39d0a39fc2358e74823338b46d782331cf500ee113824c806b00ec01a81b3023206f434e8a9712be19243158d9303b22a842858a9d0e3e11e40888848837b364c01a8119037a087c72841bd836600d454f8253006a257c0d98a9d0e3e00ec1a5919f064a2a341a381bd0666093c5508a87261a1a9c2f38a990cba206c3fc91b306fe0ef21a5c11909d106f601a81b3153a10ec4644119806a04620d9c035036606f439593491f0e1884274834b06d113a66c98e508697001401d81bd0d3a19240d98601006a0a34198832510e221d44648a1115422a342f487e6837b00d400281b30696087c12b81bd11910d2e002803506963474548434b9b2600ec19882510366001401a895f1192076454f8a8714220d2c06483bd06fe39448cf8325261a2a3454c815b02761dec8d944919e6a11062158a94836700d42b181b284a7094c54842eda182263a0a6c14d11e107e627481c88367262401ac1b3006a00ec0fc869d269219242ed905908060adc248873d26ae110415fd3c304db10a44b741f99b2606cc01a81f900761a74324826d1ca22f74115829f056e4e0c424896512ee25ec2db8e9d057e3a9a136c03b03661a746c98649006a4dd401c837d0a3a09b216cc195018106ce0fc81b309e20b641d39029074e0fe49ef8d8085b307e46c9803b1ca200d40d982d90bb60ccc6c3843125a10b660fc82d91b2600ec278822b1ca206cc2b3803509221fc40f883f9278618e41768257100a4adc068820706de0ef404a802313663f5a278c1f91b2606cc2b382d9006a00ec24887f109e21be4312833306622e042ed905908064f0c31c8ba51ee6268c73f44f18ace364c0f985a319320ccc36886d911da2014728449184c20ccc1f3d05912a2096a1cbc783073a41142bf82de813b028404e88c085b3317c0d9cd93006a07e472881b31b0e08f674186031d0106ce16c81f9047a2f740d9803b049e0794192919d0ec50b660fc823d00762f7401a825b04c20c945d08950847b07e401a81b30076394411e80e901de00e416c81f1125e0bb412b8805256e091c1048207077a329c7eb93c30e9e328c84242ed849e0ccc1988545077a0bb216cc03b03f200d4728823d007206cc1cb8d8704ae201411b8783220621dc74185b925a202bc05b83fb080a4a4c3a2884512b60b6437d826f0e1d0e5e01d81f9006a0ccc198826d09c23a0a176cb0512d62c1c584817d143909b620281f9006a06cc2dd93571d0616dc424897a847b00d401d825b04c20cc48428950833317f406e417195fa04b621988d2806b00143be803b006a1cac3ed84810d3a4dd48e5812d25e21724305412d83f2364c002877d006a1f6c01d93750d3a192433486670cca3e1c240872b0e8e0df40078013229e))) (q (q (ReplayFast.packedGroup 6 0x1b41718805220601ac011912d01e203ac01d8d9301161d4432682bb066e15c2045c0f100da0b8c04a880505e6440c0358023225a022c16a80ed03061e0c1dd92a9035608b422241ab812a0bcc0c1806d05c62014881806b0046024c07683a90b0a06ac7ac422d85c620143c1809309960ea44dc86e903570db42b389a725a105b66748b23098e480a04ac87f04ae0f8417180f101d601ac03681ab25a60f5c1b480950e96008a04ac1ab10fe095c03583e101da03c496983d706d20824002939f00da0b8c07583a502da068404a822d0d7615ac65043d790fe0b8c392825912ba33142bc43a5803a21fc0d5825707c20b8c078806b06d2082421083b90d3a0cec97083d7074a1e040a387fd269910861b4842110fe095c857801d00da01ac07680f10572163422884f508c645349f2458d85c61cda228c0051f52192a0d5c87f04ae0f84036806b05c603c4075858d0e964e0c0d5878304b224bc2d3827308a124be12b806b07722b5434e8c0d10db0a7c4cd45a785c6169c39bc3bb0d39192e8f18af68b4f21fc12b806d00d603c4075858d0356169c37482e327060f843258597181a0eec9a446e98ab62e6c01d42598cd627c49aa86410c8e0ee412c458d90fe0f8417180f101d601ac2bc836925460f6c49786650b190da639b800523ba095c374850b06d225a42148fa910da3bbc15c43698af21cdc374850b000a47741b485b700ba076425d8c2b158e04e44d08a81022e2b641958a1a925f0f8407880eb00d601b400281830c920f6c37c8bc90046112415d832d125d30ae25d82eb1f96285c834833715ad21fe17181f103ea21a443f93832441307673b84691be5305e992899b2489304e1398a78979333a4045476d8d4e1c5427d8bc92059140602e919c89bb04ec0e6850109ba045c3b64c119f0e4d244ae4c0f8aca167c3f5494f929e12622cfc59f19a5303600e8011044627a2605c56b19150a862b28a7f247a33b41504c099b263922603c5a10ace0fe42ec4c058ace437a601cb7705752ff633589f097f70bf49854aff8dc62bfa5abccdf20b118ce3198b5697f311143f5905f1e7d0ad63c1854505692fde25192fd25512f961848be497e73e7c24e4bf1865a0c225f3c9d1251d2f9617992a909963cb22dac37506ee151c2da41e9891e07a25b0c54f0a92417c5b04be3973609725f0c48d03912f7e65086e497b70e5c85e4bc58e562f125eac36303911a0699e86830d023a3a524c30914920c0a5ccc1b902ca2e625e9cf41219e424a5e8d2dd06e913760ae84dc979f346c01a4bcd800a01da5e5c62b0d392f1634c860b0cca199c3eb4bbf80d603c45df4bc1879242044da836d0d712ee600289a112f52ece38f920a94f7426453d46c98d920bca4d0c1d902a61da44058535212a1c7c59d470f8e1e268234dc725276e172c34d4b75800a26a45f482eb17722f325b4c0770069043e0dc810e96bf36240918d548a43141c81e44e189c214822ddc0b70b752d165ba8b6916bd296e4a98a5b20ee29625a1d33309952d06217843717650506002814092fb2d0c5a08b4520d225f24a4c08712912efe5f2802296d310c45b44bb7a712398a5bac42f16e92ec636c86d10b9618ca5d4cb810ace3e7464c86ba96ab0f1c5aa4b75886e2dd21d9c493168e0ecc9c34ba594ee2d1c9039386974705dc6ee40f5a4622e045d240cf819e034c07a933e85db0014176448d891a34225cfc33504ad2e6683c824c972f1a749aa865696af20441d14939927228aa4e4cb5713910e161c28a1c972b3eb415d40cb8196251a5c9d31d1e552e468ff917b16892e3e0f8805900452e364a382569717421458e4b898ad64b8a098c4f30dfa04c25c3c20119a216745bfc6d90da2337c12385fe86e7151c1b94b7d848e34ca52ec7070941295652e843114a9147628e8a9096f70a5489e4b6789d61b448db431989fa2d9a0b4c339063205a40b683152392356a5bcc6fb0de228d21d7cb47270e0ebc53b4b7786ba095a5b9c5610abe3a425abc42f238d2d2e07980d104ad2d1e8e78e8c915b159c3c341df960613f450e41a783be22b2087c1bf021e273a073c1a701cd23ce54d84fb15411fbe3f788f2920f241c21d91be8fef2d545a38b570fee2d2a456c1dd1159279e4f38bb696e3231c2764b6f87c241f23aec3e10b3a1d725b5c8cb08562ae25b1c42b16412d76381921705c2050c99c4065878e01925a8c3e10c6523c61ae846691cb239447388f320a623c217dc34d05f632da540c6a7069119de37b8676937f19cc3af49ad935a26fa3cfc79f0df62a02034c9b300d12cde2f992d6963b0ed420c4b198cd60e024dcc6f3137112ce79184b2962f3d7c88392e896170b440e44131888a161435c40fd8262438c07e4adb849a31744f4438f871e217a4c7c65122e117568a185d50d1e1a242ce49839306263a518c35115b526464c88bd284f3310c13c45a78bf628c2054c3f30151036e06d906481ab02c4856403b81aa00ea125c5a7049522363be80051119071e00b81c68f3b2e7c3ce4afd83e2328a22bc54b08ad2b6e393919295a307cc89f4acb8a324eea0abc4b102ad24e627e8b34925324e421d8928959317f41c8890a957f404c35890870d512ade7598eab1d46455474a499185ee26421c8c391140123be90788ee95670ed420b47a38f4625324d9c1b7037e) (ReplayFast.packedGroup 6 0x8c5df8fd1083a0ee47c3410b8a261e5c3ca880f10aa1f9c85f84a31795035601d824f12c203b44af800512ee01b408580f101d6259c06a813e821700144bb8333021625ea09fc967129a056c4af896104360d34432896302560d040b1879b209225bc0e28e331bca3694301829502ee38d471b86dd1c61035600289770e3e0cd44bd875302bd0286076803b049e0d3417180f101d601ac036800501aa04fc199833510ca27dc174812b065221a44b0897712c625344b3815b0436058c3cd8239209208044b78a67038a06a44b680a11b49058e3c987b5061a0a3c11a86031be904fe06a803b049e00144b0897912ee257c4bd810b05d2058c09f896682c725ec4bc824f12c200144bb895f0216258c31885b710d20d3407880eb00d601b451c8327039225340a3897303a6144c2578a3e827f16dc38c85e70d4e067a085c5b706620c944a6896704364d4206ac03b000a058c17a84c501aa042c09f8331064a28645728a8d02fa2ba209fc03b02c60bd406a8ab1064e058c0028bc700760bd406a810b23aa27dc262817d1429042e19986ac81ab00ec0b182f502160354199833514290356085816305ea00ec1278005027e1a9c38880d513ee2f1c0d28aa281ab1c44353803b049e001406a8a291422284c0d2c5b70bce067e0d2867b033d04fe8ea83311459042e0b1815b098a4944002816305c600ec0d5833317660c2c127834d01e203ac035806d045a2cac131813f0cea051c3d387fd0215098e1778005233605f4569422d96560d1c353822d153a2a1c54c85e7113508b6353815b02fa2aac43087b9206d06ae0ad816305ea494455d4163800a058c0d5822d15862ecc59484bb1fa64cba116c1ab02c600ec002833316722a7c59e85b70e261de459441ab82c600ec1a680f101d601ac03681ab15860ba44478ae71472072409b8147045a0ca48ea422d822a073402e92a902a61da440587e6835700ec1928ae6835307140d4413f803a440c09f85030f4e1bcc42641a98046242c1e686512631058e01d816315ce0c9c515416381da00ec127834d01e203ac035806d000a223c59c8aad153e28ac19a8b3d0e26057c27a93e506621e420afc5e70b6e06a206ac3310075025613987fd08b5022e3fe890c807701b403580eb01e203b404a803b011609a417980051b0e201489682e302be25a406a89730cea3cac0a387a704c607243fe815902c225d44a686ab201a429c18740d5800a02546c3815f12f225a4036806b01d603c4076803b011609a4402912d08f6197412b823f0412087c06a80231df62bf4281894d12ea40343e1880f255217aa06ac96912f206ac4a68163077e07444bd85b7033e17944b783d501aa25d426f92d083a30cdc17941ab803a25e438c8969201a1ef40d5896f08360f5456489750a0a4b420d5c9790e320d1c2f2842310324b443558b2312e9057e0ec803b000a4e7c04a8d8703562be438c806d00d603ac07880ed01160d1c134880503a204dc77d81470ca22bcc32e822d25a22c8c1e68af515de057c35585e51ef220743fd8413236508b604a80050862361a0e8c09504d201ac03680f101d644b40e4816b05e62014171895b04ae074422d8a4c83a301b403580eb01e203b404a803b011606ac134912d039205ac57a86ab02c2286c02e8af3255213743c241ab80da01ac07580f101da025401d808b068e09a40028d87100a0b8c17b8721035605640db816b02c22cd451586ab201a1f043de87f90f660c3c1318f2b05ba2cbc32d86730276206481585e5163e42bc1bf92a9090d06ae17b806d01d603c40768095007609a40028d87100a44b417181c91df60b5c16881470356087c9cf85b907022c541e892a9166a1e1427b8fa883570254036806b0076087c40280f101d644b40e4814705a20b5c1348efb000a361c17b80ed01160bcc171939f070206ac59e822d066e0742116d2a91f51074649c842907aa2c7a0d5c0051b0e1c840eb86590f7e21043e08769100a03c4075912d0392051c09b805d0d4e40f49d5822d0f09022e0458ae715b20bdc4b3408b84d20bcc0028d87100a44b4171826f1472072419682d7043e4e7c839838106460efc351832b0356074457c8afb15ea022c50d41d185ee26ec59e8b35145616dc29041ab92d225ec4ba894d0b6e141c0e8408b8e3216dc2838f508077025440282f300da0b8c881806b04d2008c15f803b074e022c59e81ab15cd0afe15f8256835725e457c81d705c620143c18b2f027600146c3871305e60a3402e86a70cb21f043de87bf0ed21fe4420821f0b6e4eac868822d05aa0d1441d85e10bca1be40d58b1e868b1c4c0da85e30ae6245a16acb2f12f204ec308860f25521212116cef308ee4a9a045c06d05c6025440282f3220601ac13480230076022c57d82e3100a1e0c579865d05e600146c38257043e16dc11682bf033e2b6215fcc0d044609bc38186fd23f508b600285e10bca1be457781ab81264f0a0cfc6a70e32245c41a884f0c0a19fc362408b800a02546c3871900da0b8c40282f3220601ac134802300761e0c17b897b12e6197404586f901260afa045c3450e06178416d826304de259c353891710b61ef43da9027033e0c3a01dc09505e600140c1803b03e61be201dc09505e62014171803b0aaa152c44f403b812a0bcc0c180050df2095c04a82f30306)) (q (ReplayFast.packedGroup 6 0x1ec01d806b00da0e9c052811300b63952089c0eb01e2035407680e100b604aa06ac1f5226e024c52840a5877601ec03681f500d603ac078803b07c21d04011808f0126168c0038005074e159c64c8787246224344a78bc9057a22dc9aa8bf71d523a4c75882050faa044a03dc3a700da01ac01d800700f603541dd80ed01e2029420183f9156e04849048ea91d423a4c8aa8eb0824307d434e8f872692263c1528cfb0c764f9434d86708217159c07580051a56217c52340d587c602961ac807a812b0f8c1ac408b800a2a7203dc03b01da01b4002807b0776022c72b83e307e6372c3018f090d3a1b6c59c408b80f60f8c1f5407b80b60384076803b161e01b40fa806b01d603c466c8741004601ec72b8ebf1caa36a409080a51c4e1d6441880a8800f0354076806b01e2435c0f8803b01d601b4002809510ca1e44003808b0216093c1b0902b04ea151c2a88581071e05f47bf81370ca20c841c041379efe2c3c4c5813714223e942658ebb1b9205dc701413783e20cd419393e509ca2132085c06d01d603c486b879101da01ac96981f1000a095c9cf8209021606dc16882d70a624f94683833b17ca1aea085c1c902c205a2045c03b102e025443280ed000a435c035820f128e08540be8b0f000e03544c583bb1ca1001e07580f121ae025403580071e56205c10a85470aa2022c08381f101da03ac035806d00461184591837c81170eec24d4007a1ae07c407880eb00d601b43a08023011608542a88006811703c40a3808b1499025606a90d703e203c4075806b00da042c12b8137065a0cdc2b8813b02c605b43a08023033e051c04a8a4c833f08542a8860c82db0aec79586cf1475058e14d8f2b1f9104ee06a803b0776364c9548e50826f01b40fd80f101d6435c036806b01aa042c0f88497039200ec09b8215028e0f1209bc0f101d6435c036806b01aa042c0f88497039204dc115803b01da017400285470aa20e3c5c08b0f0dd6262412a885305d9042e86b81f101e203ac127836106660c9419890d5205621342b885471ebe05ac7828b0b1805035606a90d50cd6095c39681ec81ab364c11f80f101da093c09d810b00da01ac96990d703e200ec075800502c6151c2c08209071e05f458780d5092e25f40e4816d0d3a131c3e78bd9057505b607880eb21ae03b4127806d00d607c496981630b02035424b81c9026e042c01d823f000a151c09d838f02fa2c3c4be85830412017414f82b707763e1c96e832302da0cfc7b193e51fe20bb45c180a709ea1dac3fb40d5a5464d5406a89f082fb16042a78b7f1701058e11f80f101da093c09d810b00da01ac96990d703e200ec0758005042a19ac3a582590046071c0b18b57161e25f41dd937482c7156c1e9837c827701b403580f125a6435c0f880eb0aa215542a5902b042a324c127823f092e068435d833b0c861cda095ce571b52392c72686030c7d042e095823f01e20a34085806b25a6435c075806d02c6257409d87250aa2383c10a4163800a01b403580eb01e203b401d828d021604ac11f886521ae07c437d86f119423e1c3678a351172128c1dc879106862c3c85793e509ea395c72a8b5505da2e0c30184ab16b104ee0f8895d0e4a125c85a81a1000d04ae1468257021701ac96990d70402093c396902b042e304497785471122195a06ac89126490286335932106360c4c7a4403b85c6028401d872d117201b403580ed01e203ac02e80d50256042c4398a99014e1c7c09d8005152e058c19983311422118c08b89a082c72a5c0ec834d151204740a987910ed2202c29a8fb709ea4f94508412b81aa0b8c050803b0e5a22e402e8005165a04ec25881d9164e04ac199833506522b04514813f15ca14340a98ffd0e0104ae59d850b1342045c08e8a2906622b02085c2e30076028412780f101d6042c19a8331064e04ac490866b0e96305a095c0a105c600ec39688b902160ae4076833110ca0c9c19a824f069a03c48f783bb0d3a22f45ee410b81aa0b8c050803b0e5a22e4036806b01e203ac0858333057204ac27a81630a1a13f455d8887164a0b9c3588c5b159e3eb47a4416389ea0d344378a1514460b9c27b8a17144e2484358873f18b504fe09f9229142904ae17181d90e3e1cb445c805d0a6a202c3b4812b1242484c0a98a3d027e0b9c50a412b90ca1b841dd8e7e8217035417180a100761cb445c805d021616645168b310276118c5dc81171655042e23185b701aa076438f82e3014200ec39688b9049e0174002810b02562894509813b0962057c51f89a114320a541928a148257035417180a100761cb445c805d000a0c44095813f02c6128c25893230b822af20b1c1d9147e26843158921242504ae06a82e3014200ec39688b900ba001419282b902c62b7a085c5b701aa0b8c050803b0e5a22e4127805d000a042c095416395c2045c09d89a0827f045492c412b83b228943c7813b09620c944d08a3f052a2852085c0d503b20b8c050803b0e5a22e402e810b064a0ae43f3906f10162b8456f876902762fba085c0d505c6028401d872d11720d3407880eb00da017400288650256042c55e813b096249644d0410b822a37dc57f8df281ab0b8c050803b00da01ac076834d01e203ac002886912ee257c06a8a3906520c9c4bd894d0b6e10c44b6842912de042c11a82192036) (q (ReplayFast.packedGroup 6 0x36600b909901b1092647685b90afa09245cd827d0d75082e6fd8e051c0236641058dfe83db362c08981ed1ac118fe0958a37022611ac70441498dbe05221f0c3bb02890bde1f082f68ae30f842b8463b87c22f220d4c3e1035118ce1f08a068c630f845fc462587c218ca0f4c3e103d1183e1f08c0e8c1b0f8460845bb87c216ea302c3e114f517fe1f08bb08bf30f8435f459587c21652098c3e1026117d61f08b7e891b0f8424645eb87c22df22f3c3e114c117961f086768bc70f848f745d587c23bc22e1c3e110e917061f085d483f30f840fc45bf87c2268a2dcc3e10bfd16ae1f088908b4f0f84312459d87c231b212cc3e104b113c61f084f08b370f847ba459787c2165a2b1c3e10ac516661f08740831b0f840c643db87c20f6a11cc3e10471164e1f08b788b1b0f8453a458b87c227aa2bbc3e112b915ce1f08cde8adf0f8441e426b87c209aa2b4c3e11a0d15661f08f448a870f84697454187c2419a298c3e119cd14b61f08cec8a570f8466e452987c2324a290c3e113b9141e1f08afc8a0b0f84422450387c222f227dc3e1159500361f0800c89cb0f8441044df87c2205226ec3e1102113161f087e289830f843f544af87c21f7a255c3e10b39126e1f087d2892f0f843e7448f87c21e42243c3e10ec512161f0904a88b70f843a1445987c21c3222bc3e10e1111261f086f6888b0f84377442787c234c2211c3e10b1510861f08542883b0f842a0410787c2041a209c3e10a5510461f0852887fb0f8422443d787c211120e4c3e103910f561f08d0a87a705749e743d187c234d21e7c255060d0f161f08be08773091c12b43a5800a291a06fc3e12272037c3c843a190a22baa13cc279000a24021b1c36306110e461f089ec871f130461142a187c20a8203dd0af253601ea1c4c3fb253100c62b78030839f0f8411f8f7f04ae0d7c1b0806d09e1039e0e781810ee61dd43b4875b01ce054a1c0ca2901322a721b4c00723390d6634093451ca10d4e0f1830286a325c44a6811f12c50d3e4c889ad13e50d360f88fbd0be629e42fa43458e42492a1a0c4c707790c8639590088637306c4e684bb06790c464e784188417166c1058f0b08990c3e0028976825704ac7ec847708da3b42186c00700dd06f692f81bc85ef0014141927d1296041469840b9808a02e2177c9e3168d08d600f8234845b155411642d7803e1ba2036c1b900d908661a78fd08037006c10c42d5800e2632167c00712b10276285809c855f0abc5e742bf80a24cb215ec00703090a060038592838700140e142738a9627f20e3c011038d09be1a8845a84d348ec1c042638cde198a12cc56b223d06f61a681bc84ab173c167423983c2414211ac017164508b62ac84568433003c1c84217a68e3e22102c55b079e1a1a100c433086223dc0028bac813b076425d909481370274508809b119107ce54281f3022611b46ed41f388d611dc6ce41ed88d635720e2cf8b038a37e42368e7c838b11ac23b8dee838722b410081c319321b6436885a32292001c2d590f703e646bc41980f10d5e2ec447684588387080447885a3038622b42e985690402001c87b8f4d0d3a07148d78833273e03c435481ed06260cac3648be68403070c0358257038622b42d1806b040243dc0f98243006a159c64c8cdf1086472c18342018b4616ac87b88ad038601ac1008243006a0c0c184866b19be06141a14201838607ee0358256838b168c003824f2361070e45681c30ba607ec0e282430b4607cc1008707099508061a98cde83f7070c7a685a303e607ec45685d3123907ee0e181c504860d4c3468cde83db07cc8a4852d17ad07160e190410652095a0e1c567193106ee2b38c070c89057e389815e835710dc54141a9800a1cb484d869882fb05f44ec41a1800a06820d2c005000e0686958819f800a10dc6804141828229b20bec427086e31aa0b6c5670501023e1f08fe1047e16fc40b8257011e0b2c5ea416b915e10ec4eb416382c605a620d8b7682c700d42fc93c3136a01da0b0c99911a504ee2b285d6826f24a4285817482573f6451b41219b260aea05cc07f004e039405c91b48227364c6fc410b88562c7a075c6a509f60d2206ac56500b2160c1d1848f074244740f8868f0b3a156c30c904b0bfa151205cc7c90e6a011420780b9071102a62ef8a5c814b25ec56b82ef1679025613082570be6093203dc41704961062036c1b703763382035c35d0069016e002864a800f23c4003403b82d61182003c03b00da016c00383bb07523aa4788852f1d55001e01d800700d6016c80f8e1a80d70dfc02d803b01e203ac035806d000a01ec0f985a307c202541dd85670f0e175c2018abf014a0dfc6c7800524123ac475d8f73081e13dc58d40a5a692170a04ac5a303e6024c94d8ba11186008c85783fd020e355a03dc095074e01ec01d805b203e455472683f9012a016c1bf88830215025604a805a80f700ec02d901f1c4d016e01d805b1b26395a02dc3a90776016c003803b01da03c4075806b00da0e9c03d8d931c7101ee05283f31b26392c06a8e1b1caa180c2af80a900f6394206ace1b01c2395466c8e511c4e04ac0f98093004611240838de90386393a052cd931b5101ee2bb882710521cd439c84111e79016e1d4803b01da03c4075806b00da001403d80d500b60f8c4568dcc80b7) (ReplayFast.packedGroup 6 0x180c61080051221141e1da8377001e0dd42a383a309124c1c98d83711ade0ec473c4505930a0c2224dc57f0c0e159c3be803509361e2404a80591965126e51887f5060d0b0e30386090efa173c1b785c90f52126c161892b0efe0cfc14b8c0d15b6426425ac8ed1a7a0c1a24dc3f908062222161c5a708920b0a1c4c039071100de4f2803686172484128856b06164e8224bcd931bd1118636a83d6883f182403744158dc605b21efcf15081e4ef43e643dd825e044a1e5c63702250ee61ee8a62875735a482a8d58835706ac34340cf8f5605b2044c3fb0072022402c858303e2421405f823901de033c28343518ac2212a1a7c42b069d0c2e30e8a7885af132c01a41d183a20b8c12f8bfd066a0cdc2bc41d1866a0742113c00f002e089c3a2423b82b6086c11d42c58ba6172c29442a586120c0c33582cb0ae612d2143ceef04b509ee7eb805905d5086610c80ad01660cac2998efb0c2504fe09f83508417439c34e41fb86ba0a5c9e340498092107a0ccc0050efa242a082c49b0b36122c082413588d611b408940b9875602e2082c6b907ad00fe082803f0c3a0a7c8f886e10dae1b7c36781f50ad6066432a8007026a456c1438f4117a64d04009801d00323c24282840b092e0f748e5866711d60ef209ac29f000e187432a81f50c422e6c0fd41058d9e0a1408286d70c4200fc30e864703ea2e6c9918256820b0a14323861d053e3c0414340c58a0a2f7201fc03f09a2187415286d70dc200fc16281f504161b3c264867507ba2e6c64d8147000a0a7c349917117b64f6413a810d018a118201fc2a50416187414f91f10dae1b3c0fa81350a0a03a416881050f1600fc12b89bf27524d1c82641358dc2082c30e829f03ea0b5c14481350026007413d904c85cb093c19c427b8dc21b7c13d42d7854a0ca4003919d0dae082c36782850c421a4c1dc9170818b031480942c58c8e1342152c6df0331082e1058285853e1874826420b853e43cc19490f10c3a0a1c00990fb050a1b7c18982c5161e0074197830b0dc22f4c7a082a50d9e1304055849704150b1614f90f3065215e2142c61d053e456c8f886df0a0a121a0ccc487053e1b8430e81f50ad606641448285026a004c00e865504f73c24298840a833315ac30e829f03ea06647de856b258219520ccc61d053e066413d801303fa0ca4189856b090e1b5c36781f5058a0f7432a86311e123cfc34586690b5e0f2c4778b0f17ba0b9447c42c58c3a0ca42b581f517c5066630e829f050e15ac24386e10dae07d40cc840b058a3ef434d42c58c3a0ca42b581f517c61b8430e829f050e15ac36b86cf03ea0f7a0ccc2d7053e0ca4189856b0c3a47c437086d70d9e07d4162841504ba26fc0cc85cd0ab618842d79233118d10562b5829f0dc21b5c367861d03ea3ef41efc62116c223b2162c32905890b5e194856b05ae0b1616282d305a2105216bc3290ad61b5c367861d03ea0b5c2d484dd0ce60f7c2c245a983ea18742b5855b0d9e1b5c16b829f06521b8412e8fbd0c422d8216bc9bf05ad121e24383290dae2d3a243c61d053e121c45182888ab309d47aa45318dae1b3c31092850b51125e30e81f525ee3fba243c61d066e097c82644158c3a07d41ee82df1f7a190a06ec6f901ba095a1facadb04b508e6074823884bf1b7c32086470baa097a178c0050efa3ef212fc6490d9e0bc40c7818722721c941ee8621065e191c12f866927ae125c8e581bf0b5e0904243425f866a0cbc36785e50c4a0f7417886471e6e063c0c387250cd20fd4324807d0c4214b45d0825f001a2e241de800711de2f741728b0e801b00349a1425f830e063c334825f082a0034298425fa5ca097a1fac6690c9201f4333852d0d4a18b4536855925c90bc617886490d9e0f7403e852d0c4a1794370833507ea1a9601a800704c10fd63168a6d0e76034c83a42f18bca1b3c29687250c920f7403e86210cd20cd435289f90d4e0b961fa82f105ca129438746a79a8a39543018e568d4b0cd46a28e811d06180c4d28e508c4b179436783350c82191c5cf85cd0a5a1a0413080ed0069179636786410c8e13042eacb9f0b9b08dc43b8b9a8b67004479243df9f7a09721eec6d70d9e0f5a1bcc9010ba2244a06ec5eb060d01be30386d10b9a1684002877d0ae62d448e5806f01ba0de48578b7707b903762e680050efa16842b991cb0da22d4426580dc87bb133c5b443798b9a00143be85a10da22d4437183dd0b6600742cd40dd80de173496e406f8b9a00143be85a10da2175426e85e501ba0f7c5bb8011002e01bc1bc45e58dc61b442e680050efa16842b991cb16a217542f285b3219e032c5bb807306f300143be8035076a0de400786248d3700143be860b0baa05b2343c8e9000a2512340cc5f111519ee30c84c48cef0ed481f466f8dbe1ffa331c2e325a24e344d5465d83c22d2a32dc80506620ba232cc237057919360278a00857b19345548005164e0af42188b0c857b0014593897103ae402c3e1880f086e2c043908f7301a20af45118eef20320ae46618b248ca3078400380b716950bae011845518b50b9617589af05ca267a294cd110a510bae17882eb17391936578824f155101168bf80451975192e55288e688e7307423284731bdd190e123825c8c7f3adc05c8eae825718fc0958e0b022516e66cb82331bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x68c0bd41dd8a1a2ca20edcb2920d225e20aec15d0e46001447081dd05f63ea40ed847516510ffe00288e11f5210e42158b07163e17c41e48417071a4aa2167cb3915f227ec21d88e108623ea43ce84a313a24aa421482cf163d0fbe9368ab487bb034c0039011100642148ce43c1882601d213bc27721710e8e003806a872700f42b8438ba70e2c3c0a58218842f085c01a407386e201cc01a426584ca159c1a8838b06e24de400288d68717159c1bb8265000a159c1a88b770836235a1bbd2db00690dd61ae924e84cb099444183639a5606ec5234265980e096c20d8996842f0ea496e4087810e4a0a105c01d010e27a2038c2911b4d01a63338a4a80571c949db83d6804b151c2a88667172d00060128ee50782000441c90e1077600ac1bb83f7240201a49e18073082d01a61e080691dca000441c90e124024b041dd8264805701a4772800110720eec87083c1004a437c98d85470a9215349008ca1042e00ac20592c100e20f241324071a1be153498d83bb0ce2099403880190c9901c648583a300e100ae6d9802b1be501a67728001180a20e2000c4a307823b94105869d004a000478880070ad64d247c383b706c61df478483f9082e01a41b2837508e611f48bb43658c363c32034d3c50c7a3264034400189460f04772820b0d3a15ac1b283b706c615d4003877d074e000433c839307ba157c301861b0b124e8440f8735071611ec4fc420b8782128c1058ee487bb00041b2837507260d8c23e855f0c0615d4641838a87a34b940d243c58ad6187417843c191e23b921c9cdb7005637da1bacdef005636ba1b2cdf5005636d21b1cdab005637aa11dc7990f6608ea1a8c5a10bba107c2ec43478d121a3c5b743118cb2095a186c5f30be24862182c251064e0ad2055c0ab07b90bee38b88590d8d0bde17b80d10bcd0ac65c8919684a7001412942ad800a0ea46038d8e853f105c18881010c5109960d289128327013403a4049809e01220c7c29f0c3a00fc32b4075861a01d208ac1a506ba0ccc194833503ca093c0c78729148e101c01a84a3038603cc8ce80c703260bdc09c8115144104e61878ac115562b945698a9d043609941738e9e822b074c214899312de2b745668115068e056c09c82e7203908464468429110907c62ab854d0bb1064e3c18514831f1ca40f8818f049e079419a86d1170e084413a855909e23f9c81592730c71063e0c781930b9624920c9c1930ace17620c9c25b048e07c439485d30ab63d641e8872904b6091c22483350dc60ca41af8563180e32320c7c5810a9e17d206fc6cd08c1000e0c983510562000c30388f1077a063c37d80de80070ab42b383d9170248f42eb8a7f031e0ef42338365000622c20c7c52b0995037e1a88193007a159c0b6877d055204bc62982fb0c0e18249bc835d031e123c19d80df048a1e3217dcb6f06ca0982158c35113de064c62f803d0ace1df415885c90e0e0aa407e42b1807a159c0b6877d193226cc3ab836b060a2dba0c9c35118be00f42b3816d0efa0ed415881930e160e4c17d93770cd232641ec89b317e50bee17d860906d50bee01e85670efa0bec25583058cea0aa418242fb8bae156c3038449055225520c9c35113de0ac41da803d0ace1df40c985c90c120bec8588fe105520d8c24742b18562140a17dc1930c0e0d444f786090b7e0d741da816d0efa29cc12b82c3012a3fdc28193a70611064e1a883b50ace05b464c83d91702175c6c68a730326096a001c00305f50d461ae8b5b0ca21dfa197c14b06a10a4e055812f092d0a2e32991ff0225061e0c3818f039103e607c8760843316e46fb419181da137a0c5c129033905be603853d082d02f6275906b017902060568efb0b1900a61b880810a0e062c0b79033007214c41ba81bf03220fac784837121fe00a42a5848d02de0d7410c85c306820c1a10cd0bd19e5062e1f58531007206540c88375037e43fc98d8f090a92152c2a6802906560aec53285990516050c25e81bf06620aec1688094826b0f5c18b8456805314c40ca8531010243fc2a48f4f0a9a152c2ae8c5f084a40cc01c8371031206441ba81bf078a2c741e081351d1207141ff8028826b06240c88375037e0f147a78135038a0fbc1ba81bf1e9e0ffc6238c3f031613542078e5c831706441498bb71ce6165c18b86030d860cbc1938219031504d609a8e7b1ce213541f28c46826b04d429943c1a1fe15240e283c08a673b5423b8e0c87833d3c5d78bbb176a26041e08e6c8a6302041b880c10a0f4acc1d24425810245721ffd17d0cb233020c5c93d18f63134212937918c10206040819b03150fce46b937910ad0dae1b287308317030401c8081031602040778f2901d20f1401c83ff272907ae5908add02be2a9a061d36b12310206040816700720dc487f8c5f0a9615340618389017e457c38290230106293c31a83c48187059c07480ef015a0f14835885d16e1020601c91a30182030c939908501d203bc0428cfb0e0a188c1e240299ae637cc0148e771d163a1c7368e311e3239841b580f90c2215d404081eb1f190dd613581910b390dc61da9029076a0fcc1ba8371260e39ea051c0e507e2028a1b8c3b506e10fce1da84890b690e8e0f093e4825b10bc0964375876a4c1c819837506ee0dc498d8547001e0e8c24485071b5e35bc73c83f301ca) (ReplayFast.packedGroup 6 0x140f2824f0e5a24840f8832706620bdc09c8993107e4dea0f8c639006a128c00286711ee614ec12781f1064a4cc43ee81c483e300140f5c867035310a40f54021804207c410881a90e4a071c2e585d3030600149db891d0a52164c3af825683e3060c01087251172071c2e585d30dbe24749008bfd0aa607c20d4c725030622e40d481150e06199c33581f185424b92010c1f10306071c003802103ca045401a8f6f0996100499341f1873e071a010c183000e008401a41ef86de08b48514021800a132c01080d3180e4042010c1830996092436886d90dbe071c00281f1069e12140f7802103ea09fc2e280db132507c636886e30996071c00381c30e0635341da83f9080e404c1b4863909420c8c93a81f084931b4436c81c70b96174c0c180050cea3cac3c1923b0ade15cc7f28339062a09220f8c1c7000e03d448641c7800a07c40e342a1800e070c15093c3194a3dbc0f28b8c8543070c52f811504ad071e002836283070d741ce86d10db2070c00281c70306037400284ab1a560e740e3856f0306106444e86e30da20a8429586690ace17642d08f0d02560c42255c39d038e15bc0c18419113a1b8c36886d9054212ac183802b0a5619a40108887097b166c09544ab873a060c0e18005059a1be20e3c419073a1b4436c81c306120c0c19c85050cd612ac2e98257095208442f581c70b9912ae002853c88330e741508005073e106419b86d90da20c24524853d0a55106619a839c873f0cd4328439d800a176c1ce835d0ca10e7662f8005000e070c31c835d0ace29fc85540f5800a159c62f8c07080618e407a42a18dbe001415582a085030e741cf85510fd109fe96f833727ad05ee1ae849682df076429a8f5b0f41036e6a5828102f5035e3be8567180e106c20c841702de136406b87030dea48f41b7893f0efa036c01184cd04fe1a6495484cb09d2097419988ab08762832252d1cb0d3d124600292a4871b04fc10c426384c64dac19a8509062210cc46c42f5a41213a216ac2f50191098e1f182c883bb211c9508033009a008a045c4f50922022c54985190956025c0ee88c9000a2a7429d843720320f246c793d301a62a4412b901105aa15ec0f285bc83bb2a8454b808b152628440e98439087611045488a9d079207744da93790be20dfc1c68a99094a425440588130ff21f1433090fd15162a3c39782630fae3cd2255caa1152e28444af8117013a20243b88180811710cc218808b119112465088a9b092223244af8a97000a2a7438f811709763edc404877114091246248843b1539124629185250ba21c9c248448d84be1c9428f8697276e3ec2245c805060e13a2240cdcf0c7e35fa23ec683019111ce03886ed05224fa2230c0050efa1cac62f8480844f089c3d3445785f600d2212c405084904560028114833317c40cc408f8b46023a0f4c6fb03d110be0768f70846b004411a422d8cda08b2105c011041506b62b5923280db06b4036401b8032006a186c005061909ce2c5855a840b1f2c10240a185fe02820e3c55104e5007e00f81c6837700140dd441f80662d7a209cb6709d90ffe97a8b1683d31bcc0f443d58e4a2f7a1a7c5d30bfd07e60fc83d485f703b42a042d3869e23fa167cb811f2904d64f382d302690a0614882951bcd08ee9008bc4843718cc3d241dd879227d20edc2bb16d6413c0bdc11318120a3c6a541718c2e19ea0b3c5c1000a1df42b291450bba183c8b3415d89161312096c171025a233a037c4f502ba01bc0bd816703c22cfa0bdc06f000a05ec288842f14a905ee0378005143e29a428689c282bf111496c406f82ba09e427a89c70be2057c358908100de1b7c8d3406f8e4e01bc372415f82be10e42198c250a16306a0afc15f0a1e10bc48d415f924e142c48f415d82be00140ae842f086e29aa0afc15d085e10e449184f7123d05760ae8c1f09ee306a0aec433086213e448a80051871042e1ae8b0e80e336a40388db8819305ec08580c915f20b3c0ae8005162a10cc47040c9821605ec515815f167200144708a9f013227ec1288aad0192076c573900104761dba0edc1dd02be2ce400288e108562c7c397825103b6057c59c810b167a05ec515800511c22a7c2158b1f0e5e1c548398b35083e2d920eec15f1672042c59e817b145600144708a9f08562c7c3978433162a10e458385f10e2a108c79a85b10fae2d944da83c91669076e60c8f3482bf042c59e817b14562a7c38a89fb03a616dc21884d7086e10a458a81e5160e2c7c140824f000e034c7b78949155a025c05a815f19c62b9c59a93d3079241cc06d91ec82bb05ec08589fb167a28ac0ae83ff1669042e0bd8a2b03ba042c59c84d703b6042c5d98b3902f628ac0e9821b102614d421484a313a24aa41ee8b1e84371f14806832915f1076e0858bb302f628ac0e98ae702b62ca428689792412045c7e1410b800a238408584331629042e00288e120c6042a0bdc17b16720014470843308562c5458f85f103b6418459e41db8436076c57c417b843618040bd82608437086c58a843302f6238210dca9f111e05ec47084d7087210ac59c8b07163e17c419a8251064e0cc459e8aad15ce2b0c10d841317820bea20fc5b11e69104e59e851b05f72cd4827876c82f7001459c8437085210c45838b1f162a001c5044155901620243b4877102aa)) (q (ReplayFast.packedGroup 6 0xdea00fd3b31cad004e2b390df002500561da801e8027002c08280030756005420183f91ada35646bc8d7300fe04946b78d75080635cc6ac847707f235b41f1800300c20e9c6ca90d30912004c0838aba80c315846b4867f024635ac2ba8061222a163a091c3b5160101862ba840f00c206d2082c0150016100c1fc83e30ace000c97183a7076a35a46ba8d6b1ada35e46b9867f0ac215d403f840f0b1e207c39a87c9070e0f0c23d84d309aa443c6b740158016101c6a7400b80520f8400581051e221bfc00a8d4f04ca05741f481231b09041600583e104ca00a41f5810507e2353a082c0290ace0df40058015083d002e1f5802906e227bc1f08265020a002c7728db51b56365c6dc88c5065d002e0148265020a27bc1f4815d1cde0054005415d8ace0d42082c0031b520fc41f48e53082a393200ac56706fa004c00a810503d645448a2845f0b3e05720f5c1050ace0df400a80130e4e171c30385f90b361ac45a841058ace0df400a80130bb6450429e86d90209002e7398e69001637b208ec11d0795070e22d812a833b13a458882e88023005c0088074817f00e405f416994ba132a09ed1070996459c05440dfa02a3532047c003006900ae79f80de803f1224140400d8d2a0daa001cb77005605a4001800d076a42bc46b400d8006070c478835d02d20ef430485f30ace00ac1a8919108360f5c24d81b90362343c00683068007070c2e881690806000c1fc841b080e182447885f306ba00ac678813d05860cfc1a1808f048a404c155801f0ce206741ad85a7077a128c0f5419d8b92101c1fc836f00561df44d9819d03dd04f60e185d102d2100c00185c9080e18242f9835d0ace00ac3be903b03e21bec09e819d093a1124851419d8be60ed42638459079d04f601583f908361dec01581690ace0d740e188f10c120fe420384030ba2172400181f10be604f41de835b173206740d8824d21322db400e82ab097904f601581690ace0d740e186090b9207c41da813d04aa1adc35a81ec827b05a425185b10056159c1ae81c30c120fe420384030ba2172400181f10d46106c17181f303da25940d3843f03ea2d8c487894312060d5c92e813c83eb142c1a441ed838618242f985a703d907ce195831d06a606720f6c1690946070c2e884030006101c478835d00560b8c19d82ab03da07cc0728937106d07c62f9877d096907ae0e28fa9121105a609683f902d200ac3e841c386ba00ac13040dd886e1cca015c0dd03e200841ae84670386001431c8b4b0df206c40f082a5052e159c0fa86d90da200ac89781ea83eb2ea419f41f186ba119c0e180dd03e2353412b863904ee159c2e641f186ba0374233865c81bb0084658402b84ae08dc43b802b01b907ae37c857701b904b6096800513910756360828a839b04bc4548496838f00a41de41a39dde095a02fcb0111b2017c4b841798d5e182a0b7c1cf17b902ae15880aa82b71cb425241538ada0a8c8c44139837206c4272410387f6105a073cdcf1d820fc424040cf8132040c0738335000a140c38e823b0d3a199c3328897019e0ed41f941038132078c446810306ba09440fe813903120bec03580990e5600143058a4f00fa3cd42f7920109e200a41e283fb0072302c1f192450cee0e9c0a9873c82730cd4081835d03fa0c9c09c810b0e563cd4002830b02a72dac7cc842b12de0b9c566413992be2a2454b8aa103d62a32081c32703c609440de80a10cd2178a073c2ff1991038e09c84ae81332a744bb80e301ce2b04593809d10261f1485b8af710121dc408188df03d6026457283271451039e071810311be054c198832514520e04572815b23a605fa04cc51701324872071c1531676068c5148b270a1a474c4bb81170206237c0ea832906662b941c08ac102b605bc99780e702f21b9c5d9876f01c62b4c17f866b20f5068e081899c82a70984081ca9d03e228a40e38b3b0a2607d40a9877110120c3c0f88a29039a071c59d810315ee425425184c307462c120a9c1f102062bdc1928a2f1582093c1878a29039a071c59d81e5212e489c0c081a302b22ccc04b86bd06ba0d8440084f10192474c3f3924310160b9c3b48ad302a619ac28082de83eb040c57b824f1556071c59d81f114520c3c572815b218e1edc3bb900f164d07c60818af7064e071c572833115822cec1878b2703d718dc93141c7861e07640818af706662b0454e8b2723a60cd4514850d06522b94380816f02b61dbc37387b3206e093c5554103964e0c3c25d81031f9628a2081c30f020607448348b3a82070d5444681c709ea098c285850d09ee2c4c59d8a2916660cdc0f080b71fe222542d98b4b2272040a0e3d3b9061d06ee0eb899522d9060e2a485550b42136209cc283061a179a05cc3e9017104ce21c84371175041e8a78b94805f00bc03a8633026503d64c484e880934a6c93d804880770724083803a80b71a7406440218ace0014010923d0bae16849e18007030600d409c8bf51f3a071c2d88407076a03d4003803509962e4c25183e3074e06ec02d8671066219420ddc92d05d2120202dc0050a763ea402d824f06620c940f541398042060c0038005006a04e42b283468273001c0c18035098e128c00280211f3a0f640e381c30b6232842b3840307f2101c1b780f50376364c2eb8f0d0272194433884508273) (q (ReplayFast.packedGroup 6 0x4cc0b5407190c61b2c1da856710c61b2c88b808e805f00ac2c8807f00e21df401e802f0ace000c06b800b076a0fe414f88f90b9208ec62980a881af00ac2b38fed00fe000c038802f020a0fe401580030d3a16444ff802f0ba22b0c09784b712ca13a44c1926880ff45640154071805600848ac402b805e000c01582bb00d2035c03f807104ca2d04100407180d2000c03880d700560aec017856707f2172c06c8ac3240224749e1889281b301a400180d700fe00ac15d802f0cf2282c03483f9000601c406b807f00560aec017856714da000c0c98e5480e301a406b807f00e1035e06c8021000600ac15d802f022a0ed406b88f8822b0364010800300560aec017810591f206d436540d9804201a4001802b0ba2002c0398b5280d3000c01582bb005e01a405c816d01b20edc9bc800516d5036603480b9000600ac15d802f006a00140b683b526f2002c001823b0016101c4658013125a2ae40728ba6817301a40518005000600ac15d802f07de004a051c00500062da2034d059000600ac15d802f0ace3e741ec80690146191453640a380d201c6001802b057600bc31640698bb6100c2b383d914fe3e7482c800300560aec017802106de23e41438f0d020900ae2b3800300e200843be802b180e164c36f8bf50bb648f464c84c10806101c1b78b1900d206d41b283bd059e2b6c010825a80d3000c015807101461b7c0108bf500d222e43968929120e41a445940a380e200ac36f859300421df42b3800302762fd491e8183098206d2034c0710056008482b86df00e200ac010800317ea01a445c872d18023054216890e80d300ac03880210bb6101c603836f00062fd43be856719322c642018593247a13040da8365077a0b3c1fa402b80e200843be85670006181c05183b5005605b40b3817106de4f143038609088a059c3eb806909821a8c20185c9082e140c62f84a30efa18ac2b380030b62073c54a80b9229e00641078251034e035443881f5121103565b188e2817316c405c8331064a118c4168767147e2d8a05cc6a30efa095c0d380d90e0a3dec195846306cd00ae00182030b8e00aa051c0710ace000c10b80210efa000c2e485d111f605c2038c0a300e2181c30481490dbe11140f887d70172035407dc16d0c0e105c00287d081730014034887b0fa1028e36f80710c12181c22280050efa000c97885c911f6072a03fc0030ba205140f8803480e3159c0018fbf0dbe164c91e812517e900be001807101b60a34017866e80e300bc146866f051a16444ff802f0ace000c9bd807100164b8c1da83f90042035c2098929026e26744e04071800645640da828d0b2200bc8ac8c07000600843be869d007a159c14f8359126100be002877d051a000c3038609005e111408a826722dd00be0028601051a159c00180db13fe164408d937b07c60fe42038071005e028c1488e8f1cfa39cc30a80fb09aa01fc05c844f07061fb440f87d9089a0f0c29c853f081e399c4ef91171af102e6146800301b6164405182911cfa27fc9bd846522b206cc60283b50bd202e4733402f800a046c2e8800301b6101c03889ff051a16441fc841326f600bc47e8d688237000c06d89ff26f6099416c83f100e104563048607051a0962051ce45000638e405181510236172c2e983f9022a1df4145825d123a30242a8867f0db21b4449884dd09b104560a8811b07f2174c05180031c721b7c0108003181219fc0c9811514e22ff45ba41938006363c20d93c30a8a1c0c3f89201032509760a8811b07f2000c3718e430ba6028c71c877d058a0a2c604867f1262106c12e833506662b0c29782831c82456401e8eff076a0a7a145c6df0237046c145915882370a2c08d81511812379c15084770806390a150c003057638e46048de716f61a7406d8bab076230146b3428b81460f6408d8c0902a2000c0108567080648f4721828b1bce0aec06d847717790a2e0a884031c860fe401080031c72302433f80a3051611c42358e411c7e30141da8ab31b1a0d04498428b8042028c4e2411b82a2046c2038da68237046c6f380a3056e1ffa08dc28b0236359c2b291168237028c0018e390762052c08d428b82a238ec1458d6701720fe471e428b980a054472084030a5e390a0a8c265014605446d383e9180e38f20a8c3e3000638e465880210bb6074406040a381460a2c0a88e428517028c2b3826505163c9c6d3415184ca0a2c1f28da7194a38f2051c0031c72101c6d383e30ba2100c72183f91c7a028c6b38c050a5e3902051c0e500fe18041d880b91c760a846f3803d01461d2441180670a6e054433f8e410cee3022051c0e5004e001430087e50eaa10f4051852f081a144c72083b514850a861d880e5004e05dc0a588d501450a2e14583f10dc6390a145c16d07d238f2141c0030dbe036a08dc5671932176c71284070806369c72180e511aa046a140d383276909fe01983c084c7088c30242558cfe0322124c63b0c090846194832d0a0901161d78a77270e01145a341f38b0e03220f8d2f10015057e77b82090be61df426484d127be1694190815f24dd07b6001832082e3159c327817117e902a605484ca83d7160415f41b5876e00d20c9c2db05d105e6397817882bb00cc0c94125898200d2091c2b70a05043e04b80e5270d041e21b8a1c820b043c52040618f5a) (ReplayFast.packedGroup 6 0x25c1e989d5251248746184049847219a41cd9234808b034c94f4021800e03340248005013200d42518437004227249588f6f03ca2bac12b8fa92032077a010c107019a001c01a8049004201cc00280990e3e10a431c919d094603840f2824f0392109c0638a21136e2a9c6c983b51ee6044c7db809f100e21ac0224107800e00d40248005013210a4251825700c228845778fcb1ee503360028099022a033421b896a819b001404c8049022a041c04b8007006a128c06689ca822b01240038035022a034c5c54115800a3dcc04b81138222001404c80491442001c01a84a3019b1c7c28680cc82230014079c26d013103367e9921c809303cc0f08007000a034c06880cd148e067c29d80b725622d2c010839f0662264c024844706da46041938229021611cc1b08390809300140698a47033e4ac41cf800703c202dc5a580d10e760c9c02440f383c2001c01a8185005203ca082c06f0635020607480808207001c1d740fb8ad6441c8b3816880ef001c03b40f18016293a035c06b1a8a0944035835d011e002c0028333065200fc36780f11e920ad408192a10452132c06b80fb13ed040e128806b007e0d74078833306520ad43678f4905ad03c6005807d06ba0cd4393825100d61b3c1948333011e00143be800b08220f5c0de85ef1a2203c207dc10b17ba039e23e8b4680d70ccc0058329000a0d7c19a80fb00d6039c79c835f01f601ac13f81b7001600141288b7716d20ca419a80e7076e1df40ee869d09c601f424c851905be049c0ce40fb84a22ddc19a8d9300160ca4047872700fa06f434c84cb056a03c61748b0f0525039e42392a102e609fa047c0e7011e001420280c081db10bc01a40e78336023a05ec00b234d023e393800b2012002c39380050efa293c5cf8f3b01ce121c051808f00fa469c12b85e10bde4afc1949245000a06b405e80c916d61dec0768a171432289c38d908e81db032408f8ae31f89039e393800b20122dda047c00b0d02293c7c44075894628ca039c005153a001c29d8f6f086e0794548825700c30ed4857404b800a0bb408b8b82809313d4002853b03520262021c0050281001e4788006802707fc26040078026001c41983a901e209fc02181b7006603b486990e71f7e41b434e854b0816112c9bf4043836e00cc873869d26fe138c0304013800e134400981a5075242ba009c03300ea012c1d48011008603b40478031034a0f441568049002601cc8cd4043811e00cc00383a900ea012c0d283d10026010a047c0ed0752023c85781a4811f00cc03a804b075200440188007034a0f4415680490e061344047408181660202038c00b00e1038e397832701c50066248801901f6039c179800b01ce01f400c84911b2603ec002872f03c64a844fb82e90c0a0bec182926a81cf12446c980fb0016001427480e704a2078c19392a105f608a4085898881cf001424884e90032364c07d800b131212dc12b85f3108e22c407391a70ca6255c06d40fb80163eaa073c2c1161d036637a805881ab1cac02c4019803203d419880e7179a0cdc1988005034e006407a80d909961e0c4bf81a3009f192c0a6882f0fde45b43e1880f27610066027833101b200643c180f51009013e0278bcd077613a2027c0050efa006425192a1001600cc03a85df009e035200ccbcd01ea0364198800b000a132c95484e900fa03ec1f1801905be06fc46b83b71eed03ee07a84cb25522f3407d8105076e17c4005807b0062040c5ee410589d20cc433140fb81ea032400580f509964aa403e80d90662001427482d305b6440c195803110da0d6207ac00b1091039e10f80f481b3001416340d789d22c3c4c540d580fa127a05cc00b00f902a600592c0811f127c04740a380163cd2047c4e9161e129a039cb4717ba0eb453b40698e4e0166002800b169d00be17186830fb60322015c00b0641005612b8243055600543678504802b0aac12b824316da14b48b940138bfa4c62005c0a900161594303802b002600540b38bd08017002c2b3802b002600546028bd0801700ac009801500160ef2015c0a303e200542e880fa802b00bc1da86090c0e00bc001805903e217242b392e308060fe400a83970056364c05c84230fae137427f84ed0d4101660398069000600bc02c85831eaa00140af40698be201cc304802b005e00143be80031b26159c87592e303e20fe403485c925ce108c0dc81b1037e156c04781e905be0e6418b8b4917fd01ce1da802f80060ea401a402b800600142e88072803323fc21987c6802717440b680051b26006403883b526f21dec06b80710056159c06c837d000608ec06480d7003201c401583b526f2317c0178013164218bc6dc402f81ae0064038802b076a4de462f8013174e18bc06a40138ace035c06c837d000601c4015823b00320ed41dd8f1118be0e9c00980e511c618bc38880e7005e044c0a588a6805f128c00181111d8e00bc4c388ff08f20cc40e988c08057159c0c7812300550066038856701ae03641be85c90efa000c47d817100e2000c2b380d701b20df42e4877d0c12181c01a83b726f21dec788856706fa01d400b8019009607bc2cd821b025503662b3800306de00f40198069031e002c01a40d780e202a62b380030ba21b7c005837680e301c41f389c706f20fe4802408f8ab613642bf875c80ff)))) (q (q (ReplayFast.packedGroup 6 0x536002814c830b00143f740bf800a02fa0c1c00507dd04e6002813882b7001c0ad4181800a271209ec007027905f600281cc82ef00144ce403b800e00ea0bac00704e505ce003848c82e300140ed4087800a021a0b6c005071105ae002864a82d3001c0c54167800a1b2a0b0c00704f5057e00382ea82af001449d4155800a169202fc00500bd026e002809a8253001c0944095800a02520a8c0052505052e00389b0829300145b44131800e04c20a2c005034d050600288e4827700145b54137800a32e2099c0070f3d049e002877a824b00144174123800e2c6208fc0071401046e0028160822f00144514115800a206a089c0050ecd04460038494820f00143e84105800e4ba2081c00511ad03be002840881d3001411040e1800a05d206fc00513c1037600288568083001c02040d3800a150a068c0051f31033600291648197001443140c7800e315205dc0050175031600288a88183001c9d040b7800a4cd205ac0070d7102ce0029160815f001c8e540ad800e48d204fc00508fd01e60028078813b001c77d4097800e177a049c00501810206002826080eb001412d4073800a079a011c007004501be00288c880c7001446d404b800a2332024c00511a10116003855a806f00144824021800a229a00ac00511c5003600288dc800f1df4002c045001a0f8c00281e10042001c00a803701660654056819b031209ac0748257046e21dc15e8efb043a071c2108029025500fe93f8fc104ad00de00281e1009100360068007000a0614068806e801b0e94441802106ba00140f080071ede008412b808106060cac0654005801a0b2400a8005013210c4006812d000a291c01082e315da0f1c25183dd13c90036010835d001a001404c809700420b8c01b811114423dcc08b91e3068a1f0c3bb818109ea00dc0888005013228847b98117001a16ec01083ed0a1a37ca01bc00d04ae421420d4015849e01ba006c02106ba0034155801506850036003919d004200fc1538297006e2fec154835d002a000c0028b77067e018c006868d04c6493c4a386710a4a29bc508804b1be5018e0318045808a001421b809880c700845bb800500c6106c523800700422ddc031841b046e00dc1ae8b4b002a0cfc9d6863910fa42ac1128223057a0ef41bf919d00060b8c002840b03de13d40394063800e00845bb803706ba2d2c00a833f275a18e443e90ab044a088c8ce80631e3e07bc1fb82b9004200fc153801508c639fa031c007004200fc01b82a7233a000c0028dd101320ae411e4037807e00dc0e78021054e0d7400a800305c6493c9a780438ce2149453740378042001c01f835d060e0a5c00a919d000a07ec1708703006e01144e984cf034202644e493c303e60fdc06e8ed6806f008401f81fb06ba0c1c00a82e3000a010c04c8431006d010e003919d004200fc14b82e10df60d7400a863906da2ddc19f8ad100c500fe0108ff9002b008401f8b77002a010c5d0841b046e0b8c00282bd0132288406492550221010e00a802116ee00fc5d0841b0342005401f800700420d746a68b771742106c02185690da614ac1de837f0cd213d411b82e3000a0af4039c09914420ae4088815727c5010e0108003000a102c523403f80422ddc00a82e505560aa4068823706ba35346c98003000a093401f8307059a15a4039804300ea0f740498a9d1312284404e86031dae2e8c709409d9c2a377c0bb8ed88127001c31c919d0042000c95480c480eb00840018007008a0ecc010800317ba094a039c02116ee364c15482ab046e13445a18043857a0084001804314de086423b86ec8087001429d403f80422ddc068801506ba353412682e505560aa479082371b261c9417e80cb1dee00fc1ed80430d1a14ac2b486b1057a169c0e24043800e0ef201fc0210006001402281030355005600386390042000c35980150652095c5a58bf1275a3e24108832d0bfa090c2fd85f704ee156c6c980210006001445083a506da010c10c81aa802b1acc0038639004200fc1918329002901be5bb8020808b001402280988093001c5a5404580420d741718005008a26a45f481d70e424a443e1880f085209e4002804914ae01bc43c8fb7186501be13c8005113201bc0be804900420d745f489a900e630a483b8c2680e7295c01082e30a3213ec613812f0cbe2292037c00513520274619404980420d740038482808b1c7c2188007008a4bac010835d000a01245bb841b077e01bc183807301260e1450183a1201a40643e18b03101e1eec27e84db198610fc03a409380420a9c1ae800305c62d1c17780930b5a08bc0fd832d1a8501ce010835d05c600145a28a11169a124c80c8319078d01be0108007008a2ddc975800505fa032c196851d00420d74945812d15d61ccc584901912822c0a024c045000e4bac010835d06860ce435984a90a090116440802106ba0b8c2188045016e02cc056806f067a128c1c780490959011638f802106ba00140228bc3148a01cc27e809f17d901ce039802106ba26f4522928b012e0b8c29a8155022e2faa039c02106ba4b12022c43100420d741718105004202bc05a809701a60b8c039804507924f4c37e809f078e031c632815909e603bc21040c792a612ec52c409fa7a600841ae84f501bd01ce01082e31f0a1f0c4078a5b00420b8c7c287c30eee) (ReplayFast.packedGroup 6 0x3c407f81208077002401f836f1d8e00646c9803b052e2f5c06a803909ea006c001800b01d22c3c056403b80320d0a01cc0d5007e006c07480390996364c001803f008e00ec01c8193077900ee00c805d006624cc1a14039808e00fc01c83bb07523faa01cc041006a011c01f8041077a00fc1ca81471f5e3c8c00480030016102c1b6836f01e2006400d80730076485c3b2803902c208b41374041808e0024001803f0016102c1b6836f017200641da8073009e0c2402089511496473445f8a531742047a020c03f00120dbc02383b5003201cc02790bd1b26000c005840b01e2006c01c81cf009219c4020404fa17a051c00480030016102c07880b905be2e4c843804989ce14840af4047807e006400d830705ea128c032404194de01f2015c0b509de0fdc082401d8032000c00584cb24d602aa00cc009007e02e400e801906da002c001801b0056011c02485f304a2418407481451b2600d41da84cb009e2c3c11f8a4b0222049c4ed840b09ea0102024c0470056002401f80b9003a00641b7801b0092364c01a8257076a132c035833103c603f407181708093011c12b806b0662194a023c01d0c021cac07a809680570074004803f06da011c01580a9047603041e28a78808f03c400e8019006a0074004803f06da0dbc1da84cb0f0642f45c9851b0222421c22a820d004500761ae801d055600fc23380f1238601241de401d81e2011c06c801c808f03541838009001600fc00180530996051c19b80b919e20db400d82a90fc2095c12281cf04120634088804704321bb45378477024d011e023803f05c6006c0b588f3078d014e19b8047007e119c678800b0006006c0c2832b1ae2014c0e78bdd013a05040924053807e119c1de837f01720b8c00187e10311012600e8303078a084c5ae4047801200fc23384a3077a02e41b6801b008e3c4c10e82ab031e00ac0b99325116a15142594047894600fc05c8cf10016000c00d818525520c2478b87e10456029c10c86ed168e11d40868156807f00fc0244017802e081c118403f807e065c023805700be00fc26882a70012000c038805307ee01e490b80b905c2041c0db81af037e050c1e683c902d20e4c78981c280f300fc26889d1016e000c00589e317b9014e02989f5020d014e0389217007e134408385f102c6014a038c297008d015e0238933054e00fc02b84d11ae1015e01f89d0808f011c024c03f015d011e787803f8e56028c0834011802205e201cc08d0122034a00ec3090e5624d418440098206006c09640038006002400c842e801323c4001c009007201e400e8087000600fc01440038012000c038801b00f2021c004801d032a00e420283fb016202e407883bd2046008c0248059171e0e5402b814b0e56323c023845d05120a64095812680e301e40438009003a00e4819803f816202e4011804900b2095c10381430e56352200ec35d01aa007401c8307007e163405c807104ad01e601c80790012054405d8083010e016404a872b01a5021e1ae80088093035418340418192012425c8fa88013010423081f70e5605342f79201011e070405180350c0210942b588b50012031c0438097819e0162043c12f0ce204fc6f94041810e00d4020819b032a20341da80871b2600d4047803902da00a41b680b1271602e4078813d012e1284811882a808300d42688035076a023c05e833b11ea095c043803502da00a480980b1271602e40788041094216344868241216902f60438d93011e0cc40f1819501de02f416b830501c6194c06d818315862b1472c801b0c5e04da077c331006a196c18284ca80fb128c03e408781260f8c08b80ef006a364c0478039010e05b409c8199020e0ed42318e871ae6398471883df1cd903a6074842b2709052622292f882731014049410d8dda19f45ee403b801604343138b8500460bc49a5803a823b18dc376811d18a61aba07dcb73161e1bb49c38a770cfe212a056c16b13123ea2053c98926ee029a019c0bd01ae02f407d80b90fb613a41d48033002202b495440fb81960ea40b340d7877601da05ecd931ad102be268814880d3009434e402d81f60ccc0344025804a02bc01a835d005902be0ce85aa805b062c0404025a1c200944789348804b0094367852c804b02f432386410dc219245cb80af0cd600947c3802d000a00cc784840b02723e9c06b402d800a191c057825f005a428403c90dc833b190432385cd05e201d20c5c6410c8e0bc405e411f8016047a0c2c00b1895030600580c0829b002c305411f816a081208ac44100dd01260648ac70092498457d40fb8666020207bc2470269035e557807481131864342406588c6019408a407d830a0534092816b0c3e12fc508407b9b62062c08a401b803603ec0058d27069601f42f891a72596364c044803300320edc1a1811f022e01ec00e80d7044e49ac4bf4089803603ec01a401b81f6002c1a58467077a4b2c07b82e31a4e17c400d8309060e02240c9c37f255206260648db10312062e0728d708313008402481bb00c502760728db08113002c03e85f10e9e00e4011809d04e20b8404489f481f7002c1a592cb0346132a05fce250466369a001c35d0126000c04f8b770be607b4183807d00e21634165820b017d01c60df82451a91001e00380fa800b0014038404f800a013a03fc00500fd)) (q (ReplayFast.packedGroup 6 0x4e097801b002607f406d4013825e3eb418a8317002607f40e240138a4e14941fb84f28017003c00587290032004c1ae8333025e07f45fe9201095e008a00cc00b00060094265400b801e128c089803f0012002c00e92050a162024420803b21a210a421d80368027132c001c00f0006011c00c40038042131c00480130192000c01d843b019a4952009c00106ba1e0a007c009064e0044005c0011da5000e77781268003364c0e7800500160174000800319ee2f743418b468007014c0008679039e0014005805d0026001c1998361168e19fc3768003048e0522001c56b09a23d7c8b383b5008a00ca000c00706be0d841ae80010012091c122815d03f200d2000c0030016073c002800f04320174003835500260a34000801f05f21ec407c81188003003c00580010191000e00581cf000a00ac3768b47001e086402e8013000e0cc41998355051a00a41f18003003e0be43d787b10f921d3408c846d08d229bc5ee852521c2134c9c383010762043c033402b8016073c002800f043211bc08c401f800e0d7400781cf000a002c0ae838a8027001c00d800f039e0014005835d06c20d7c0098cb500ba08641478295003e1bb42ca82450211004e015835f06c20d740178d45001224840098986805f0d7c1ae801b001e073c002800b00ba08641478295003e1bb430e82d123e201640e4402b86be0d7400d800f039e0014005802b00ba086414782950dda00bc00f861d23e2148410a93230509007e05f801e805f151c2a7857d0b02056c1dc402b806200d2007c00706be0d841ae802b039e002c001800f005e00f47638123042a151c13a80891fb900be015800706be002c001835d039e00bc01e8ec704d207ac247400f801e0144247402f800e0d7c0158cb5005e354410a800f091d00be003802b039e00142be8373005d00ae003829d05660aa40e78029000a002c001836106660cc40158f2b0012091c12282070b7e010c11a803d026500ae19882a9056e00ac7a387f28057002c15981cf000a0adc376805d04aa2d1a014c00313ea040a005c00b0052001c1af845680470aec06d801a8027091414d859901ed000e6c9800500260fec02489e3004601741718041071600240158061000501264f1805d05c600d4020c9e300ba008c10c80d717ba053c010c021007310ec01d40238022004c1e680590046061c02a80388047004c00883cd000e0d7c02c83fd079204bc1928563007a008a01cc41d025242a2017c05706ba0d8402e801b009204042394013802600241238007008200141ae8361088a01340598093009e0cc401c886d005e012a026c0411a8a0134009800513c6017406b805b22c645a453781d10591016e6a2800706ba00141c5805a809b004c0038041000a278c157835d006a3ccc0b780e700b9004e003815500260d7401a804d0c19004e0328041004a0024123800513c6004c0b68a6f004a030a032cd450083364c020405f85aa006a020c16d000e278c020800506c20d7c0048247048a0ff402483310666001404d802f1b6d012602e82e3003604d4239404193c6001402e82e30092010403b4049800a278c5a3805d05c64e1c772838b01f60dc45ee869d00923bb202ec10b000d016e024896c80b309140044057997a0cc4348404f8052013c0b280852142014e0058034809f002c01a804f03c60642027c00b01d90126024803a8097006c7c19163003d012621a8020808f3bbc004404180620eec1ac805a8053011c014810707f60102023c3b50022011685780088083106c0044003800601fa01fc003030100ee00180988073000c0bb4033800605d2017c00309c100ae00180f2804f000c08d401d8006038200dc00301bd00660019174802f000c06e40118006032a005c003013d00260018074800f0204001c0030e4e01ac02c4003800e0d74004803f000e1cbc0a685ed0bde09440788011006a364c1b683b5008a000c1a6831f166e0f143138c13217a09f400b823b0039000e004803f000e1cbc0a685ef0bda0944008836d008a00d41da836f1b26009c05c80190036000c0058115270e092c94d925f06be01b418983250ae2102c09d85250886186c09840118056001c01f800b1b260eec0198011005d00ce01f801b022900be05c800300162f740178b46805700cc013c0031b26009c6d4805d001200fc0038251004e1cbc0a685ef0bda0db40228035076a128c00c803901ea304c9c580a50f460c940bf874702b2114c0154039807e001c00d82511b26000c08a81270e5e02e400c800b025e010409f8b6303aa08649e280a106be0922013c05d1b26009c07280390076010601f8019018a04bc003872f029a03c400d80030016049c09d8015004204540ea80d1023a283c7a4403b801200fc003872f029a17bc2f6825106da011401a83b51b2602e4001800b01ea304c9c5919b08f62e9419281bc8073002401f80070e5e05342f785ed04a20db40228019003605f407a8c13002a044c09380c92372012a003c009007e0db406a8019007214941fb803b07fe06dc88380b9000e128c4124007801200fc1b680d5003200e429283f700760ffc0db8a7d017245cc16e848b076a001a01dc019007200ec0208d930a4a011c0e78374808f0354183846705c600640018951242e4aa403d40418032002401f803900760d0c29283f706de) (q (ReplayFast.packedGroup 2 0x60168007066a00040018005004a0d741ea400180060d740458027000201a2001c13f025e008402f817a8003001c00184cb0016013c001800f000a00fc194835d064a04bc00980010626054c1c6400180160ca4192800f0006013c396803f06ba0d7c0098689000a0004140824920e61494338905d14dd) (ReplayFast.packedGroup 1 0x2000c01c80148007008401380170072076401d806f0b6e00240088eef2032018c00684b101d5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33530 : (runProg 6 (evenMask 217) (s33530,get4 s33530 0) p33530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h48 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33530 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5044 u76 76),Z917,Z917⟩,⟨Z1960,Z5731,Z1960,Z1960⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4214 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1280,Z5185,Z1280,Z1280⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨Z3087,(R (R Z7284 u18 18) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4836,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1433,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1433,Z1433⟩,⟨Z2355,(R Z6440 u116 116),Z2355,Z2355⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z696 u30 30),(R (R Z4941 u76 76) u86 86),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1774,(R (R Z5397 u86 86) u106 106),Z1774,Z1774⟩,⟨(R u113 Z2635 113),Z6851,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,(R (R Z5065 u20 20) u84 84),Z1048,Z1048⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5758,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u113 Z2953 113),(R (R Z7185 u18 18) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z267,Z4637,Z267,Z267⟩,⟨Z1322,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1322,Z1322⟩,⟨Z2241,Z6032,Z2241,Z2241⟩,⟨(R Z3123 u116 116),Z7429,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z480,Z4870,Z480,Z480⟩,⟨Z1492,(R (R Z5291 u20 20) u84 84),Z1492,Z1492⟩,⟨(R (R Z2395 u106 106) u112 112),Z6600,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z727 15),(R Z4973 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u97 97),Z5519,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2732 113),Z6897,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3553⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R u88 Z1158 88),Z5116,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z5790,Z2084,Z2084⟩,⟨Z2992,(R Z7222 u18 18),Z2992,Z2992⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4751 u20 20) u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1364,(R (R Z5232 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u48 Z2259 48),Z6136,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3177,Z7684,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4892,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5329 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2515 49),(R Z6692 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3325⟩,⟨⟨(R u79 Z752 79),(R (R Z5005 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1873,Z5580,Z1873,Z1873⟩,⟨Z2777,Z6930,Z2777,Z2777⟩,Z3616⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5157,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z5822 u106 106),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3036 63),(R Z7261 u18 18),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z353,(R (R Z4782 u20 20) u84 84),Z353,Z353⟩,⟨Z1393,(R (R Z5252 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2326,(R Z6212 u18 18),Z2326,Z2326⟩,(R u94 Z3222 94)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5374 u86 86),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2543 49),Z6744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R u79 Z786 79),(R Z5023 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1923 u97 97),Z5682,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2806,Z7033,Z2806,Z2806⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R Z5049 u76 76),Z961,Z961⟩,⟨Z1970,(R Z5736 u106 106),Z1970,Z1970⟩,⟨(R u88 Z2900 88),Z7158,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4230 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1286,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1286,Z1286⟩,⟨Z2217,Z5922,Z2217,Z2217⟩,⟨Z3100,(R Z7288 u18 18),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z449 65),(R Z4852 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5276 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 Z2359 48),Z6472,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u94 Z705 94),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1788,(R Z5406 u86 86),Z1788,Z1788⟩,⟨Z2668,Z6870,Z2668,Z2668⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),(R (R Z5070 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5763,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2961,(R Z7193 u18 18),Z2961,Z2961⟩⟩,⟨⟨Z272,(R Z4737 u76 76),Z272,Z272⟩,⟨(R u94 Z1326 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2245,Z6072,Z2245,Z2245⟩,⟨(R u63 Z3138 63),Z7655,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z502,(R Z4876 u106 106),Z502,Z502⟩,⟨(R u94 Z1530 94),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6620 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z738 15),(R Z4980 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1824 40),Z5543,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2743 113),(R Z6905 u18 18),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z5141 u106 106),Z1168,Z1168⟩,⟨Z2096,(R Z5799 u106 106),Z2096,Z2096⟩,⟨Z3004,(R Z7226 u18 18),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R (R Z5237 u20 20) u84 84),Z1371,Z1371⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6156,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3201 u30 30),(R Z7794 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z562 u76 76),Z4901,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6708 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3353⟩,⟨⟨(R u79 Z757 79),(R Z5010 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1899,Z5606,Z1899,Z1899⟩,⟨Z2782,Z6977,Z2782,Z2782⟩,Z3642⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1259,Z5162,Z1259,Z1259⟩,⟨Z2140,Z5835,Z2140,Z2140⟩,⟨(R u127 Z3050 127),(R Z7266 u18 18),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4789 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R (R Z5257 u20 20) u84 84),Z1398,Z1398⟩,⟨Z2340,(R (R Z6224 u18 18) u116 116),Z2340,Z2340⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2574 113),(R Z6752 u18 18),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1928 40),Z5709,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z2824 63),(R Z7041 u18 18),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1983 40),Z5744,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u49 Z2920 49),Z7163,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4250 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,(R (R (R Z5198 u20 20) u84 84) u86 86),Z1292,Z1292⟩,⟨Z2224,Z5980,Z2224,Z2224⟩,⟨Z3110,(R Z7292 u18 18),Z3110,Z3110⟩⟩,⟨⟨Z459,Z4859,Z459,Z459⟩,⟨(R Z1471 u30 30),(R (R Z5280 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2363 48),Z6488,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u94 Z711 94),(R (R Z4950 u76 76) u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1798,(R Z5457 u106 106),Z1798,Z1798⟩,⟨(R Z2672 u20 20),Z6877,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,(R Z5077 u86 86),Z1075,Z1075⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5769 u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2978,(R Z7198 u18 18),Z2978,Z2978⟩⟩,⟨⟨Z282,(R Z4742 u76 76),Z282,Z282⟩,⟨Z1330,(R (R Z5223 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u48 Z2249 48),(R Z6092 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3153 127),Z7662,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4881,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1538 94),(R (R Z5302 u20 20) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6660,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z744 79),(R Z4985 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1837 40),Z5554,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2753,(R Z6912 u18 18),Z2753,Z2753⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),Z5146,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2109,Z5805,Z2109,Z2109⟩,⟨Z3013,(R Z7233 u18 18),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4773 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R (R Z5241 u20 20) u84 84),Z1381,Z1381⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6170 u18 18),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u94 Z3212 94),Z7836,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z585,(R Z4910 u76 76),Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5365 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6719,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3372⟩,⟨⟨(R u15 Z761 15),(R (R Z5014 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1906,(R Z5625 u106 106),Z1906,Z1906⟩,⟨Z2793,Z7008,Z2793,Z2793⟩,Z3649⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4189 u20 20) u84 84) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1264,Z5169,Z1264,Z1264⟩,⟨Z2148,(R Z5841 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3061 127),(R Z7270 u18 18),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4797 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1406,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1406,Z1406⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u98 Z1754 98),(R (R Z5383 u86 86) u106 106),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2594,(R Z6759 u18 18),Z2594,Z2594⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1939 40),Z5717,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2840 127),(R Z7048 u18 18),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5061 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z5753,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7173 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z261,Z4558,Z261,Z261⟩,⟨Z1318,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1318,Z1318⟩,⟨Z2236,Z6016,Z2236,Z2236⟩,⟨(R Z3119 u116 116),Z7368,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z473,Z4866,Z473,Z473⟩,⟨(R u94 Z1481 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2382,Z6584,Z2382,Z2382⟩,(R u63 Z3269 63)⟩,⟨⟨(R u94 Z716 94),(R Z4968 u76 76),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1808,Z5502,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6889,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3830,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1151 u24 24),(R Z5087 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5780,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z2986,(R Z7215 u18 18),Z2986,Z2986⟩⟩,⟨⟨Z291,(R Z4746 u76 76),Z291,Z291⟩,⟨Z1334,(R (R Z5227 u20 20) u84 84),Z1334,Z1334⟩,⟨(R u48 Z2254 48),Z6108,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3164 127),Z7674,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4886 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5310 u20 20) u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2510 49),Z6676,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨(R u79 Z748 79),(R Z4999 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1853,(R Z5566 u106 106),Z1853,Z1853⟩,⟨Z2769,(R Z6916 u18 18),Z2769,Z2769⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5150 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2128,(R Z5817 u106 106),Z2128,Z2128⟩,⟨(R Z3017 u106 106),(R Z7237 u18 18),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R (R Z5247 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2302,(R Z6186 u18 18),Z2302,Z2302⟩,⟨(R u94 Z3218 94),Z7844,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z618,(R Z4916 u76 76),Z618,Z618⟩,⟨(R Z1629 u30 30),(R Z5370 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2538 113),(R Z6731 u18 18),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3380⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5019 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1918 u97 97),(R Z5656 u106 106),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2802 u86 86),Z7023,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4198 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1271,(R Z5176 u106 106),Z1271,Z1271⟩,⟨(R Z2162 u34 34),(R Z5850 u106 106),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3071,(R (R Z7280 u18 18) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4818,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1420 u20 20),(R (R Z5266 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u48 Z2350 48),Z6416,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5390 u86 86) u106 106),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2610 49),(R Z6763 u18 18),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5039 u76 76) u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u98 Z1956 98),Z5726,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u127 Z2849 127),(R Z7052 u18 18),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),(R Z5045 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z1967 98),(R Z5732 u106 106),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u40 Z2871 40),Z7113,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4218 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1282,Z5186,Z1282,Z1282⟩,⟨(R Z2210 u47 47),Z5860,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3091,(R Z7285 u18 18),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z441 65),Z4837,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5272 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2356,Z6444,Z2356,Z2356⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z697 u30 30),(R (R Z4942 u76 76) u86 86),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1775,(R (R Z5400 u86 86) u106 106),Z1775,Z1775⟩,⟨(R u113 Z2636 113),Z6854,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3795,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1063,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1063,Z1063⟩,⟨(R u40 Z2033 40),Z5759,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2955 113),(R Z7186 u18 18),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z269,Z4686,Z269,Z269⟩,⟨Z1323,(R (R Z5208 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2242,(R Z6036 u18 18),Z2242,Z2242⟩,⟨Z3124,Z7430,Z3124,Z3124⟩⟩,⟨⟨Z483,Z4871,Z483,Z483⟩,⟨Z1499,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1499,Z1499⟩,⟨(R (R Z2396 u106 106) u112 112),Z6608,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u15 Z731 15),(R Z4974 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1815 u97 97),Z5536,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2733 113),(R Z6901 u18 18),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5120 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2090,Z5793,Z2090,Z2090⟩,⟨Z2995,(R Z7223 u18 18),Z2995,Z2995⟩⟩,⟨⟨(R Z298 u86 86),Z4754,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1366,(R (R Z5233 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u48 Z2260 48),Z6140,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3194,Z7787,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4893,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5333 u86 86) u106 106),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2518 49),Z6696,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨(R u79 Z753 79),(R Z5006 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1893,Z5600,Z1893,Z1893⟩,⟨Z2778,Z6963,Z2778,Z2778⟩,Z3618⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1235,(R Z5158 u106 106),Z1235,Z1235⟩,⟨(R Z2135 u97 97),Z5825,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3037 63),(R (R Z7262 u18 18) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4783 u20 20) u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1394,(R (R Z5253 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2328,(R Z6214 u18 18),Z2328,Z2328⟩,(R u94 Z3223 94)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1649 88),(R (R Z5375 u86 86) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2546 49),(R Z6748 u18 18),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨(R u79 Z787 79),(R Z5024 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1924,(R Z5690 u106 106),Z1924,Z1924⟩,⟨(R u63 Z2811 63),(R Z7037 u18 18),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z962,(R Z5050 u76 76),Z962,Z962⟩,⟨(R Z1974 u104 104),(R Z5737 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7159,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4234 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1287,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1287,Z1287⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨Z3101,(R Z7289 u18 18),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),Z4856,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z5277 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u48 Z2360 48),Z6474,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3261 127)⟩,⟨⟨Z706,(R (R Z4946 u76 76) u86 86),Z706,Z706⟩,⟨Z1789,(R Z5411 u86 86),Z1789,Z1789⟩,⟨(R Z2669 u20 20),Z6873,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R (R Z5071 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5765,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2965,(R Z7194 u18 18),Z2965,Z2965⟩⟩,⟨⟨Z273,(R Z4738 u76 76),Z273,Z273⟩,⟨(R u94 Z1327 94),(R (R Z5219 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2246,Z6080,Z2246,Z2246⟩,⟨(R u63 Z3140 63),Z7656,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4877,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u94 Z1532 94),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6624,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4982 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1825 40),(R Z5544 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2744 113),(R Z6908 u18 18),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,Z5142,Z1171,Z1171⟩,⟨Z2102,(R Z5800 u106 106),Z2102,Z2102⟩,⟨Z3006,(R Z7229 u18 18),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4770 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R Z5238 u20 20) u84 84),Z1375,Z1375⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6160 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3203 u30 30),Z7808,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z579,Z4902,Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5352 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6712,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3355⟩,⟨⟨Z758,(R Z5011 u76 76),Z758,Z758⟩,⟨Z1900,Z5607,Z1900,Z1900⟩,⟨Z2787,(R Z6979 u116 116),Z2787,Z2787⟩,Z3644⟩⟩,⟨⟨⟨Z174,(R Z4098 u76 76),Z174,Z174⟩,⟨Z1260,Z5164,Z1260,Z1260⟩,⟨Z2142,Z5836,Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7267 u18 18),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4791 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1400,(R (R Z5258 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2342,(R Z6226 u18 18),Z2342,Z2342⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5380 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6755 u18 18),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R Z5710 u106 106),Z1933,Z1933⟩,⟨(R u63 Z2826 63),(R Z7044 u18 18),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R Z5058 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1984 40),Z5750,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u49 Z2921 49),(R Z7164 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4382,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1298,Z1298⟩,⟨Z2229,Z6000,Z2229,Z2229⟩,⟨Z3113,Z7338,Z3113,Z3113⟩⟩,⟨⟨Z463,Z4860,Z463,Z463⟩,⟨(R u94 Z1478 94),(R (R Z5282 u20 20) u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u48 Z2364 48),Z6492,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u94 Z713 94),(R (R Z4951 u76 76) u86 86),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1799,Z5462,Z1799,Z1799⟩,⟨(R Z2673 u20 20),Z6880,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3528⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3823,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1086,(R Z5080 u86 86),Z1086,Z1086⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5771 u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2980,(R (R Z7199 u18 18) u116 116),Z2980,Z2980⟩⟩,⟨⟨Z284,(R Z4743 u76 76),Z284,Z284⟩,⟨(R u94 Z1331 94),(R (R Z5224 u20 20) u84 84),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2250,Z6096,Z2250,Z2250⟩,⟨(R u127 Z3154 127),Z7663,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4882,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u94 Z1539 94),(R (R Z5304 u20 20) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6664 u116 116),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3317⟩,⟨⟨(R u79 Z745 79),(R Z4988 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,Z5556,Z1838,Z1838⟩,⟨Z2757,(R Z6913 u18 18),Z2757,Z2757⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),Z5147,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2121,Z5808,Z2121,Z2121⟩,⟨(R Z3014 u106 106),(R Z7234 u18 18),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4774 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R (R Z5244 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2295,(R Z6172 u18 18),Z2295,Z2295⟩,⟨(R u94 Z3213 94),Z7839,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z587,(R Z4911 u76 76),Z587,Z587⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5366 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6726,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3373⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5015 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1907,Z5629,Z1907,Z1907⟩,⟨Z2796,Z7011,Z2796,Z2796⟩,Z3651⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4190 u20 20) u84 84) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1265,Z5171,Z1265,Z1265⟩,⟨Z2149,(R Z5844 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R Z7271 u18 18),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4798 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1407,(R (R Z5262 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,(R u127 Z3249 127)⟩,⟨⟨Z669,(R (R (R Z4931 u20 20) u76 76) u84 84),Z669,Z669⟩,⟨(R u98 Z1757 98),(R Z5384 u86 86),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2596 49),(R Z6760 u18 18),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5034 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1940 40),(R Z5718 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2841 127),(R Z7049 u18 18),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z5062 u20 20) u84 84),Z1025,Z1025⟩,⟨(R Z2027 u104 104),(R Z5754 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7176 u18 18),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,Z4578,Z262,Z262⟩,⟨(R u94 Z1319 94),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2237,(R Z6020 u116 116),Z2237,Z2237⟩,⟨Z3120,Z7388,Z3120,Z3120⟩⟩,⟨⟨Z474,Z4867,Z474,Z474⟩,⟨(R u94 Z1482 94),(R (R Z5287 u20 20) u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2383,Z6588,Z2383,Z2383⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u94 Z717 94),(R Z4970 u76 76),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1809,Z5510,Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6893,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1153 u24 24),Z5091,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5786,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2987,(R Z7218 u18 18),Z2987,Z2987⟩⟩,⟨⟨(R Z294 u86 86),(R Z4748 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1338,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1338,Z1338⟩,⟨(R u48 Z2255 48),Z6112,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3165 127),Z7678,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4887 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5311 u20 20) u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2512 49),(R Z6680 u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3321⟩,⟨⟨(R u79 Z749 79),(R Z5000 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u98 Z1859 98),(R Z5567 u106 106),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2773,Z6924,Z2773,Z2773⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5152,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z5818 u106 106),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z3018,(R Z7257 u18 18),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4778 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,(R (R Z5248 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2317 u47 47),(R Z6188 u18 18),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u94 Z3219 94),Z7845,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4919 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5371 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6736,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3395⟩,⟨⟨(R u15 Z766 15),(R Z5020 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u97 97),Z5660,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R Z2803 u86 86),Z7026,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3666⟩⟩,⟨⟨⟨Z194,(R (R Z4202 u20 20) u84 84),Z194,Z194⟩,⟨Z1273,(R Z5177 u106 106),Z1273,Z1273⟩,⟨Z2189,(R Z5851 u106 106),Z2189,Z2189⟩,⟨Z3080,(R Z7281 u18 18),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z426 1),(R Z4819 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1421,(R (R Z5267 u20 20) u84 84),Z1421,Z1421⟩,⟨(R u48 Z2351 48),Z6420,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3253 127)⟩,⟨⟨Z693,(R (R (R Z4936 u20 20) u76 76) u84 84),Z693,Z693⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R Z5394 u86 86),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u113 Z2632 113),Z6824,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5040 u76 76) u106 106),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u98 Z1957 98),Z5727,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u127 Z2850 127),Z7070,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),(R Z5046 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u98 Z1968 98),(R Z5733 u106 106),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2881 u24 24),Z7114,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4222 u20 20) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1283,Z5192,Z1283,Z1283⟩,⟨(R Z2212 u47 47),Z5866,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3094,(R Z7286 u18 18),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),Z4841,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1443 u76 76),(R (R Z5274 u20 20) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2357,Z6448,Z2357,Z2357⟩,(R u127 Z3258 127)⟩,⟨⟨Z702,(R (R Z4943 u76 76) u86 86),Z702,Z702⟩,⟨Z1783,(R (R Z5401 u86 86) u106 106),Z1783,Z1783⟩,⟨(R Z2645 u116 116),Z6857,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1064,(R (R Z5067 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u40 Z2034 40),Z5760,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2956 113),(R Z7189 u18 18),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z270,(R Z4733 u76 76),Z270,Z270⟩,⟨Z1324,(R (R Z5212 u20 20) u84 84),Z1324,Z1324⟩,⟨(R u48 Z2243 48),Z6056,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3127 63),Z7479,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z484,Z4873,Z484,Z484⟩,⟨(R u94 Z1527 94),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6612,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z732 15),(R Z4976 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1817 u97 97),Z5539,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2738 113),(R Z6902 u18 18),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),Z5138,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2093,Z5794,Z2093,Z2093⟩,⟨Z2998,(R (R Z7224 u18 18) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R Z299 u86 86),(R Z4761 u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1369,(R (R Z5234 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u48 Z2261 48),Z6148,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3199 u30 30),(R Z7788 u116 116),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4895,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3327⟩,⟨⟨(R u79 Z754 79),(R Z5007 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R Z5601 u106 106),Z1894,Z1894⟩,⟨Z2779,Z6973,Z2779,Z2779⟩,Z3619⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3886,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1236,Z5159,Z1236,Z1236⟩,⟨Z2137,Z5829,Z2137,Z2137⟩,⟨(R u127 Z3045 127),(R Z7263 u18 18),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4787 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1395,(R (R Z5255 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2329,(R Z6216 u18 18),Z2329,Z2329⟩,Z3224⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1650 88),(R Z5376 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2572 113),(R Z6749 u18 18),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3432⟩,⟨⟨(R u79 Z792 79),(R Z5026 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1926 40),(R Z5691 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z2814 63),(R Z7038 u18 18),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z963,(R Z5054 u76 76),Z963,Z963⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z2912,Z7161,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4242 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1288,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1288,Z1288⟩,⟨Z2219,(R Z5962 u18 18),Z2219,Z2219⟩,⟨Z3107,(R (R Z7290 u18 18) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z452 65),Z4857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1468 u30 30),(R (R (R Z5278 u20 20) u84 84) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u48 Z2361 48),Z6476,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u94 Z707 94),(R (R Z4947 u76 76) u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1796,(R Z5417 u86 86),Z1796,Z1796⟩,⟨(R Z2670 u20 20),Z6874,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3814,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u86 86),(R (R Z5072 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z2040 40),Z5766,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2968,(R Z7196 u18 18),Z2968,Z2968⟩⟩,⟨⟨Z275,(R Z4740 u76 76),Z275,Z275⟩,⟨Z1328,(R (R Z5220 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u48 Z2247 48),Z6084,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3151 127),Z7658,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4878,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1533 94),(R (R Z5300 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6628,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z742 79),(R Z4983 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1826,Z5548,Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R Z6909 u18 18),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z5143,Z1181,Z1181⟩,⟨Z2107,(R Z5801 u106 106),Z2107,Z2107⟩,⟨Z3009,(R Z7230 u18 18),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4771 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R (R Z5239 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u106 106),Z6164,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3208,Z7810,Z3208,Z3208⟩⟩,⟨⟨Z580,(R (R (R Z4904 u20 20) u76 76) u84 84),Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5363 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6713,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3357⟩,⟨⟨(R u15 Z759 15),(R Z5012 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1901,Z5609,Z1901,Z1901⟩,⟨Z2790,Z6980,Z2790,Z2790⟩,Z3645⟩⟩,⟨⟨⟨Z180,(R Z4114 u76 76),Z180,Z180⟩,⟨Z1261,(R Z5165 u106 106),Z1261,Z1261⟩,⟨Z2143,(R Z5838 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7268 u18 18),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4792 u86 86) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1401,(R (R Z5259 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2343,(R Z6228 u18 18),Z2343,Z2343⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u98 Z1750 98),(R Z5381 u86 86),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2576 113),(R Z6756 u18 18),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5030 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨(R u127 Z2834 127),(R Z7045 u18 18),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5059 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,Z5751,Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z7165,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4390,Z244,Z244⟩,⟨Z1304,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1304,Z1304⟩,⟨Z2230,Z6008,Z2230,Z2230⟩,⟨Z3116,Z7339,Z3116,Z3116⟩⟩,⟨⟨Z471,Z4863,Z471,Z471⟩,⟨(R u94 Z1479 94),(R (R Z5283 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2365,Z6572,Z2365,Z2365⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u94 Z714 94),(R Z4955 u76 76),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1800,Z5463,Z1800,Z1800⟩,⟨Z2700,(R Z6881 u116 116),Z2700,Z2700⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5081 u86 86) u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨(R u40 Z2046 40),(R Z5772 u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2981,(R Z7200 u18 18),Z2981,Z2981⟩⟩,⟨⟨Z286,(R (R Z4744 u76 76) u106 106),Z286,Z286⟩,⟨(R u94 Z1332 94),(R (R Z5225 u20 20) u84 84),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2252,Z6100,Z2252,Z2252⟩,⟨(R u127 Z3162 127),Z7665,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4883 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1542 94),(R (R Z5305 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6668,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3318⟩,⟨⟨(R u79 Z746 79),(R Z4989 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u98 Z1846 98),(R Z5559 u106 106),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2767,(R (R Z6914 u18 18) u116 116),Z2767,Z2767⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),Z5148,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2122,Z5810,Z2122,Z2122⟩,⟨(R Z3015 u106 106),(R (R Z7235 u18 18) u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4775 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1383,(R (R Z5245 u20 20) u84 84),Z1383,Z1383⟩,⟨Z2300,(R Z6176 u18 18),Z2300,Z2300⟩,⟨Z3214,Z7842,Z3214,Z3214⟩⟩,⟨⟨Z588,(R Z4913 u76 76),Z588,Z588⟩,⟨Z1606,(R Z5367 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6727,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3375⟩,⟨⟨(R u15 Z763 15),(R Z5016 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,Z5630,Z1912,Z1912⟩,⟨Z2800,(R Z7013 u116 116),Z2800,Z2800⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4191 u20 20) u84 84) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1267,(R Z5173 u106 106),Z1267,Z1267⟩,⟨Z2152,(R Z5845 u106 106),Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R Z7278 u18 18),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4813,Z406,Z406⟩,⟨Z1410,(R (R Z5263 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,(R u127 Z3250 127)⟩,⟨⟨Z671,(R (R (R Z4932 u20 20) u76 76) u84 84),Z671,Z671⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z5387 u86 86),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u49 Z2597 49),(R (R Z6761 u18 18) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z5722,Z1944,Z1944⟩,⟨(R u127 Z2846 127),(R (R Z7050 u18 18) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z5063 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z2028 u104 104),Z5755,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7179 u18 18),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z263,(R Z4593 u106 106),Z263,Z263⟩,⟨(R u94 Z1320 94),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2238,Z6024,Z2238,Z2238⟩,⟨(R Z3121 u116 116),Z7390,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z475,Z4868,Z475,Z475⟩,⟨(R u94 Z1483 94),(R (R Z5289 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2384,(R Z6592 u116 116),Z2384,Z2384⟩,(R u63 Z3271 63)⟩,⟨⟨Z719,(R Z4971 u76 76),Z719,Z719⟩,⟨(R Z1812 u97 97),(R Z5514 u106 106),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2727 113),Z6895,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3842,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1154 u24 24),Z5102,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2053 40),Z5787,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2989,(R Z7219 u18 18),Z2989,Z2989⟩⟩,⟨⟨Z295,(R Z4749 u76 76),Z295,Z295⟩,⟨Z1341,(R (R Z5229 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2256,Z6120,Z2256,Z2256⟩,⟨(R u127 Z3166 127),(R Z7679 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4888 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1549 94),(R (R Z5312 u20 20) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2513 49),Z6684,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3323⟩,⟨⟨(R u79 Z750 79),(R Z5002 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5569 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2774,Z6927,Z2774,Z2774⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5154,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z5820 u106 106),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 Z3024 63),(R Z7259 u18 18),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4779 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R (R Z5250 u20 20) u84 84),Z1390,Z1390⟩,⟨(R Z2318 u47 47),(R Z6200 u18 18),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3220,(R Z7847 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z622 15),(R Z4920 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5372 u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2541,Z6742,Z2541,Z2541⟩,Z3412⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5021 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1920 u97 97),Z5661,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2804 u86 86),(R Z7028 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4206 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,Z5178,Z1274,Z1274⟩,⟨Z2191,(R Z5852 u106 106),Z2191,Z2191⟩,⟨Z3085,(R Z7282 u18 18),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),Z4823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,(R (R Z5268 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u48 Z2352 48),Z6428,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z694 u30 30),(R (R Z4938 u76 76) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z5395 u86 86),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u113 Z2633 113),Z6827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3462⟩,⟨⟨(R Z914 u84 84),(R (R Z5041 u76 76) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1958,Z5729,Z1958,Z1958⟩,⟨(R u127 Z2852 127),Z7102,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3758,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z960,(R Z5048 u76 76),Z960,Z960⟩,⟨(R u98 Z1969 98),(R Z5735 u106 106),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u88 Z2889 88),Z7116,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1285,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1285,Z1285⟩,⟨(R Z2214 u47 47),Z5868,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3096,(R (R Z7287 u18 18) u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z447 65),Z4851,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5275 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2358,Z6464,Z2358,Z2358⟩,(R u127 Z3259 127)⟩,⟨⟨(R u94 Z703 94),(R (R Z4944 u76 76) u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1786,(R (R Z5402 u86 86) u106 106),Z1786,Z1786⟩,⟨Z2664,Z6869,Z2664,Z2664⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,(R (R Z5068 u20 20) u84 84),Z1065,Z1065⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5761 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u113 Z2958 113),(R Z7190 u18 18),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z271,(R (R (R Z4734 u20 20) u76 76) u84 84),Z271,Z271⟩,⟨(R u94 Z1325 94),(R (R Z5214 u20 20) u84 84),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2244,Z6068,Z2244,Z2244⟩,⟨(R u63 Z3128 63),Z7625,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z491,Z4875,Z491,Z491⟩,⟨(R u94 Z1529 94),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6616,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z735 15),(R Z4977 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u113 Z2739 113),(R Z6904 u18 18),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1162 88),Z5140,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,(R Z5797 u106 106),Z2095,Z2095⟩,⟨Z3002,(R Z7225 u18 18),Z3002,Z3002⟩⟩,⟨⟨Z300,Z4763,Z300,Z300⟩,⟨Z1370,(R (R Z5236 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2276,Z6152,Z2276,Z2276⟩,⟨(R Z3200 u30 30),Z7789,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4897,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5341 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6704 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨(R u79 Z755 79),(R Z5009 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1896,Z5605,Z1896,Z1896⟩,⟨Z2781,Z6974,Z2781,Z2781⟩,Z3620⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z3982 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1257,Z5160,Z1257,Z1257⟩,⟨Z2139,Z5831,Z2139,Z2139⟩,⟨(R u127 Z3049 127),(R Z7264 u18 18),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4788 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1397,(R (R Z5256 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2339,(R Z6220 u18 18),Z2339,Z2339⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5377 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6751 u18 18),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3433⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5027 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1927 40),Z5708,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u63 Z2815 63),(R Z7040 u18 18),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5055 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1978 40),Z5742,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2914 49),Z7162,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4246 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1291,Z1291⟩,⟨Z2223,(R Z5964 u18 18),Z2223,Z2223⟩,⟨Z3109,(R (R Z7291 u18 18) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z455,Z4858,Z455,Z455⟩,⟨(R Z1470 u30 30),(R (R Z5279 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2362 48),(R Z6484 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3264⟩,⟨⟨(R u94 Z709 94),(R (R Z4949 u76 76) u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1797,(R Z5436 u106 106),Z1797,Z1797⟩,⟨(R Z2671 u20 20),(R Z6875 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),(R Z5074 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5767,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2977,(R Z7197 u18 18),Z2977,Z2977⟩⟩,⟨⟨Z277,(R Z4741 u76 76),Z277,Z277⟩,⟨Z1329,(R (R Z5222 u20 20) u84 84),Z1329,Z1329⟩,⟨(R u48 Z2248 48),Z6088,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3152 127),Z7659,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4880,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1536 94),(R (R Z5301 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6656,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z743 79),(R (R Z4984 u76 76) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,(R Z5552 u106 106),Z1828,Z1828⟩,⟨Z2750,(R Z6911 u18 18),Z2750,Z2750⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1216 88),Z5145,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2108,Z5804,Z2108,Z2108⟩,⟨(R Z3012 u106 106),(R Z7232 u18 18),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4772 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1377,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1377,Z1377⟩,⟨(R (R Z2293 u76 76) u112 112),Z6168,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u94 Z3210 94),Z7833,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z581,(R (R Z4905 u76 76) u86 86),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5364 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6714 u18 18),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3359⟩,⟨⟨(R u15 Z760 15),(R Z5013 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1905,Z5614,Z1905,Z1905⟩,⟨Z2791,Z6981,Z2791,Z2791⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4122 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,Z5167,Z1262,Z1262⟩,⟨Z2146,(R Z5840 u106 106),Z2146,Z2146⟩,⟨(R u127 Z3057 127),(R (R Z7269 u18 18) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4796 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1404,(R (R Z5260 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2344,(R Z6232 u18 18),Z2344,Z2344⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u98 Z1751 98),(R Z5382 u86 86),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6758 u18 18),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5031 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1938 40),Z5714,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2837 127),(R Z7047 u18 18),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5060 u20 20) u84 84),Z969,Z969⟩,⟨(R Z2024 u104 104),Z5752,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z7166,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z4553,Z247,Z247⟩,⟨(R u94 Z1315 94),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨(R Z3118 u116 116),Z7341,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z472,Z4865,Z472,Z472⟩,⟨(R u94 Z1480 94),(R (R Z5284 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2367,Z6580,Z2367,Z2367⟩,(R u63 Z3268 63)⟩,⟨⟨Z715,(R Z4966 u76 76),Z715,Z715⟩,⟨Z1801,(R Z5488 u106 106),Z1801,Z1801⟩,⟨(R u49 Z2706 49),(R Z6884 u18 18),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z5083 u86 86),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5777,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2984,(R Z7201 u18 18),Z2984,Z2984⟩⟩,⟨⟨Z288,(R Z4745 u76 76),Z288,Z288⟩,⟨(R u94 Z1333 94),(R (R Z5226 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 Z2253 48),(R Z6104 u18 18),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3163 127),Z7666,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R Z4884 u106 106),Z512,Z512⟩,⟨(R u94 Z1545 94),(R (R Z5306 u20 20) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3319⟩,⟨⟨(R u79 Z747 79),(R Z4994 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u98 Z1848 98),Z5563,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2768,(R Z6915 u18 18),Z2768,Z2768⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5149,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2125,Z5814,Z2125,Z2125⟩,⟨(R Z3016 u106 106),(R Z7236 u18 18),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4776 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1387,(R (R Z5246 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2301,(R Z6184 u18 18),Z2301,Z2301⟩,⟨(R u94 Z3216 94),(R Z7843 u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z590,(R (R Z4914 u76 76) u106 106),Z590,Z590⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5368 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2536 113),Z6730,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3378⟩,⟨⟨(R u15 Z764 15),(R Z5018 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1913,Z5650,Z1913,Z1913⟩,⟨(R Z2801 u86 86),Z7015,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4194 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1268,(R Z5175 u106 106),Z1268,Z1268⟩,⟨Z2155,(R Z5846 u106 106),Z2155,Z2155⟩,⟨Z3068,(R Z7279 u18 18),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4816,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5265 u20 20) u84 84),Z1413,Z1413⟩,⟨(R u48 Z2349 48),(R Z6340 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3251 127)⟩,⟨⟨Z689,(R (R (R Z4934 u20 20) u76 76) u84 84),Z689,Z689⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z5389 u86 86),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u49 Z2598 49),(R Z6762 u18 18),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3456⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5037 u76 76) u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u98 Z1955 98),(R Z5725 u106 106),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u127 Z2847 127),(R Z7051 u18 18),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5064 u20 20) u84 84),Z1046,Z1046⟩,⟨Z2029,Z5756,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7180 u18 18),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z264,(R Z4621 u106 106),Z264,Z264⟩,⟨(R u94 Z1321 94),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2240,Z6028,Z2240,Z2240⟩,⟨(R Z3122 u116 116),Z7411,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z478,(R Z4869 u106 106),Z478,Z478⟩,⟨Z1490,(R (R Z5290 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2394,Z6596,Z2394,Z2394⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z726 15),(R (R Z4972 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1813 u97 97),Z5518,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2731 113),Z6896,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3843,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1156 88),Z5112,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,(R Z5789 u106 106),Z2083,Z2083⟩,⟨Z2990,(R Z7221 u18 18),Z2990,Z2990⟩⟩,⟨⟨(R Z296 u86 86),(R Z4750 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1343,(R (R Z5230 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2258,Z6124,Z2258,Z2258⟩,⟨Z3175,Z7680,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4891,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5316 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2514 49),Z6688,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3324⟩,⟨⟨(R u79 Z751 79),(R Z5004 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5571 u106 106),Z1871,Z1871⟩,⟨Z2776,(R Z6929 u116 116),Z2776,Z2776⟩,Z3615⟩⟩,⟨⟨⟨Z159,Z3882,Z159,Z159⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5156,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5821 u106 106),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3025 63),(R Z7260 u18 18),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R (R Z4781 u20 20) u84 84),Z349,Z349⟩,⟨Z1392,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1392,Z1392⟩,⟨(R Z2319 u47 47),(R Z6204 u18 18),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u94 Z3221 94),Z7848,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5373 u86 86),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2542 49),Z6743,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3417⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5022 u76 76) u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1922 u97 97),(R Z5680 u106 106),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2805 u86 86),Z7029,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4210 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1277,Z5184,Z1277,Z1277⟩,⟨Z2203,Z5855,Z2203,Z2203⟩,⟨Z3086,(R Z7283 u18 18),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4827,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R (R Z5269 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2354,Z6432,Z2354,Z2354⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z695 u30 30),(R (R Z4939 u76 76) u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1765,(R Z5396 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6828,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3463⟩,⟨⟨(R Z915 u86 86),(R Z5042 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1959,Z5730,Z1959,Z1959⟩,⟨Z2855,Z7110,Z2855,Z2855⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33530 ok33530)
