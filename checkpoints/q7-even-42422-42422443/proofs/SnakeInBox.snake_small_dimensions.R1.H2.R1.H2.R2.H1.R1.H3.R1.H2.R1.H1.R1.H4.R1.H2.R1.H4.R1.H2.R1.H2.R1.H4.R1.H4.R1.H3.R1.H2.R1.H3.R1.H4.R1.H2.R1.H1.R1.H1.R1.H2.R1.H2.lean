import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s21963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896071238244798824472) (lf 57349) (lf 57349)) (node (lf 837765199679471754) (lf 105012756545548) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 991257) (lf 8707754992490189996044) (lf 991257) (lf 991257)) (lf 17249018081)) (node (node (lf 9887797112474035109892) (lf 622644) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33539064487979) (lf 129757338239014) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 8707773011286746021908) (lf 843877) (lf 843877)) (lf 3277117)) (node (node (lf 10268893331) (lf 7600878309163263246382) (lf 10268893331) (lf 10268893331)) (node (lf 1728707) (lf 1062964968028889170) (lf 1728707) (lf 1728707)) (node (lf 138554371817700) (lf 909834881834975270) (lf 138554371817700) (lf 138554371817700)) (lf 3539313)) (node (node (lf 8117414155484147122316) (lf 1080987069293920352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16040714439) (lf 909834881834975240) (lf 16040714439) (lf 16040714439)) (node (lf 16980599003) (lf 7748542345840383574084) (lf 16980599003) (lf 16980599003)) (lf 105562780467216))) (node (node (node (lf 1409359877) (lf 8855446045267516456984) (lf 1409359877) (lf 1409359877)) (node (lf 1974447) (lf 801722103908155412) (lf 1974447) (lf 1974447)) (node (lf 8191345281055680184474) (lf 846758097832935444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227913)) (node (node (lf 13892706443) (lf 136351925076026) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 846774592856358962) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 7784939556) (lf 7315726437) (lf 7315726437)) (lf 3227975)) (node (node (lf 87971199107220) (lf 1135012667535654964) (lf 87971199107220) (lf 87971199107220)) (node (lf 113812943986823) (lf 129757338304620) (lf 113812943986823) (lf 113812943986823)) (node (lf 1657395039200723052) (lf 990885383489945642) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 1335363)) (node (node (lf 1564823) (lf 9298167932724164952142) (lf 1564823) (lf 1564823)) (node (lf 131956429406352) (lf 7785480200) (lf 131956429406352) (lf 131956429406352)) (node (lf 114852675792886373586534460) (lf 945864780378947654) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981863889644191760))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (node (lf 1089971177395601554) (lf 1062930883168428052) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389402717) (lf 81371645394964) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 1204243) (lf 16644636792) (lf 1204243) (lf 1204243)) (node (lf 139100906021021) (lf 1004411581708681284) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 103361072824356) (lf 6912794663) (lf 6912794663)) (lf 3293529)) (node (node (lf 8043618171440365453450) (lf 1135024762163740724) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 882786895388639240) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 7748542335944778924082) (lf 16309182643) (lf 16309182643)) (lf 12482797626)) (node (node (lf 12953329821) (lf 105015306240008) (lf 12953329821) (lf 12953329821)) (node (lf 7852417093) (lf 882782497342259212) (lf 7852417093) (lf 7852417093)) (node (lf 1007727) (lf 1062964968565866578) (lf 1007727) (lf 1007727)) (lf 7600761203478323494936))) (node (node (node (lf 9597722763) (lf 9150512887853136592924) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 122609640030244) (lf 65424633258023) (lf 65424633258023)) (node (lf 138553297944732) (lf 8117414150532183326740) (lf 138553297944732) (lf 138553297944732)) (lf 3211559)) (node (node (lf 3556974613) (lf 136353804124246) (lf 3556974613) (lf 3556974613)) (node (lf 1581121) (lf 1004413780866187334) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 115456506216484) (lf 16846266603) (lf 16846266603)) (lf 3342691)) (node (node (lf 121506572230797) (lf 9298122889031309770816) (lf 121506572230797) (lf 121506572230797)) (node (lf 59929625469003) (lf 7784939528) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712130775) (lf 8117459208518689669180) (lf 16712130775) (lf 16712130775)) (lf 119857706909772)) (node (node (lf 1315106069256880132) (lf 666609717040283660) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804116164807) (lf 7748434228663000907788) (lf 135804116164807) (lf 135804116164807)) (lf 9445859000902036996286) (lf 123155503644696)))) (node (node (node (node (lf 1138821) (lf 109961363947544) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 1062972117002059788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 67626206978123) (lf 8707773006888699510796) (lf 67626206978123) (lf 67626206978123)) (lf 9482761497348356702400)) (node (node (lf 702640716170477700) (lf 15033172020) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648923) (lf 882810541734133802) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 8707809040083765051412) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 12282159251) (lf 7896134300734210031662) (lf 12282159251) (lf 12282159251)) (node (lf 125357748953282) (lf 120959097700444) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584210991) (lf 107759924707366) (lf 7584210991) (lf 7584210991)) (lf 3187075)) (node (node (lf 221199) (lf 1008919572671742028) (lf 221199) (lf 221199)) (node (lf 8781650092016033906830) (lf 1062957271447273480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 909834884653596740) (lf 16846250203) (lf 16846250203)) (lf 117657408552976))) (node (node (node (lf 2483134469) (lf 95667980976156) (lf 2483134469) (lf 2483134469)) (node (lf 1974417) (lf 882786897200971796) (lf 1974417) (lf 1974417)) (node (lf 1810525) (lf 945837291111481364) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 7600842263877932630150) (lf 113262583201856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311931) (lf 122607492825138) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 891810587452260388) (lf 7852630117) (lf 7852630117)) (lf 3195211)) (node (node (lf 6107144219) (lf 119860189937716) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 882782497342062600) (lf 118211393151111) (lf 118211393151111)) (node (lf 17248952557) (lf 8117414167024857743410) (lf 17248952557) (lf 17248952557)) (lf 10201096216)) (node (node (lf 2214830105) (lf 9150666042126304673878) (lf 2214830105) (lf 2214830105)) (node (lf 63228026216531) (lf 6567707499954620760076) (lf 63228026216531) (lf 63228026216531)) (node (lf 141304224653533) (lf 108859436630086) (lf 141304224653533) (lf 141304224653533)) (lf 1008916277358231568))) (node (node (node (lf 13745036271621) (lf 109961632186396) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538661834773) (lf 12818104356) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057693) (lf 7231925398996240449556) (lf 68725987057693) (lf 68725987057693)) (lf 3408159)) (node (node (lf 10134659219) (lf 14630469708) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671898730652) (lf 945863686705791044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860044900) (lf 945863679390810148) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3539291)) (node (node (lf 33537050976269) (lf 963870381587398710) (lf 33537050976269) (lf 33537050976269)) (node (lf 99740291233316286277107722) (lf 81371645247496) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389599349) (lf 945853785262669874) (lf 8389599349) (lf 8389599349)) (lf 622627)) (node (node (lf 15100813457) (lf 108858027065352) (lf 15100813457) (lf 15100813457)) (node (lf 958557) (lf 990868890009763852) (lf 958557) (lf 958557)) (node (lf 2105583) (lf 129750157590632) (lf 2105583) (lf 2105583)) (lf 9150287705672744402968))) (node (node (node (lf 11476787339) (lf 11677368366) (lf 11476787339) (lf 11476787339)) (node (lf 16577388695) (lf 6980100132) (lf 16577388695) (lf 16577388695)) (node (lf 778331) (lf 7453367392674450538516) (lf 778331) (lf 778331)) (lf 3244331)) (node (node (lf 702645114753925252) (lf 138553095848026) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1441222253865320480) (lf 1062958370959122502) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943787) (lf 129749620686884) (lf 16040943787) (lf 16040943787)) (lf 3342697)) (node (node (lf 121506840682645) (lf 9150593972437638709312) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132458639373) (lf 882803388063301640) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781943) (lf 8707773033276978577468) (lf 16577781943) (lf 16577781943)) (lf 684626311687372816)) (node (node (lf 10846928735012479320070) (lf 860280996711710732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1108007568553951430) (lf 7453331359479384997900) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067521) (lf 7895990173451506008088)))) (node (node (node (node (lf 1204359) (lf 963853888912982040) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 105013292859412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139091) (lf 990868890815528972) (lf 138003542139091) (lf 138003542139091)) (lf 3219847)) (node (node (lf 85771571798148) (lf 102266795671606) (lf 85771571798148) (lf 85771571798148)) (node (lf 138001394393243) (lf 1004418177033715754) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 990873289667346452) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 14429905047) (lf 9150593962542034059310) (lf 14429905047) (lf 14429905047)) (node (lf 125357547602052) (lf 122610311397468) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194287) (lf 115456506216486) (lf 16175194287) (lf 16175194287)) (lf 3416479)) (node (node (lf 1319055) (lf 1008926169741606988) (lf 1319055) (lf 1319055)) (node (lf 16175079631) (lf 111057654333448) (lf 16175079631) (lf 16175079631)) (node (lf 2072701) (lf 945863681672626244) (lf 2072701) (lf 2072701)) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 32439284441139) (lf 1004413777510744084) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332555816989) (lf 765693303332323348) (lf 53332555816989) (lf 53332555816989)) (lf 3408145)) (node (node (lf 1224996691971784716) (lf 131954281152576) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738221977629) (lf 1004418178241675324) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852564517) (lf 97863514603556) (lf 7852564517) (lf 7852564517)) (lf 3391821)) (node (node (lf 10537361547) (lf 117653516156980) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 990868890009567240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852679251) (lf 882803390479368242) (lf 7852679251) (lf 7852679251)) (lf 10469531676)) (node (node (lf 2214797329) (lf 12818571300) (lf 2214797329) (lf 2214797329)) (node (lf 1089990970752647314) (lf 7453151215494289850380) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153060609606910172) (lf 8707854105766852788298) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 8265123208911926280208))) (node (node (node (lf 1188963496369373188) (lf 8855274910680699322396) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 64324987412501) (lf 105015977410596) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718491165) (lf 8117369114535909539860) (lf 68725718491165) (lf 68725718491165)) (lf 3522847)) (node (node (lf 12013723795) (lf 16912449612) (lf 12013723795) (lf 12013723795)) (node (lf 532543) (lf 107764958167108) (lf 532543) (lf 532543)) (node (lf 1621361844068098148) (lf 107759924707364) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 1008916280579457088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398212802) (lf 108856349065224) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676557187077582389300) (lf 97864320352306) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 14631067738)) (node (node (lf 303139) (lf 120952655151112) (lf 303139) (lf 303139)) (node (lf 958485) (lf 801717702841647116) (lf 958485) (lf 958485)) (lf 2056431) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 11677564974) (lf 13624500363) (lf 13624500363)) (node (lf 16711688375) (lf 14966226980) (lf 16711688375) (lf 16711688375)) (node (lf 1827035) (lf 8707745989688981749780) (lf 1827035) (lf 1827035)) (lf 3326259)) (node (node (lf 85771907383428) (lf 136355548954736) (lf 85771907383428) (lf 85771907383428)) (node (lf 2105537) (lf 111063493050442) (lf 2105537) (lf 2105537)) (node (lf 9224444023324234301610) (lf 93466273333286) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309933)) (node (node (lf 103914386137229) (lf 123158724870220) (lf 103914386137229) (lf 103914386137229)) (node (lf 12249124504285601153036) (lf 97864319909896) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121131113) (lf 990895279094595644) (lf 8121131113) (lf 8121131113)) (lf 8264825971336519286800)) (node (node (lf 1400875) (lf 1004406080392364044) (lf 1400875) (lf 1400875)) (node (lf 794711) (lf 846753703544717324) (lf 794711) (lf 794711)) (lf 8657969249) (lf 864774695634239512)))) (node (node (node (node (lf 1335443) (lf 8265105198911463276568) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 122605478920212) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407855819) (lf 76973599424524) (lf 138003407855819) (lf 138003407855819)) (lf 3482023)) (node (node (lf 9731956875) (lf 12482871354) (lf 9731956875) (lf 9731956875)) (node (lf 7010609527555859234970) (lf 1062972119015325738) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 103358119854116) (lf 1990851) (lf 1990851)) (lf 3293509)) (node (node (lf 1677893641) (lf 927847081589604404) (lf 1677893641) (lf 1677893641)) (node (lf 12027736546106338197510) (lf 7785480287) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040714415) (lf 129750157590566) (lf 16040714415) (lf 16040714415)) (lf 3383707)) (node (node (lf 1269903) (lf 8265105228598277226574) (lf 1269903) (lf 1269903)) (node (lf 16174882961) (lf 115456506216456) (lf 16174882961) (lf 16174882961)) (node (lf 114852675792889672658419772) (lf 1062957271447568452) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 864770297587728400))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 990873288258060308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605901) (lf 909808493555662868) (lf 68725718605901) (lf 68725718605901)) (lf 3391763)) (node (node (lf 10805715085) (lf 14362935382) (lf 10805715085) (lf 10805715085)) (node (lf 11658900736126696767540) (lf 1062954528037240892) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7449944167) (lf 891816085010481188) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 14698111123) (lf 981897974504865844) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 81366276538376) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 7748524321546269409330) (lf 16577880275) (lf 16577880275)) (lf 548916)) (node (node (lf 6509830161) (lf 81370235961352) (lf 6509830161) (lf 6509830161)) (node (lf 958547) (lf 8707529812508821061644) (lf 958547) (lf 958547)) (node (lf 1139548160517701820) (lf 1062960570519355466) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 702645108243398680))) (node (node (node (lf 2885787659) (lf 981870486714155036) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 122608700391460) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218653) (lf 7231970434992514236436) (lf 139103322218653) (lf 139103322218653)) (lf 3260709)) (node (node (lf 14161436819) (lf 131955220676686) (lf 14161436819) (lf 14161436819)) (node (lf 1581247) (lf 107764958265412) (lf 1581247) (lf 1581247)) (node (lf 7449960491) (lf 990902974870536228) (lf 7449960491) (lf 7449960491)) (lf 3162467)) (node (node (lf 86322065875085) (lf 1008911876090331200) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634058124478159274122) (lf 6979616776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896951) (lf 8117450201319434911804) (lf 7986896951) (lf 7986896951)) (lf 16107462768)) (node (node (lf 1400995) (lf 129755190755336) (lf 1400995) (lf 1400995)) (node (lf 7852302357) (lf 765688909446594572) (lf 7852302357) (lf 7852302357)) (lf 2023647) (lf 10201169944))) (node (node (node (lf 42333143965709) (lf 12214255668) (lf 42333143965709) (lf 42333143965709)) (node (lf 2040001) (lf 115461539381286) (lf 2040001) (lf 2040001)) (node (lf 12987084341976450695200) (lf 891794097865015316) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424567)) (node (node (lf 5838675991) (lf 864786790262145070) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 122609103437898) (lf 680003) (lf 680003)) (node (lf 13429734148749317144652) (lf 97864319909926) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408241)) (node (node (lf 6936696433977169445004) (lf 1008923977697722454) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12322920488879339913230) (lf 990895278289027080) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389615675) (lf 103361878491196) (lf 8389615675) (lf 8389615675)) (lf 7084252365015470014480)) (node (node (lf 10994736874783047434250) (lf 891789698409218060) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510272537) (lf 882782499758440460) (lf 6510272537) (lf 6510272537)) (lf 17249050865) (lf 981868287690702872))))) (node (node (node (node (node (lf 548869) (lf 8265006119719660945432) (lf 548869) (lf 548869)) (node (lf 1053944579064422562) (lf 76972794044428) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120967193) (lf 891789699818504204) (lf 8120967193) (lf 8120967193)) (lf 17248952545)) (node (node (lf 86321394720907) (lf 13825065012) (lf 86321394720907) (lf 86321394720907)) (node (lf 67623924949035) (lf 12818743334) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 909808496374530068) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 10268893319) (lf 7600896323561772761134) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 1062972121699680338) (lf 1613893) (lf 1613893)) (node (lf 138554573168868) (lf 945863679390810150) (lf 138554573168868) (lf 138554573168868)) (lf 3277173)) (node (node (lf 8117414157133615890572) (lf 1117015866312949856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893165199) (lf 945863679390810120) (lf 13893165199) (lf 13893165199)) (node (lf 16980598971) (lf 8117477227315245695044) (lf 16980598971) (lf 16980598971)) (lf 13422952464))) (node (node (node (lf 2483101701) (lf 9150593950447406153752) (lf 2483101701) (lf 2483101701)) (node (lf 16174817455) (lf 1004400583371014164) (lf 16174817455) (lf 16174817455)) (node (lf 9224371956933029675162) (lf 882786895388770324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 11745222791) (lf 138550948364346) (lf 11745222791) (lf 11745222791)) (node (lf 1548349) (lf 1004406082942500914) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 846770192460890148) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 1269787) (lf 13422395444) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 666609712007053320) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657395039200723048) (lf 93466273841194) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 10939924496)) (node (node (lf 1826967) (lf 8855446079352376918102) (lf 1826967) (lf 1826967)) (node (lf 131956429357200) (lf 129750157590536) (lf 131956429357200) (lf 131956429357200)) (node (lf 139105067180253) (lf 945864781184254022) (lf 139105067180253) (lf 139105067180253)) (lf 8265006115321614434320))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (node (lf 1089973376418857106) (lf 1062972117538930708) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510321693) (lf 6567806583544469602324) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 1543675923) (lf 16913072252) (lf 1543675923) (lf 1543675923)) (node (lf 139101174472861) (lf 909834889686761540) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 1062952873400696868) (lf 16040911047) (lf 16040911047)) (lf 3359067)) (node (node (lf 1286173) (lf 1080987063388209204) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385855918146) (lf 945837291111350280) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1126035163082014898) (lf 909824988243640370) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 12886237248)) (node (node (lf 15100813469) (lf 105015977410568) (lf 15100813469) (lf 15100813469)) (node (lf 5570600981) (lf 891789696731217932) (lf 5570600981) (lf 5570600981)) (node (lf 115457138689183988937637950) (lf 1062970465587101788) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 8043483061248158040088))) (node (node (node (lf 10403029131) (lf 8265123215508996046876) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544503578646) (lf 120959097602084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138553499295900) (lf 846758100785922068) (lf 138553499295900) (lf 138553499295900)) (lf 3227943)) (node (node (lf 3557007381) (lf 123159932829786) (lf 3557007381) (lf 3557007381)) (node (lf 1441187619047702560) (lf 945864779774967878) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906726091) (lf 120953259130916) (lf 15906726091) (lf 15906726091)) (lf 3178857)) (node (node (lf 121508719730843) (lf 8265123235300205346880) (lf 121508719730843) (lf 121508719730843)) (node (lf 51132458688525) (lf 945849385739436040) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130743) (lf 891816087292264508) (lf 16712130743) (lf 16712130743)) (lf 138549404860492)) (node (node (lf 10773348927598900822020) (lf 1004384090159480844) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118211661586583) (lf 801717706465624076) (lf 118211661586583) (lf 118211661586583)) (lf 8658067577) (lf 131951596797976)))) (node (node (node (node (lf 1204357) (lf 963880281621315608) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 105012756643852) (lf 1433647) (lf 1433647)) (node (lf 104575551798932480008470554) (lf 909804098328018956) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3162371)) (node (node (lf 79174300680324) (lf 16107044916) (lf 79174300680324) (lf 79174300680324)) (node (lf 138001394393267) (lf 882798991828877354) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 945837293393559572) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 14429642899) (lf 8265069182209072152622) (lf 14429642899) (lf 14429642899)) (node (lf 109964384813188) (lf 120953259155548) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449731119) (lf 1062958370958917670) (lf 7449731119) (lf 7449731119)) (lf 3219847)) (node (node (lf 86441664369572614215221262) (lf 1135020364117164108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15101190345) (lf 107759924707336) (lf 15101190345) (lf 15101190345)) (node (lf 16846250171) (lf 8117513256112264724548) (lf 16846250171) (lf 16846250171)) (lf 119856431841296))) (node (node (node (lf 4630618117) (lf 10469408796) (lf 4630618117) (lf 4630618117)) (node (lf 16174817425) (lf 1004410478975811604) (lf 16174817425) (lf 16174817425)) (node (lf 6510321755) (lf 81370840072212) (lf 6510321755) (lf 6510321755)) (lf 3293453)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (node (lf 33539064504349) (lf 882810542942093372) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 909824986230177828) (lf 7315693637) (lf 7315693637)) (lf 3244363)) (node (node (lf 3959644179) (lf 131954818023476) (lf 3959644179) (lf 3959644179)) (node (lf 8486466157489772093634) (lf 891789696731021320) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974509) (lf 846774593460338738) (lf 1974509) (lf 1974509)) (lf 13087473688)) (node (node (lf 2214830097) (lf 9150666047623862812768) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113218) (lf 6936642381429482881036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141304224653501) (lf 1062958371496099910) (lf 141304224653501) (lf 141304224653501)) (lf 1117002668415320080))) (node (node (node (lf 9739988966106397196292) (lf 927827290380206108) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64325524299827) (lf 105014769303588) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369933) (lf 7305712375291212873748) (lf 8389369933) (lf 8389369933)) (lf 3440927)) (node (node (lf 10403094675) (lf 15033172044) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 945863680263340100) (lf 138551150198940) (lf 138551150198940)) (node (lf 1621357445551800420) (lf 990899676335603748) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3318163)) (node (node (lf 51129237020685) (lf 8855301948771138011194) (lf 51129237020685) (lf 51129237020685)) (node (lf 99740291233317385788735498) (lf 97859890610184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867061) (lf 945853786067976242) (lf 68727597867061) (lf 68727597867061)) (lf 1335372)) (node (node (lf 15101075617) (lf 122609103093768) (lf 15101075617) (lf 15101075617)) (node (lf 761877) (lf 76972793561100) (lf 761877) (lf 761877)) (lf 2105567) (lf 9297861658262689251352))) (node (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220161174) (lf 129755190755364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 7748515297854340235284) (lf 778327) (lf 778327)) (lf 3309867)) (node (node (lf 702645114753925252) (lf 131956428636256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1581245) (lf 1062972120894373958) (lf 1581245) (lf 1581245)) (node (lf 16846250187) (lf 7785480228) (lf 16846250187) (lf 16846250187)) (lf 3178861)) (node (node (lf 103914654638221) (lf 9298167925027583557696) (lf 103914654638221) (lf 103914654638221)) (node (lf 59928551661581) (lf 909824986230177800) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577650871) (lf 909830486607085628) (lf 16577650871) (lf 16577650871)) (lf 7084234350616960499728)) (node (node (lf 10847144912193109418018) (lf 860285394758287372) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 999917328870719638) (lf 8117414146134136815628) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034801) (lf 8264925054926368129048)))) (node (node (node (node (lf 1335431) (lf 1116976278525280280) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594819598) (lf 81370236092436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439131) (lf 8707854071681992327180) (lf 121510733439131) (lf 121510733439131)) (lf 3227907)) (node (node (lf 3154255887) (lf 12214435894) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 105014769811498) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1062930883168501780) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 7896026202252887867526) (lf 1080966172666970164) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 129755190755432) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 120953259130918) (lf 16040943791) (lf 16040943791)) (lf 3506557)) (node (node (lf 1564833) (lf 1117015860944044108) (lf 1564833) (lf 1564833)) (node (lf 15101190289) (lf 1062960569982205960) (lf 15101190289) (lf 15101190289)) (node (lf 68727329366109) (lf 990899677141106756) (lf 68727329366109) (lf 68727329366109)) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 13423050780) (lf 13221601413) (lf 13221601413)) (node (lf 30240126951443) (lf 945860935041040404) (lf 30240126951443) (lf 30240126951443)) (node (lf 6241869901) (lf 801722100888158228) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 1224996691971784712) (lf 136352327729216) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723839311925) (lf 103361072848956) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778560549) (lf 1062947375842476068) (lf 6778560549) (lf 6778560549)) (lf 3490125)) (node (node (lf 12550643867) (lf 131948912148532) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 76972793364488) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 8707746006181656166450) (lf 7852679219) (lf 7852679219)) (lf 1116982328255512604)) (node (node (lf 4362346521) (lf 129755190755423) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056095482002) (lf 7748299120674179547148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153060609606910140) (lf 990902976481296458) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 9298140877041540218896))) (node (node (node (lf 1188963496839159812) (lf 8265006121918684200988) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 33538661720085) (lf 122608163455012) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218715) (lf 801722104512135188) (lf 139103322218715) (lf 139103322218715)) (lf 3178789)) (node (node (lf 14161207443) (lf 117661569302606) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 107759119622212) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 909835981346619428) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 1117002671636545600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982089117834) (lf 111055640756232) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1062947376379822130) (lf 2023543) (lf 2023543)) (lf 15033172003)) (node (node (lf 319523) (lf 122610311200776) (lf 319523) (lf 319523)) (node (lf 7852499013) (lf 846753699786440716) (lf 7852499013) (lf 7852499013)) (lf 2056415) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 113261375242286) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499289) (lf 105015306240038) (lf 1499289) (lf 1499289)) (node (lf 1827031) (lf 882786898610257940) (lf 1827031) (lf 1827031)) (lf 3375413)) (node (node (lf 85772108734596) (lf 138554572243056) (lf 85772108734596) (lf 85772108734596)) (node (lf 565315) (lf 111057654505546) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 846774590507466790) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 121506572181645) (lf 136352864600140) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 882808885621522440) (lf 1695823) (lf 1695823)) (node (lf 17181909238) (lf 8707854098070271393852) (lf 17181909238) (lf 17181909238)) (lf 9150269686876188377104)) (node (node (lf 58827831894059) (lf 882810539720867852) (lf 58827831894059) (lf 58827831894059)) (node (lf 991319) (lf 7453367388276404027404) (lf 991319) (lf 991319)) (lf 8657969217) (lf 109961363750936)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855401009271242670104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176664260750) (lf 765693306889125908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410684874907) (lf 1062926485658894348) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 9731956871) (lf 119859250413626) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029098) (lf 93466273767466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 107756703236132) (lf 1990819) (lf 1990819)) (lf 3342661)) (node (node (lf 10330320810210796666888) (lf 981890277923356724) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12027736550504384708614) (lf 14966227048) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8855513644349823500462) (lf 6936777505910978658346) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473791)) (node (node (lf 1564827) (lf 8265123242996786741326) (lf 1564827) (lf 1564827)) (node (lf 131956429406408) (lf 120953259130888) (lf 131956429406408) (lf 131956429406408)) (node (lf 114852675792889672658288700) (lf 107759925002308) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 79169937899536))) (node (node (node (lf 2617319431) (lf 119857237147676) (lf 2617319431) (lf 2617319431)) (node (lf 133603213631667) (lf 1004423673115541524) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398229021) (lf 945837291111497748) (lf 51133398229021) (lf 51133398229021)) (lf 3424537)) (node (node (lf 10805715085) (lf 14631370842) (lf 10805715085) (lf 10805715085)) (node (lf 11658900736126696718364) (lf 105015977869372) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7047274567) (lf 909830483788398628) (lf 7047274567) (lf 7047274567)) (lf 3490127)) (node (node (lf 12550627467) (lf 981902372551442484) (lf 12550627467) (lf 12550627467)) (node (lf 50033081294923) (lf 765693303332175880) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880243) (lf 8117459203021131530290) (lf 16577880243) (lf 16577880243)) (lf 12215148598)) (node (node (lf 6510092321) (lf 12818087944) (lf 6510092321) (lf 6510092321)) (node (lf 679957) (lf 666609718449569804) (lf 679957) (lf 679957)) (node (lf 1153060608667254972) (lf 990907373722501202) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 7084252369413516525592))) (node (node (node (lf 5033271307) (lf 1008892084881031196) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950764785684) (lf 108858027065380) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 138553499295962) (lf 7305757411287486660628) (lf 138553499295962) (lf 138553499295962)) (lf 3309861)) (node (node (lf 1220629) (lf 138552290541646) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 107759924928580) (lf 1564859) (lf 1564859)) (node (lf 8255266859) (lf 111057654333476) (lf 8255266859) (lf 8255266859)) (lf 3195235)) (node (node (lf 103914386186389) (lf 1116998268757835840) (lf 103914386186389) (lf 103914386186389)) (node (lf 51132458688581) (lf 129749620129800) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986667575) (lf 882808888037507132) (lf 7986667575) (lf 7986667575)) (lf 16644333688)) (node (node (lf 1466531) (lf 129757338238984) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 6936777489418304241676) (lf 1761367) (lf 1761367)) (lf 2023615) (lf 113259898847256))) (node (node (node (lf 42333143932933) (lf 12482723892) (lf 42333143932933) (lf 42333143932933)) (node (lf 2039961) (lf 122609640030246) (lf 2039961) (lf 2039961)) (node (lf 17248821469) (lf 7748542319452104507412) (lf 17248821469) (lf 17248821469)) (lf 3359035)) (node (node (lf 3691175955) (lf 109962840145966) (lf 3691175955) (lf 3691175955)) (node (lf 1614019) (lf 1004423677276291154) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590604) (lf 882808885621522470) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457393)) (node (node (lf 8117288054694580748428) (lf 1117010368754810966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893198023) (lf 103361072824328) (lf 13893198023) (lf 13893198023)) (node (lf 8255135803) (lf 1062952873937961020) (lf 8255135803) (lf 8255135803)) (lf 8264843985735028801552)) (node (node (lf 10994736881380117200906) (lf 909832137485139980) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120885273) (lf 8707745985290935238668) (lf 8120885273) (lf 8120885273)) (lf 17249050849) (lf 1008889885857579032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150449835259330035736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981793255562) (lf 1062954524816015372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549304248956272664) (lf 8117477196528920117260) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 17248952513)) (node (node (lf 86321394720901) (lf 14362001460) (lf 86321394720901) (lf 86321394720901)) (node (lf 94905178124558541550665754) (lf 7785406502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 8117513229723985657876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 12282175639) (lf 927851486078681134) (lf 12282175639) (lf 12282175639)) (node (lf 11953940561512599404548) (lf 115461539659858) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 107759119400998) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 270363) (lf 1135043458961997944) (lf 270363) (lf 270363)) (node (lf 16040714383) (lf 990899676335603720) (lf 16040714383) (lf 16040714383)) (node (lf 16846315739) (lf 909834883848290372) (lf 16846315739) (lf 16846315739)) (lf 9664299024))) (node (node (node (lf 4630585349) (lf 9298167903037351002136) (lf 4630585349) (lf 4630585349)) (node (lf 1581201) (lf 1004406080929234964) (lf 1581201) (lf 1581201)) (node (lf 9224371956933029609626) (lf 891794094777729044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 13892706439) (lf 13423345728) (lf 13892706439) (lf 13892706439)) (node (lf 35738222026805) (lf 882810542271004722) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 846774590507466788) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 1946378259) (lf 113263120072756) (lf 1946378259) (lf 1946378259)) (node (lf 118210990497927) (lf 76968229961736) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194349) (lf 7231970451485188653106) (lf 16175194349) (lf 16175194349)) (lf 10200834072)) (node (node (lf 1564815) (lf 9150593984532266614870) (lf 1564815) (lf 1564815)) (node (lf 1728595) (lf 666609713080860684) (lf 1728595) (lf 1728595)) (node (lf 139105067180221) (lf 990900776652734534) (lf 139105067180221) (lf 139105067180221)) (lf 109960827076624))) (node (node (node (lf 108861718642823) (lf 783712100559470620) (lf 108861718642823) (lf 108861718642823)) (node (lf 8929061901273685835922) (lf 105013293514772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057741) (lf 765693307493105684) (lf 68725987057741) (lf 68725987057741)) (lf 3522845)) (node (node (lf 5570453523) (lf 13825065036) (lf 5570453523) (lf 5570453523)) (node (lf 105565801365660) (lf 909834883244310596) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577781959) (lf 103361878130724) (lf 16577781959) (lf 16577781959)) (lf 3391835)) (node (node (lf 33537051025421) (lf 1135030259721961524) (lf 33537051025421) (lf 33537051025421)) (node (lf 99739700883462732043010058) (lf 81370839941128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121131123) (lf 909824989048946738) (lf 8121131123) (lf 8121131123)) (lf 1638563)) (node (node (lf 10805780625) (lf 107764957872136) (lf 10805780625) (lf 10805780625)) (node (lf 7852417045) (lf 909804095509135372) (lf 7852417045) (lf 7852417045)) (node (lf 2105595) (lf 120954064535644) (lf 2105595) (lf 2105595)) (lf 8264843990133075312664))) (node (node (node (lf 11476770955) (lf 9298167905236374257692) (lf 11476770955) (lf 11476770955)) (node (lf 12282388631) (lf 122610311200804) (lf 12282388631) (lf 12282388631)) (node (lf 1826911) (lf 8707709960891962720276) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 86321931657363) (lf 131956025983066) (lf 86321931657363) (lf 86321931657363)) (node (lf 1441222253865320508) (lf 990900776048754758) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15906726059) (lf 1062970465587003428) (lf 15906726059) (lf 15906726059)) (lf 3211625)) (node (node (lf 88521223348365) (lf 9298140903429819285568) (lf 88521223348365) (lf 88521223348365)) (node (lf 59928551710733) (lf 93466273333256) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880279) (lf 8117477222917199183932) (lf 16577880279) (lf 16577880279)) (lf 5756068777307456864272)) (node (node (lf 10773348927598900822020) (lf 105012755988492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 135804116164759) (lf 801717707270930444) (lf 135804116164759) (lf 135804116164759)) (lf 8658067569) (lf 136349643374616)))) (node (node (node (node (lf 1335429) (lf 1008916277895102488) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 76973599350796) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 945832894541742092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075)) (node (node (lf 85771571798154) (lf 16643981364) (lf 85771571798154) (lf 85771571798154)) (node (lf 103916399583387) (lf 1004410480452206634) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 990873288862040084) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 12282159239) (lf 8265105211006091182126) (lf 12282159239) (lf 12282159239)) (node (lf 1026930679425286276) (lf 120959097798748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194347) (lf 108859436351526) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 1319067) (lf 981902372551442508) (lf 1319067) (lf 1319067)) (node (lf 16174932169) (lf 909835981346619400) (lf 16174932169) (lf 16174932169)) (node (lf 16846119099) (lf 945863680867319876) (lf 16846119099) (lf 16846119099)) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (node (lf 131954281660560) (lf 891794096455729172) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332555817037) (lf 1062930883167944724) (lf 53332555817037) (lf 53332555817037)) (lf 3326221)) (node (node (lf 9346855575561) (lf 119859653066816) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860085) (lf 1004410481660166204) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 945853783786012708) (lf 7315693605) (lf 7315693605)) (lf 3293515)) (node (node (lf 6107389979) (lf 138551887888436) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 909804095508938760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105585) (lf 846774594265645106) (lf 2105585) (lf 2105585)) (lf 1116982327987077144)) (node (node (lf 4362346525) (lf 12818571272) (lf 4362346525) (lf 4362346525)) (node (lf 981902380672499858) (lf 7231790286609372577804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141304224522429) (lf 945866979402203210) (lf 141304224522429) (lf 141304224522429)) (lf 1134986279256686608))) (node (node (node (lf 9739988966106397196292) (lf 1008892084880834588) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 29140480991253) (lf 122606955348004) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241755165) (lf 7453286327881157722132) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 12013707411) (lf 16107044940) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550108) (lf 1004418178778546244) (lf 138551351550108) (lf 138551351550108)) (node (lf 1621361843598311524) (lf 107759119400996) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375457)) (node (node (lf 51131384569877) (lf 109963645648954) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 103358119837704) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121131061) (lf 990889781536456754) (lf 8121131061) (lf 8121131061)) (lf 13825761358)) (node (node (lf 8265006124671490523280) (lf 115455096930312) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 958533) (lf 1062926485121433612) (lf 958533) (lf 958533)) (lf 2105535) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 102266258800686) (lf 11476885643) (lf 11476885643)) (node (lf 1581239) (lf 129757338239012) (lf 1581239) (lf 1581239)) (node (lf 778319) (lf 8117450179329202356244) (lf 778319) (lf 778319)) (lf 3359023)) (node (node (lf 85772108734610) (lf 136354475212896) (lf 85772108734610) (lf 85772108734610)) (node (lf 17248559293) (lf 108859436556358) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 129750157590564) (lf 16846250155) (lf 16846250155)) (lf 3195245)) (node (node (lf 121506840682637) (lf 117661166649420) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625468941) (lf 945853783786012680) (lf 59929625468941) (lf 59929625468941)) (node (lf 9150697582724241866934) (lf 945859282820808764) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 684626313297985552)) (node (node (lf 10847144907794593103878) (lf 1004400582834143244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1108007568553951382) (lf 846753702739410956) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658034785) (lf 9150368770466037219352)))) (node (node (node (node (lf 1204363) (lf 8265069170114444247064) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 122605478903828) (lf 11745452175) (lf 11745452175)) (node (lf 138003542139083) (lf 990868891620835340) (lf 138003542139083) (lf 138003542139083)) (lf 3293443)) (node (node (lf 5301739535) (lf 105565599039546) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109995) (lf 93465468461098) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 81371645935636) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 1253401) (lf 109964048203828) (lf 1253401) (lf 1253401)) (node (lf 12027736550504854511682) (lf 129749620686943) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911055) (lf 120954064437286) (lf 16040911055) (lf 16040911055)) (lf 3539325)) (node (node (lf 1826977) (lf 1135039055815114828) (lf 1826977) (lf 1826977)) (node (lf 16175079625) (lf 111058459639816) (lf 16175079625) (lf 16175079625)) (node (lf 68727329366077) (lf 8707854102468317904964) (lf 68727329366077) (lf 68727329366077)) (lf 783705503489703952))) (node (node (node (lf 13221666949) (lf 10469605404) (lf 13221666949) (lf 13221666949)) (node (lf 32439150206995) (lf 945837291984273428) (lf 32439150206995) (lf 32439150206995)) (node (lf 8389369947) (lf 882786895388786708) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 9731956877) (lf 138551351017536) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311901) (lf 105015977771068) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 97864319909924) (lf 15906676933) (lf 15906676933)) (lf 3359055)) (node (node (lf 14698127515) (lf 138546787221556) (lf 14698127515) (lf 14698127515)) (node (lf 13490512069) (lf 1062926485121237000) (lf 13490512069) (lf 13490512069)) (node (lf 7986896979) (lf 882803391284674610) (lf 7986896979) (lf 7986896979)) (lf 11678277678)) (node (node (lf 6509830169) (lf 105012755791880) (lf 6509830169) (lf 6509830169)) (node (lf 761939) (lf 8117234002149041668108) (lf 761939) (lf 761939)) (node (lf 1153060609606779068) (lf 1062960569982451786) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9298167898639304491024))) (node (node (node (lf 1138699) (lf 8855301932278463594524) (lf 1138699) (lf 1138699)) (node (lf 64325524299813) (lf 107764957872164) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709890977949) (lf 8707664924895688933396) (lf 123709890977949) (lf 123709890977949)) (lf 3195173)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 1062957271447494724) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 1062958370958917668) (lf 7315742795) (lf 7315742795)) (lf 3514795)) (node (node (lf 85837127663780156267462668) (lf 963875879145537600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1053955576127045770) (lf 115454224138248) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147479) (lf 7453367414664683094076) (lf 8121147479) (lf 8121147479)) (lf 15033720928)) (node (node (lf 352291) (lf 12818645000) (lf 352291) (lf 352291)) (node (lf 6241689621) (lf 882782497342275596) (lf 6241689621) (lf 6241689621)) (lf 2056383) (lf 105563317338136))) (node (node (node (lf 1155085) (lf 123156980039726) (lf 1155085) (lf 1155085)) (node (lf 2039991) (lf 107758515421222) (lf 2039991) (lf 2039991)) (node (lf 1827023) (lf 7748524305053594992660) (lf 1827023) (lf 1827023)) (lf 3424565)) (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1062972121162809418) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 882803388063301670) (lf 68727060930637) (lf 68727060930637)) (lf 3285391)) (node (node (lf 121508719730837) (lf 138551887888460) (lf 121508719730837) (lf 121508719730837)) (node (lf 12322920488879339946054) (lf 891816085010481160) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2056315) (lf 990895279899902012) (lf 2056315) (lf 2056315)) (lf 85771570872336)) (node (node (lf 10994520702000933650442) (lf 882782499154460684) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 712729) (lf 7748515293456293724172) (lf 712729) (lf 712729)) (lf 8657838145) (lf 83567984410648)))) (node (node (node (node (lf 1089541) (lf 9150548914451132366872) (lf 1089541) (lf 1089541)) (node (lf 1581231) (lf 1004396185324437524) (lf 1581231) (lf 1581231)) (node (lf 138003407855771) (lf 81366410887188) (lf 138003407855771) (lf 138003407855771)) (lf 3178761)) (node (node (lf 13892722831) (lf 123157785346106) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 122606955954218) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 108856349081636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439)) (node (node (lf 10268893333) (lf 1008911876090232884) (lf 10268893333) (lf 10268893333)) (node (lf 118211393167559) (lf 129755190820972) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974385) (lf 846770195413827626) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 1826971) (lf 9298140911126400680014) (lf 1826971) (lf 1826971)) (node (lf 123159128375440) (lf 1062970465587003400) (lf 123159128375440) (lf 123159128375440)) (node (lf 114852675792889672121417788) (lf 1062957271984472132) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 927820693310439440))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (node (lf 837769598262853778) (lf 81370840555540) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718605853) (lf 81370840088596) (lf 68725718605853) (lf 68725718605853)) (lf 3375389)) (node (node (lf 1187981) (lf 15034024032) (lf 1187981) (lf 1187981)) (node (lf 106115557187741) (lf 122608163913788) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 945859281344233508) (lf 7047274535) (lf 7047274535)) (lf 3539279)) (node (node (lf 14698111115) (lf 1008923970718318644) (lf 14698111115) (lf 14698111115)) (node (lf 58829174317131) (lf 801722100888010760) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846315731) (lf 8707755013380910923826) (lf 16846315731) (lf 16846315731)) (lf 12214362166)) (node (node (lf 10805813401) (lf 14965571592) (lf 10805813401) (lf 10805813401)) (node (lf 6241804357) (lf 76968364376076) (lf 6241804357) (lf 6241804357)) (node (lf 1056891) (lf 990907374527807570) (lf 1056891) (lf 1056891)) (lf 900805697581842456))) (node (node (node (lf 2885902347) (lf 1134992876326453276) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 115461539381284) (lf 1499191) (lf 1499191)) (node (lf 123160135155868) (lf 7453331363877431509012) (lf 123160135155868) (lf 123160135155868)) (lf 3326245)) (node (node (lf 29139004497941) (lf 123159664394326) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564855) (lf 122608700784708) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 1062960569982205988) (lf 7181262891) (lf 7181262891)) (lf 3228003)) (node (node (lf 121506572230805) (lf 1135012667535753280) (lf 121506572230805) (lf 121506572230805)) (node (lf 59928551710789) (lf 7784923144) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130803) (lf 8707746011679214305340) (lf 16712130803) (lf 16712130803)) (lf 16644595832)) (node (node (lf 1315079680977813508) (lf 12818743304) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5839151175) (lf 7231925394598193938444) (lf 5839151175) (lf 5839151175)) (lf 1958111) (lf 117657945423896))) (node (node (node (lf 9887580933094851559428) (lf 12885426228) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 136352328237208) (lf 122610311200806) (lf 136352328237208) (lf 136352328237208)) (node (lf 15101304993) (lf 8117477200926966628372) (lf 15101304993) (lf 15101304993)) (lf 3440955)) (node (node (lf 5838659603) (lf 927837185984856110) (lf 5838659603) (lf 5838659603)) (node (lf 1630403) (lf 115455701016658) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 1062952873400696870) (lf 131957302051044) (lf 131957302051044)) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 1135024767264325718) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16040714443) (lf 1062952873400696840) (lf 16040714443) (lf 16040714443)) (node (lf 16980599027) (lf 7453376426261984362564) (lf 16980599027) (lf 16980599027)) (lf 95667175669776)) (node (node (lf 102816082649227) (lf 1004413776973873164) (lf 102816082649227) (lf 102816082649227)) (node (lf 991329) (lf 882782500563746828) (lf 991329) (lf 991329)) (lf 17249050817) (lf 1080947480969248792))))) (node (node (node (node (node (lf 1106053) (lf 9298023787849274884120) (lf 1106053) (lf 1106053)) (node (lf 1053944578863022218) (lf 1062926485121916940) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1794139) (lf 909804097522712588) (lf 1794139) (lf 1794139)) (lf 17248821441)) (node (node (lf 702640716170477700) (lf 14630469684) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 14966226982) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 945837292588253204) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 14429659287) (lf 1008916279371497518) (lf 14429659287) (lf 14429659287)) (node (lf 125907571875973) (lf 122609640308818) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584211023) (lf 1062957271447273510) (lf 7584211023) (lf 7584211023)) (lf 3449251)) (node (node (lf 221207) (lf 981897974504865868) (lf 221207) (lf 221207)) (node (lf 131405532717199) (lf 107759119400968) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315707) (lf 8707773037675025088580) (lf 16846315707) (lf 16846315707)) (lf 113259361976336))) (node (node (node (lf 1409392645) (lf 9150666008041444212760) (lf 1409392645) (lf 1409392645)) (node (lf 1974465) (lf 882810540257738772) (lf 1974465) (lf 1974465)) (node (lf 9224371956382669815962) (lf 909808493555646484) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178765)) (node (node (lf 13892968591) (lf 12885524544) (lf 13892968591) (lf 13892968591)) (node (lf 35738222026781) (lf 1004410480989077554) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 882803388063301668) (lf 7047258149) (lf 7047258149)) (lf 3162443)) (node (node (lf 3959660571) (lf 117661166649396) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 846753699786227720) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974511) (lf 7453331380370105925682) (lf 1974511) (lf 1974511)) (lf 10939990040)) (node (node (lf 8191210140627507527822) (lf 9298167937122211463254) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6107619411) (lf 666609713215078412) (lf 6107619411) (lf 6107619411)) (node (lf 139105067049149) (lf 1062958370959196230) (lf 139105067049149) (lf 139105067049149)) (lf 963880281084444688))) (node (node (node (lf 13745036271623) (lf 864776894657495068) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538661834789) (lf 122605479559188) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555702301) (lf 6936777493816350752788) (lf 53332555702301) (lf 53332555702301)) (lf 3359007)) (node (node (lf 82814444134824463330082835) (lf 14362001484) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138551351550138) (lf 1004413780731969604) (lf 138551351550138) (lf 138551351550138)) (node (lf 135255904018630) (lf 909834881834975268) (lf 135255904018630) (lf 135255904018630)) (lf 3490139)) (node (node (lf 51129237069837) (lf 109963377213494) (lf 51129237069837) (lf 51129237069837)) (node (lf 99740291179273090748661770) (lf 1062930883167813640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679221) (lf 8117513246216660074546) (lf 7852679221) (lf 7852679221)) (lf 1638595)) (node (node (lf 15100813465) (lf 122608700391432) (lf 15100813465) (lf 15100813465)) (node (lf 761925) (lf 945832893064970252) (lf 761925) (lf 761925)) (node (lf 2105591) (lf 1062970466124005468) (lf 2105591) (lf 2105591)) (lf 8855139800492854706200))) (node (node (node (lf 13624254603) (lf 9150666010240467468316) (lf 13624254603) (lf 13624254603)) (node (lf 16577388723) (lf 12818645028) (lf 16577388723) (lf 16577388723)) (node (lf 794719) (lf 846758101591228436) (lf 794719) (lf 794719)) (lf 3162411)) (node (node (lf 86321931657349) (lf 136354072559706) (lf 86321931657349) (lf 86321931657349)) (node (lf 11806492703664705601568) (lf 108858631249990) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 120954064437284) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 103914654638229) (lf 8855446067257749012544) (lf 103914654638229) (lf 103914654638229)) (node (lf 59929625468997) (lf 846774590507466760) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781975) (lf 909830485801779260) (lf 16577781975) (lf 16577781975)) (lf 83572547584016)) (node (node (lf 30239724199943) (lf 122604942032908) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804116066455) (lf 7231970430594467725324) (lf 135804116066455) (lf 135804116066455)) (lf 8658067553) (lf 138548666662936)))) (node (node (node (node (lf 1138823) (lf 1117002668952191000) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 122604942688268) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439179) (lf 945832895347048460) (lf 121510733439179) (lf 121510733439179)) (lf 3195139)) (node (node (lf 85771370446980) (lf 16912449588) (lf 85771370446980) (lf 85771370446980)) (node (lf 138001394393259) (lf 1004411579963850794) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 8707854076080038838292) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 14429642887) (lf 9150548926545760272430) (lf 14429642887) (lf 14429642887)) (node (lf 1026930679425286276) (lf 120954064461916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 111057654333478) (lf 16175194319) (lf 16175194319)) (lf 3391869)) (node (node (lf 1319063) (lf 1117010363385823308) (lf 1319063) (lf 1319063)) (node (lf 13893181585) (lf 945866977925742600) (lf 13893181585) (lf 13893181585)) (node (lf 9298289549712696230074) (lf 8707809066472044118084) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 131951059927056))) (node (node (node (lf 4630814725) (lf 102265050841116) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 909808494965243924) (lf 1466419) (lf 1466419)) (node (lf 68725987057755) (lf 81371645378580) (lf 68725987057755) (lf 68725987057755)) (lf 3375377)) (node (node (lf 18143082815497) (lf 123158187999296) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723570860061) (lf 945859282216828988) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 990889780730806308) (lf 7852564549) (lf 7852564549)) (lf 3342667)) (node (node (lf 10537361555) (lf 113254932774964) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 945832893064773640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 8117450195821876772914) (lf 1990771) (lf 1990771)) (lf 10940022812)) (node (node (lf 6509830173) (lf 122605479125012) (lf 6509830173) (lf 6509830173)) (node (lf 1089988771729391762) (lf 7305577262904345001996) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104127525053) (lf 990902975675990090) (lf 139104127525053) (lf 139104127525053)) (lf 9150548910053085855760))) (node (node (node (lf 1188959098322862084) (lf 1080949679992504348) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412517) (lf 122607492284452) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 7748434233061047418900) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 14161191059) (lf 16643981388) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 990899676537126980) (lf 1564735) (lf 1564735)) (node (lf 1621361844068098150) (lf 1062957271447273508) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3408225)) (node (node (lf 85837127537679366701088780) (lf 109964048302144) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 120410416439435) (lf 107756703219720) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389566517) (lf 990889782341763122) (lf 8389566517) (lf 8389566517)) (lf 14362632278)) (node (node (lf 1335331) (lf 120959097602056) (lf 1335331) (lf 1335331)) (node (lf 565269) (lf 76973598867468) (lf 565269) (lf 565269)) (lf 2056439) (lf 10200973336))) (node (node (node (lf 13624369291) (lf 13423198254) (lf 13624369291) (lf 13624369291)) (node (lf 12953510041) (lf 7785406500) (lf 12953510041) (lf 12953510041)) (node (lf 1843423) (lf 882786897804951572) (lf 1843423) (lf 1843423)) (lf 3506479)) (node (node (lf 83572884127876) (lf 138553498501216) (lf 83572884127876) (lf 83572884127876)) (node (lf 1581217) (lf 1004418179181199434) (lf 1581217) (lf 1581217)) (node (lf 15772246187) (lf 882798990016725030) (lf 15772246187) (lf 15772246187)) (lf 3244397)) (node (node (lf 121508719763613) (lf 119860189937740) (lf 121508719763613) (lf 121508719763613)) (node (lf 12249052438445024641036) (lf 990889780730806280) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2039929) (lf 945859283626115132) (lf 2039929) (lf 2039929)) (lf 7895891089861657165840)) (node (node (lf 10847144912192639614982) (lf 860290892316508172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1108007568553853078) (lf 8707709956493916209164) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8658034753) (lf 9297942723055982067736)))) (node (node (node (node (lf 1335435) (lf 9150512885654113337368) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 105013292875796) (lf 16040452267) (lf 16040452267)) (node (lf 121510733373595) (lf 1062926485121990668) (lf 121510733373595) (lf 121510733373595)) (lf 3318163)) (node (node (lf 5301985295) (lf 13423296570) (lf 5301985295) (lf 5301985295)) (node (lf 138001260109979) (lf 1062954526829281322) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 1062930883705405460) (lf 1925283) (lf 1925283)) (lf 3227973)) (node (node (lf 1677910025) (lf 105558217064500) (lf 1677910025) (lf 1677910025)) (node (lf 12027664488512300269574) (lf 12818743400) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911023) (lf 7785480230) (lf 16040911023) (lf 16040911023)) (lf 3359103)) (node (node (lf 1269911) (lf 1135043453861691468) (lf 1269911) (lf 1269911)) (node (lf 15101141137) (lf 1062964968028782600) (lf 15101141137) (lf 15101141137)) (node (lf 114852675792889672658419804) (lf 990899677946413124) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 837748699420852240))) (node (node (node (lf 107762072780933) (lf 113260167282716) (lf 107762072780933) (lf 107762072780933)) (node (lf 32439284424723) (lf 1004418175557320724) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241869853) (lf 891794094777745428) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 1187983) (lf 1638476) (lf 1187983) (lf 1187983)) (node (lf 68723570810909) (lf 103361073111100) (lf 68723570810909) (lf 68723570810909)) (node (lf 15839568068) (lf 882808885621522468) (lf 15839568068) (lf 15839568068)) (lf 3408207)) (node (node (lf 12550627475) (lf 963883575726948404) (lf 12550627475) (lf 12550627475)) (node (lf 13490503876) (lf 76973598670856) (lf 13490503876) (lf 13490503876)) (node (lf 8255332435) (lf 7453376416366379712562) (lf 8255332435) (lf 8255332435)) (lf 1335348)) (node (node (lf 4362346513) (lf 76972189384712) (lf 4362346513) (lf 4362346513)) (node (lf 680005) (lf 666609717644263436) (lf 680005) (lf 680005)) (node (lf 9445872513899808129212) (lf 111058459885642) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 85772107743256))) (node (node (node (lf 1006739467) (lf 109961632383004) (lf 1006739467) (lf 1006739467)) (node (lf 64325524299797) (lf 107758515421220) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766813) (lf 801722105317441556) (lf 139103053766813) (lf 139103053766813)) (lf 3227941)) (node (node (lf 14161240211) (lf 123159127523406) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 1062972120760156228) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 108859436351524) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 85837127663781805736230924) (lf 981890277923455040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173196812426) (lf 120952453365768) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 7748515319844572790844) (lf 8121147447) (lf 8121147447)) (lf 15033172035)) (node (node (lf 417827) (lf 6980100104) (lf 417827) (lf 417827)) (node (lf 7852498965) (lf 76973598883852) (lf 7852498965) (lf 7852498965)) (lf 2023663) (lf 13423018008))) (node (node (node (lf 15944059559947) (lf 138550143057966) (lf 15944059559947) (lf 15944059559947)) (node (lf 1581209) (lf 122608700391462) (lf 1581209) (lf 1581209)) (node (lf 1843297) (lf 891794097059708948) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 3691192343) (lf 837765192095268910) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 111058459811914) (lf 614467) (lf 614467)) (node (lf 13429788193594314408036) (lf 1062947375842476070) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375473)) (node (node (lf 121508719730829) (lf 981902379933450326) (lf 121508719730829) (lf 121508719730829)) (node (lf 12322920488879339945998) (lf 945859281344233480) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389615707) (lf 1062952873401057340) (lf 8389615707) (lf 8389615707)) (lf 702640710196887568)) (node (node (lf 10994736881380318601250) (lf 1004410478438940684) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8120967255) (lf 8117450174931155845132) (lf 8120967255) (lf 8120967255)) (lf 17249050873) (lf 927825091356950552)))) (node (node (node (node (lf 872488965) (lf 9298122867041077215256) (lf 872488965) (lf 872488965)) (node (lf 1433745) (lf 801722101760671764) (lf 1433745) (lf 1433745)) (node (lf 9224371956933029675210) (lf 801722100888141844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211529)) (node (node (lf 11745222795) (lf 131953878499386) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150619963546) (lf 860290894866645042) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 120952453382180) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 10805780629) (lf 1080969471201902644) (lf 10805780629) (lf 10805780629)) (node (lf 127007486189767) (lf 129750157590623) (lf 127007486189767) (lf 127007486189767)) (node (lf 70926084186217) (lf 882798992432857130) (lf 70926084186217) (lf 70926084186217)) (lf 3539327)) (node (node (lf 1237135) (lf 9150593980134220103758) (lf 1237135) (lf 1237135)) (node (lf 131955221397648) (lf 129749620686856) (lf 131955221397648) (lf 131955221397648)) (node (lf 114852565098911132447113276) (lf 909835984165224518) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 963849490866274320))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322978) (lf 122605479460884) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510321741) (lf 1062930883167961108) (lf 6510321741) (lf 6510321741)) (lf 3391773)) (node (node (lf 1319057) (lf 16107765872) (lf 1319057) (lf 1319057)) (node (lf 139101174472891) (lf 891820484734795844) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449927751) (lf 990895278289027108) (lf 7449927751) (lf 7449927751)) (lf 3178841)) (node (node (lf 14698373275) (lf 1080981565829988404) (lf 14698373275) (lf 14698373275)) (node (lf 58829979623499) (lf 846758097832804360) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846315699) (lf 891810590539431986) (lf 16846315699) (lf 16846315699)) (lf 12483584058)) (node (node (lf 10805813393) (lf 105014769303560) (lf 10805813393) (lf 10805813393)) (node (lf 6241804309) (lf 846753699786424332) (lf 6241804309) (lf 6241804309)) (node (lf 1056879) (lf 115456506396754) (lf 1056879) (lf 1056879)) (lf 702645109854011416))) (node (node (node (lf 5033517067) (lf 7896134290838605381660) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 115455096930340) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232520860) (lf 7748479269057321205780) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162407)) (node (node (lf 1946361877) (lf 131955757547606) (lf 1946361877) (lf 1946361877)) (node (lf 1564847) (lf 909835982755938374) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 111058459639844) (lf 16040960235) (lf 16040960235)) (lf 3309923)) (node (node (lf 103914386186381) (lf 8265105220901695832128) (lf 103914386186381) (lf 103914386186381)) (node (lf 42336231399437) (lf 103358119854088) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 882808888842813500) (lf 16712130791) (lf 16712130791)) (lf 16912769148)) (node (node (lf 1315106070263537698) (lf 7785406472) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7986667591) (lf 7305712370893166362636) (lf 7986667591) (lf 7986667591)) (lf 1958079) (lf 119856968712216))) (node (node (node (lf 9887797105876965343236) (lf 1638452) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1531963) (lf 12818645030) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 909808495569223700) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506491)) (node (node (lf 5838921751) (lf 1008901980485484590) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 122609640210514) (lf 1663171) (lf 1663171)) (node (lf 138554573168874) (lf 103361878130726) (lf 138554573168874) (lf 138554573168874)) (lf 3506545)) (node (node (lf 8117414157133615939724) (lf 1117012567778066522) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893197967) (lf 103361878130696) (lf 13893197967) (lf 13893197967)) (node (lf 16980599019) (lf 891820485338775620) (lf 16980599019) (lf 16980599019)) (lf 9664102416)) (node (node (lf 129205167055019) (lf 1004418175020449804) (lf 129205167055019) (lf 129205167055019)) (node (lf 794649) (lf 891789699013197836) (lf 794649) (lf 794649)) (lf 17249018097) (lf 1134990677303001112))))))
set_option maxRecDepth 524288 in
private def p21963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170a242c6db0909194636c84848c9f1b84242464d8dbe12120c5c64f0315192e326818a8c8f19440c546398c96062a30ac6470315031e31c80c6800b185400246138c260012307c60f0009182e305800485a700d46f2428585a60a121bac46d06e90de62368378868b0bdc1a2434985ee0d221a1c2f7068532161e78c84814707640514deb85f637aa73cc2db1cf103ce23880f29cdb11bc7364e4f88e6393a732c2db1cc939ae1808e6a9d0b06e47254e218bea388271cc2ff1c7138ee17f8e3a9c8715047214e2785fe389a741c4ad1c2138060ed8e008b170b4c2c54e3385fe38ca70fc2f51c3d0c460198310861b0bec1864df585b637d210dc2df04350e2623a838884030764100420583b20812101c1d90405107e238841e86130bec184435985fe0d621a9c2ff06a50d4617f8350915b076c456426b85ba09aa1d5c30107550a8616d82a085370b6c14d429985b60a62103c1d9040d08f60ed823c8483076c12043b386020eca1d6c30107590cc617e833087df11cc1f743ed88e60fb2122c1db048908fe0ed823e8487076c121420983b20822199c2fd06650cbe17e832e86570bf4195432d85fa0cb21aac2ff06a90d5e17f835687630c041d843e988e60fa21f5c47307d511fe237847e884f11c4213442388e2108a210c4710841109623884249bab0bfc6ea4e69860239a272bc1d91cad37f62398dfc8307076c0c14e8182ea03b231dc7070c751926324818a8cf31c1c33c4e71826605e2681cd031ce1028e10a80690409027e051809f003539fe1dc83d1079a31aa1d7c301075d340e73f8c3b07b2340a73fc3c5078230d2739c1071ce539f609381509b1b0f641e28d8c9cf704f404c81a68daf06bc36b81510c8b1a443224e798b060a6a40cc40107fa0fcc40c4c0b86ba0dac6054e7798e60eec6c84e758b8e173c2d843af8a820eba739c4730ace0c8c1f74e71988234441e18d08875f03641d743a782520e9c2054dfb806237ea737c46f038e17ec23f429d85b60a72736c1c708fd39ae06783b09cd311c423983aa9ccf0c0406783ae9ccb160c14e4e6386020eba730c4bb007a133472fc0511be31b9c311c6cb0c4519b66f8866c9cbb024c109429f85b60a7a72dc2db0b060a7a72cc13302fd395e2778071040d39562f1854b0b35394e25284cc9ca3145c289849c9813075402c81fa980b0cdc1c0833297ef0fec1fc898297e72fcc6028bf706ba304a602cbf3180a0d6c5fd4c0586c22fce6048c0506ce2fca727c10707d936561b1835f1b291b760c6819702411a6636586988cd30d9c1b48b348b1f1224245858e8cc7038c0a846338bfa16da2acc1b90be2119c28482d7012609fc36686d10e321bf4323866d0e2e18cc37d8e4d042602c405985210a4607c425e803b00b2007c26b84a103f619ac33486cb0e0a185436e8663000a12140f780fb0ab2062c2e181230aea0a7a726c50905ae024c10846f98e1e1c4437c4e4b88ce17c423c4e0d8952008c7064e498952165427d4e4785fa11d423983329c8b333c2548cd09c8703641d9426385aa098a720c61f0d2938861688e209c7f00941824e3d85fa010405383329c77019c1a94e39826a04c41a94e378e3219b271ac6cf0c7f1c4431f457d9be21ad2048c57f0afa1272046c08d00120242719c06706a938c6275835506a2005c2c2849c9c5f06240584e2d8b02115c2db4e2b82521032714c5090a45389e03383569c4b119c0dd8e2108f2388e34686d38daa1b4a710c1bb05d1162e2bd812d0509143616d858b0a1a17820c1c54101b209020c0c181031a060a0f1c4a703c5387e260803f063538760f08e1b809e1c2e32a861f8e16187a70cc0bd0115385e2fc85b09c2b1bbc32b4e138b260db427d4e1183a200a40f24e0f89aa13e2706c1d104aa0792705c4d709f1382618284fb1c0f1a5c377c7050ddd185e34c86171c0b196c0f04e038ca60782353c6a70e121a4a24cc6a70e12194a188c49909160c42700c53f0b1a090a6ffc4b104b207926fec56b02220fb2313c6a70e12189a186c033061903ce2c0842281db03cc00580ec9bf701940434df785fe37da6fcc4d506c213ea6fbc4ef00e20d526fac58b053537ce06580c9034d37b6266865f9bda197a6f4c4bb1bd2000a2ddc4750a320e22185c2fb061516e62dc85c50b751a8e36586a29be31c6437b469d8e121a9a306c60d0d3937be34e8ded8e121b8a333c7090ccd37ae25a83109bd31a8c26686170dcd379e34f86a88dcb041c0d340038006000425d83188c231844372469f8c221a7a187c2fb061d379617d83108dd713ec35387090dd5378e2f285228cc31c2c3304de1819a03c2356c6170d59377e384865e9bbb12f42664ddb819e03c2281c6d109ff1bf4319410d8a06122427f4109821a042400d4dd98206040400d461b812602ca173c2d105cd186628485f108d2024c0dc84790d9a1b4430d86190d8618cc37d840d01620d9429048ad819a090240ec3ff07fa0fc440e489b915a0a9444d842b113922b6456842b115d375e0c7819702fd264e409899307f2263a6eac131026a0d5a6e9c36b1aa937460c8819902fd2fae5f58bef06d235ca5f5c36b06ce2faa0f0c1d103c1373e5ed8bbf049e2fc26e6c03101e132161db83c71909372e6e58dcd003e008c5d24dcd9b962ce40148b229b970084013802d1649) (q (ReplayFast.packedGroup 6 0x28ca7b4c0150016022a7b3c3c114893d9612c8ad89ec70b6c16e8ee0960b0f341db8b049ec300ec0284f5f802a02f40444f5d9e4e2b2416d82dd1dc22b641e28a269c2b135c3824af19c2a13e2549c0ab1e2927ee0278df10995082626b84d51526082457849e993d208244fd4f5b8976132a7acc02f004a26ea561c05900b62a241048ac28c9b1a8c3264f579eae129c2528a549eaf2b442598a668c7319e431c4f558a3a13f27a9c487091e13f27a8c40f07553d3e01e80509e9b045478e4f4b800e00440774f4980b201fa7a3c61109953d1630b83049e8312ec01e80231e8207827a1c65d03c1082616d82df09de01c41044f418ca6196c32a860d0c46184418d80511e7f0fec26641e38046093c0f14f3d89ae194279dc00b1bc93ce624783549e6f129c75b81e28e171c2c0f04f35894615c47304f338d3e183a798c373015614741cf4005800a196a713c4e31c4d3cbe16f82d90a5602f41164ecb9d960542796c05b0cb618ac040431589760c52795c40f1c4d3ca602f84dd06911b8602d80808aa3196437085509e4f0b6c16e8f2581b215041224f238dde13da790cf2100fd3c7e16d82df1e3d2a0e16d82df1d5929fe0b882c494930a9c43d4a17942e2922539c0590101285e50b8a7314fe093c5414f218c52195a6e6c1731b993c7e03282009e3b15bc13e4a7f85b20b7453f8f1b84fa3c662e685db0ae529fe5418a7f04f615c44464f17897600f418d4f1585be0b641164a79819e03ba50bc2db05ba060c7708a79142e0f145414f138a12148274ac1b71d2914ee29f853a8b3b15e42ce4f11838e041c23f85c707dd3c3e04b8ebc9e1b041c0904f0b80a21c2c0f24f09827e163421140998132026c00d4f078c023c0a782ce2b05d115a62b4826a9e07070c23f4f018d7a1a3c7104eff83723b2277ec5070a413bee37d864097ef20345fb89789df30ff44074db19b6225ec201880a9b630fdc1fc880e9b0704bc0bc40d797e61b546c1836b1b61034e06b80d3034d3bde27a88f4929303dc07c89489deb0b6c09981a68ab704cc14f40ff81fe156a779c1671be53bc601a80ee9ddf01947774ed79dae0c12777c4e504093b0e1608ec29c4b06ec7124eed82663992775c1b71c9a17cc71b868505d13ba609484370cc5028e0cc80a3053d3b1636c8ec49c5f06ac31a86431c5d112604a81ab0892140e28180b09dcf0cc41c4464b8c9602c2772c03b03dd3b8e35c86d08b1708c42c54ee1819a08f276fc11107dd3b7608383ee8ab7156c1314edb802203a276cc1070e3519ae0fd803b000a19aa76bc4cd1dab184434a4ed3806637aa768c4c506613b3e09a845502fd3ac675883769d9b38ac710415385ce054c765c6430d193b2604a80b09d8f04bc098801a8d8b04d40bf464b89fe192a35bc6c50d6d3b1637b85208c0f181c23f4ec38266396a30cc12d0af61862379c62d0de53b062b285e09d7f0cec75ec50b06ed14ee29d85e09d77142c1084eb98382396275bc4cd1d6b184432a4eb38b02114c2db471d8126142438e4e8f856a3a3a758cd9501613abe04980b0889311242f383469d3b0ad474e40f381e6060c7324ead89ca080a372c4730dc93aae2f482e70b3a3aa637a86869d4f039c072801a9c4706ec7114e358a1238d2376c6110dd93a96019830a9c6b17cc71a4ea383123a52750c57b0676103274fc09706f13a760d684491c453a6e2c684269d33024c74a4e978062022274ac2e71c5602c271ace350e2b382429046458c8a1c52749c191033e0482717ce2f02a53a4625a83089d1f17a41734e8d826a1092745c50706ed3a262bb840c9d0f12b473dce831cef385427d4e5d9c6e084271fc13f0b1a109271ac1ad1c6317cc1734e2b8c6a1a32712c5f505cd388e2fa82e71c460d1a70ec09506ed148e37d85229c27054c71a83469c131a3c3804dff868e1b4c37f46c98c6e1b226cac6b50c5d1c7e28582128db7062c36d471d8162148431b87008e370c741f74719812a02ca38bc0d90a82090a388c007002203c22acc2db0ab11c3e1798e088c3310b430c470980463872383ce7f1ced0e9e23483a68e0b12a4709470385a2389237ec4711cf51b561b28d948d970b5c72e46c785e638fa348c4691c55186e0168dfe83c707440f142ff85fe38c20eec1d103b90ba616882e884230b5c10841f783aa07da0fdc1d503f507e60ea81f886970bdc1a54479836e186a1a3c46708f10c5617a831486370bd418d41ef83a607ba0f5c1d303d507b60e981ec83d3074c0f4421385ae084a11cc2f7068d077e0e881de83eb07540fa41e583a207920ebc1d704710b9616882e485c70b44171430585e60c1218bc2f5062d0c6617a8318881711a4205440d88d210321bbc46d06ed191e34886468d1f1a4434746378d2218da0c5c6d50315190e36a86428d671b5435946bb8daa1aea341c6d50d8d18d636a86348cbb1a0c32e462d8d0618b2312c6830c4919c63418670800b1b2c00246c18d961b02315c6cb0c551bee37e86fa8d731bf435c46758e0e19d2063c711018d1bd6388870e8d8b1c4436246b18e221ac236cc7190db1185638c86148d871c6436146b58e321ad233dc7190cf519de38c86768dc31bd438146818dea1a02355c7050d5518a638286288ca31c24328460b8e12182a2e1c71b0b851b7e38f85c28db71c742e146d98e2e) (ReplayFast.packedGroup 6 0x30412a833f090a075c30882810a610cfe2388475067e0cf449c453788e2389c51882f7094e07447e986930d2a194430884dd0a6314c450e453585f2278c1ac8ed3148514c62538fd31ea90d6617c89e30a6228540e88359148e117c51f8fd3094e0bdc242861105f2278c05e8a3f142a129c7e9846f08ea0e842b8851d09910d6626a84d714620d6450e45319f9228c228fc0bd0741117e23984710a6214cc51b8f9f14450ef60ea84a11e790ea612082a0868314ac08642f986823e741a08a3f07520be41de8359143a12847da8a2b00560dac22f8304877b0be41a08a3b148e0f4c7da8a2a85f30ea417c8341147e147c53283bd1f6a29621decfa3077a298228fc359149a135c2508fb514b200ac1b5870f0b223eda22fc4d700b20dac015845e875329b417cc341147e1bc41d48a430a3e0be47d18b028a3f12f454042f988e211d40e884a70a3e0be426983508a3f00a42538e0288cb005407442f985f219442988b2087531a5c1a08a3f137a2a3c19c89af1fa628dc50c82f909ae016401484a703a211cc232847108ea078432986550cce194430881f90a6e14d4265820d041e147c2e186b91d7a23541d488d2952300ec3844a8f9f760d024dec697068200a451f84a708e211d47dd835306a2003c24784891c8e26f40f084d708de11d432d86570c561bbc7a48b1109f126f61b582d30052129c0e88ac11f9e2b3417a8e0309ae19442988adc8d2f0d043788359153228fc25381d108e211d47dd835306a22a4400784d3091e0be47238a8f09761a5c32986510a622a724c9c21b04591a5e01486968de33e741a0445f88de11c422f462d8d3a3dea1a0cafb08e2264c2378341154e18b41b289bd00b6135451f84a1155a164427d86f10c5602040a1845c955b3edc57d469789420782316caf91f460ee4577445f8d361a5c31686ef010213ec0a1845e937b00a400f89bc954f2a9c00f89da954f28fc553869b0cba2ab2553c9db15ea28fc7a18a6d154e016c17b81d1094e182c0f080c10cb6188c70880351f7e2b5a7a1c6531559384655380ef022a0142556cf8f14d92a9e01d8a80951b11bc2388fb894ef12f4265434193260d047e08fa31559271e272820686833e8c1a04617894e3d0a1a0c029147e129c7e083410c2e2b721a0c029147e129c1a086178c2e2a321a0c029147e07441a08fc1158e2b3455382f700b603141278e110ca6182c53b803b138d0d067d88fc106822ab652c8a71078229821a0cfc1068228fa546cfbf151a2bba1a0c4a70052078432d86990c463ec45568341022a3efc4e38f6114ed3efe1af8304955b2bbc5638a8d87822be21a0c4a70052078432d862b0ca6377c0e88fb108e211d417b8fbf15ba2b347e789c714ee14c43288ee509ba09745468ee1050e2ab412a88870682220a7dfc05b06be3f14040499395f628c403a899306ca3efc5214993834606540908a3f0b9611bc23985d9148e15cc2b8899295f72bec7e88a3a9fa712f450c4fd18792291a57dcafb1f460ed41e48b069f9f12f453b4b11815614741d04afb9f462bec1dc8b109f9b00a40f04e11894e38427e5c0cd04853f2623884751c753f1e01f84c106313f0e0198deb1f852c6e05e839c95ff0e74114839a947f2c6c57f83d1147d184e30986ab1ef52bfe58d8fa307722bfa7e2c14301d93f0e2e985cb08de11c422d845d02ee16ca7e0c4b505a53efe2378195033a11c422e8f9902f13ef617582cc9f7711cc238847506a60d4400a849507653ee60ba845c86b311c423a807109de0d6222fc59108bd3ede237847108b53ed6238847506a60d440048fb3891237927d8c47308e23e7a7d7c28705893eb6135827c9f5703340774ebb812e3aea7d4c17301193e9e2f98507036e148e29182e89f4b17cc17245238a461a2a029c70b00a527fe7d283b71f4627fa7d2c3cf13c53e8e23984711f43033c1d64f9f8602390a7cec47108ea3e6e27183509f3311bc23885af08b53a8e2fd84591e05054e22880790356179415a8ea302a53e5e2c6813f053d3b5676a84ca9f2b3e54127825116713e5659e825916953e4e24a82069c0b18ac7024f5589ca3d527c8c4e509f93d567aa84ca9f1f129c0f04f8d8a5613f27c4c4e306a93e1e2778356990700cc01a801d001212d418383bb19053cc626a83651ef63cc47bcc05b06ca01fa641cf7919060ee45a44c838912127c7c38f89077230bc641835503c20dcc329860d1f060dec63c4f8b88b6118c09a84269f133e241dc8c969f133e241dc8c2e9f130d9426a805b03c2194c32d86570d3a18ac3778f7b00fe3cc679884f89f0f0ee45dd4f85974e07b625e803b03d93dee02d84d51ef53e0e25d8f81807a0c62604c4d718113dfe2c185b29dcb12f47724f7d89761332330c6610c1d3dee1b282389ef30eec1dc8c949eef0dac1824f758912121c1bd832f001e0d52375c05b09aa0d9437582389ee700a40118b289ebf00c47af80f09ee3198432a4ad9881e39aa522ca45144e0f4456c4a45879e0f345224a63835a054a52ec0bd011928461ae84d509f5279608c80508ce30aa443e464f94aa193c1e78a108c9f29544f28031076e297406780f1078e05cc53141d783ae19c43274f6f8bde0ba27b6c0cf1b993d7600580151c3128ce7ae8f63079e28ca7b5c00f01153d9e0058f27802a0222519cf271ece))) (q (ReplayFast.packedGroup 6 0x3ffe15388989df3177c2ee897b81a60eb2047c00d002e023a405c80b08020fd44bd4e4189663902406cef9200e203279bc5f305d1384e4af83fb100538162598e049b0f0ff44014909897a3cda481ce791ffe399217ec5f30a410bee17e82fb066d240640781b3035a1f1207fc909120203fc4814bf38cea28ea36ac5c908fe114c1314073832e067c0398dd884c7139c1be8350830f098c0c3828483df06e40f740d797e6035c36a836d06d2361a0f7c079088e384a01fc03f03dd191615b86448ef306cc0d487788ddb1bb427b40d981b20ec280ac4530b61179e2f380ba86530ca4022470b8e160142803c401200d243e1fc890e921b100c1fd890c86430c8402250138bde0b9a659c0cf01d5209e413901319662082809c40307f6268a659c3f71035252e1af8c7090ab30b41288cb290a3214448f894b055621524b3c5ed0bde259a3e4c0e30f9131561278c548137026c022480f837606bc0da87ba9017202c1f9880ea0230de45fb500f89860caa6d8c1c908fd244e24389128027004c0078007021201125fbcdb117ed403640181a910a5301660284c3066d244e244851a90a3214442782a71225214615882a510a13fc60d68ff080c7018c03081a6a017001c00480a889d313a410240ff846203fa804c06d034d401e1ff898286030444180826a81eb03d413546458aee10f40948644a00b0ac4774500387fe1f5a3a2c7470e8a1272800c6bb0d1921ce04988729cab124424a851a8c8b05443228e5494934004524882aa0030ac4152882e9fff04ec1024fdf889e3f7a7f3cfe70fca0ffc4764663824e0aac3314ffd89d214c27fdc4df09f93fe60118e1b1bf53fde41f82b511e53c2e6b48f0b1ab93fd615b88309fe722e41f988c09fe311342f5854909ea0ad42d08ea905cd3fbe4608fed88021f5a5ddc54d01c601e45dd4feb806203aa7f4c3f711550c060ed83010a821272395c7270e5612723aec75b0eba1272612cc250f9e038c3db4fe788020ff43f04fe58152069a7f1c1af0ef13f4e1f78fd307d13f860348204932f26142a6892c926b265c2a689348d6f390c35b8e469fbf166c32281509fbb153c4464fdb81be0552746c4571d193f6603c88329faf005400880a89fab037c070884e9f6f17242eb8572984b037c070882a8daf1b5c1a34a7b94f630947ea8cea890b00f478b8485009d06160c28fb69fab094412c8cb09fa7042c1d84fd181ee098a307c61f0c1d107e212841f0272398a612ca7b18552a065408c249f9f114c2124fc989763cda7e2cdf302253e662ef85dd0bae09ac14981a680a7008c0294f95973e2e441b28b329e8b04fc09b83b09e7f008c6fd803d1c353c8e79f8e1e9c0b00bc7a24cdd9e46195a66bcdb5182e0d7c6cc4ca981aa3e624d4c0d3076112660148e051e9106167ca8b49049a2dc20abc499069105560aa818502ad209e4d5882707f226a2612ccd7184a09446544ccf999e2f341af8cdc9f633ec441383ff1355201640283ff12d13efe09f82a0998f331c66e8ccf06b63392720c03b1c813eee25e81ed1f73197c2654fb79f2a2d727d8c40107fa20827ccc28904853be61ff8ef89eef155c07b86da999700c466546658cca1a8c70f4f7386ca0dda7aac60d06353d0e44784f511013cf627a88b49e7705dc0464f279be2013a665c1711e4e03a2663cf3b19960d846634f3b86ba0d9c66c4e41804a013c72086c691473cec15982a511453cee44a82ad11692fa65f4835d17cd2f165e28cc706ca2f025e2c36b06ba2f12785c35f17dd3b8e032808a9dbf234476bc8990552229a76ac54f0a9a23d2767cd9d1b720d7c60d4ebf855a226275ec025007607b429a804e9d5f06fc0bc4ea19daa0c12025c02300953a662528ed69d1f00ac7bb481d836e3a6240cc819103928c60dc8a30942312ac5084e47812e3afa721c12d1d41389e0db8eae9c2310dc1d34b2189662c826fdc0231f1d35960178f729aab06b47474c7983863b3a30dc1d10c352c8601783049623076c0ec8afb858e0b3409982a095f312943634add80b2135c0fc4acd881e0d5a560c17501e12ab66f980f086f315ac76f42638aae098a05dc3471dc60de2044c015001602ec0b68088954f04d42114a9d80860cb254cc197031e05ea547c4c3065d2a1e02081a695032a04127824d18f12a0662582591a7d29ee53d8d5104b2314a53dc24f049a3252025c70b0095293e29d8242949b11d404e81a6948706b40db81b30ec926964d2836706ba35924d2cd5906c235523e4c0e10f91208e41180e301be1fc2411c7bb01c2211a40ec81d104620741fa89a4947708c412d4a318126140c74247038bea1c0a515c0950a0e0de2303c1cb0c0d2876037841706ad28662e485d10b6127fe2fb857293c710b474249bd875a122c79d49af8c1a194419e8f82927309641288a4e91ab0ffc1fa89788e1f174c0ce829d0e1e0a82469c97b07e2260a387c1711bf5185e30b86e88de312f454384bd07720f4429b8a7a8d2f05cc22e45379f46075a29acddf0c3914c6032820486b30cfc1ac44858c4a1a9222fc02300763c2a1acc9ff13ed0cfe23784750a56147a0ebca4705f2278c1ac8a43147e14d451581d709160f047348a3683af28540178a4708be11c47138a3105ee129c0e88fd308e614dc182835b078228ec51b8f990602390c1d68a251446) (q (ReplayFast.packedGroup 6 0x310c0e8805909ae3cfc83286a50c1602bc056805d1e2e03f4063864896db312c189836506da00d45b68d4f16de35341dc8d47019e37942458c4696db0b4c2458ad916da35241dc8d5096db312c5b683b9196a2dc4352867696db32b45b686730ae2352a625cac906ca0db46268335189634ec69b82d3091634fc1dc8ad91a713136626830f2076312a626d03b18990c3e7ba837b061e001c0048f39065d2b261b2836d1592002c00a8de5091234b41e88d45159a353a696c3d10776352a623ce6307b6311c5688d2d195d311e6238caa95932b241b2836d07a20eec6a58d4f15a23512623cc471a6d34b669d8c478d4a3c5a564cac906ca0db424a848b1bca0c2400483d107760cd46a28357188e35342078d48988f12541aa835706e6311c2078d4e988f32b469c86a51f052fce1b98f8295a3103c1d84ac987a22dc2561c24f04aa09646234aab955609341298d2c9557319c1238c56954b110c381463981ee18e47e84a89835601e438e4a7f892a0ec253ec4731d81091629d82448cc711343314a55822215ac1354a2787ce0cca4f9c193034204820c3c2ad030d27162be8e46935304d4746845702fa41b40bf498f814e41744d44935840201a4804487988220eaa436cfdd126921ae25381de90273f140d34811892e12342804741989234d41268c72895f1294257473d876e0f3460747399dee23c2330c661131e0fd4409466187e61004408423783b2086a11ac2b30a96096a119cec702f1020652a80810e822b0c0148235144e08dc1198aa4846f285c16e824d10d608dc43c423594aa1d040148ac30102285c0e982db05ba3b84552886b046e1cf443c823515a2271401d86611dc908de0e982370462079c39c903490d70b7416f8869046221aa3a0c08105b60b644f98a33148a3c7c5528a89050229fc555423385ba0b6c79283bb159102060408a2714aa0b6c7b2887a8103020452a8a1703a60b6c16e82df10da1d040f38a7d158600a4770887b154a08cc30586531eae078253ec2db14aa27cc5198aa514fa2aac123887a94fb0b6c16c8a7e81030b6c16e8890804f009c0a4808094cb12b45788eec8ee306cc0db87709477135c27d49d383aa0164305470d94ca28fc51d846f08ea0e844e980ab0e1a3fe251dca3b094e28fa51dc51d147e1bc426586e90cba37ec4e9470d807629f233bc3dd1e2d19ce2538dfb1d6a3df20c3c54b0af2178c11881870e1a166c33983cb1475061e33b867b030d19f65f9867ca10304d40e1845502f941fe049864aa0e715841f4413d827a41ca83ec06b06a941ee0839079837a0482809c59b1d52404a83bc13f0b1a0a7283ac5610e3528f61e88a3ca0e704e400d46a787921a9a74dc3cd07920ee4567840f1595162609f8e9a8b0b16142c4849c88cb00242324a39845202324e4c315139126e61e889b88d4f0f4451c434580560d143538304869711b4234805f09ba0d2a838c5ff20df15842b946eb8dd6153c741506d80ce41ae018808aa0d3019c045434588da11a41a2434388da11a426a8342862b11b42358314868b016c1a2412b807a0c5a02ec66700ba07ec095860a869313541a45067803e013a832c6531bf51a9635290638cba37ea27bc595095213da81bc097206d418616e85630bc13e1e0388f86a0bf003400b808a9893417c12c824f1891417e6118251194d323e29d823e932f3f744cb4c71991e31c41ad8c809fbb15247ee505d8a7a14e42f04af986d22be23b6c1a903561db282dc58305411c7e04b871ea0b318fc34382e2a0af157c2ae849c9e0b06dc78246279ef2189c7bd4f059e0a02ca82ac5cf13fd0d3e1a78388a0a717dc2d84eaf837e3abc2d7817aa0a30f8c0218330a09f15841f7500f8656403c826c4c50bc1412e36e817aa09312d418750478c0211fa2bfc57f0b61395e72b821aa08b06dc173466d8a1214843368212a06f142c78790370425410e78280b0a05340a46cd504190fe229415988c2a07f141c816503d8a0e1c52338c87b0ce2223a81dc035061540e62758350a06f1aec33747158be61c541725035800a07720c4c18906ed3a3e2558e8ea04f1494813502189664082659c17319651de60d8877892cf17ac4b34fcf8b023f3a74fc50b1d3d3bb62568fcc9d1b16047464c0585823bb24bcc2fb1809234e4bc88d2951f0e04547497987fa25e23eec3f107fe1f727ffc4e706a139fe4538fff10690c061808dfc99170c741bc47078e0e39fc1e783b7191540a66df83c3192940768148bbe87b30f6480e8c2e87b30f041ec8c28a06700346f24e13835a382240dc3f1103525a66ff8e1312d137fe2f88dff0a4138267048f36a0632294817c7031179146e26183810a3540b67048e30a057244c7fd4e099c120bf2814ccb706be32ea813c4b51ff540961db8ce0895f12bc6754c9d807600f464e5023894e3722810c4ab094a33a280fc4a7095a12cc6cc4b8397062d045a183c116912e0e5c183d907862e625c1cb8b078a2e0a80ec3c319c132ce0188cb2a037332461183c519a125e61f98978a033129c54850178076012a803c2a7200d386e0118e1b03c9363e80b8d9d0772363a80bc3b7079a3702685c03d0076342a06cc54101b14036404840112e5240680688a4901f2404407500d90660a9c44b5007824e298a6c3c8cf08061f62402c8050802361a407c80f2019) (ReplayFast.packedGroup 6 0x3264652820f041a023c3ac85f10db61cec136825e811f076c0ec81cf1cf21cfc6528283046e3264106820f011e1cec2aa8467046e0b5c0ed85f51c4a1a34342818b01ea1b62047c237041a083c23382d70ae9012e3aa872f035e076c0ec81cf1cf21cfc093863303de012c0f3822b091a125c006808f0e9613f46f28bd319fa0dac67d4285835e392a0f3c72f0e421d0a025c0ab08ce076c0ec81cf1cf21cfc11b82d7041e0834142873b03ce08943a185f51c4a1b6c346818b01ee2d9c69584a700950a1611b820d044a097e0ed8a550e9e119c11b82d70936123424b84930e863894346818b01f209cc39541ef8eaa1cbc0d781db03b2073c73c873f024e18cc00b800d0e46021c0f7825f050a07cc5ed4285846e083c391809308ce0b5c14182850e7615d636d85f50aab089c3a1428588ce08dc16b81db14aa1d3c11387430bea389413a86850aaa1d6a12fc00d002e021c391872f17a607ce03c874a83df08dc39180930eaa119c0d781db03b2073c73c873f024e07cc2c8820b0eb208b42f8826d03de1cec12f82850cda33cc25682311cf50a16136873b039e17f42f882370a12024c23381db03b239e439f82d70936123424b84930db60a1407b82770e550a162f884670c2a062c36686f70cfe3a142908285085213cc2ba85b684bf08dc04982d703b62f4c5ed825f0c9519be0ed81d9039e39e480f46338e4e073c11b8225044e1c8c39787550eb2393428485f10cde38dc36986f71d0a2dac29084290ea213cc2c086328e4f1d540ed81d9039e39e43a1872f054e1c862de874a8cf708dc2d0c20b0459154e34682e2839f16843a1875f0aa61c843978d550d0a19ec3468643035a1cdc0e7873f08c63ba43a847218b421d7c2a987430bd21ccc39f82e50d0a19ec39b81cf8af21c840ed81cf0e76295413a82730e9e1d6c1fd8726839f08dc0ed81cf03b208c468d8ca519e634ac1428b6703e6079c6fd802300ba194a399c1db03b213022a9c74303b607642a982b5053204cc39745539fca1d0a07ac55301e915562aa86d88e5b00ac53945a18b4209b439d45a18e6e09dc0ed801903b200342d08c1f01d2321480445a18ebe09dc13c81db03b21684642875b030e1cfa2d0c1db0032003407485a10a962b0c399872d01ba308239ac1271ded1b160e086c4846f1cd410f8236a03f1cdc39f82ab0e5d402639b875f055a1cfa380c107209d08de39a82370e0208841d046db8506097c13086da9ff33ef482d82c49e0b02547824fe585521cfa153c72f054e1cfa7bbc1b71e6d1c0639a874b04421c02709c5071c253ac60db903e8e03087c24b8237002e0d54246905f09fa1c043ac8e8b1d461c8c397823700f206ac3a687510a0e025419d8eb09d17123400684531bca035a380c7591eee08dc391874d0ebe02542f28efd0dfe1c0435d868f1d160cec3a884630e7e3f9410e87429fcb0aa48224f7789ea1d7a11bc0a70a3208da096c57b025a06c42f58f769a5335d465f824f1a512aae2c085b48b7b111c71145a183b62aac6624463827e118a2cfc5a10b7a167a298c29d053213b42984fdf8266321414f853f04da09027ecc17300ce3a5a7e8c4bd094e13326c5c3cd0772362a1dac3c9078e0ed46c84ecf835e06b40d587a288c7076c0ec858d0541109e21384210b02118a291c5f30a451c760dc871c9b1310fc38149c58bfe15ca17ec509138a0bf26b9c5d10b6935a615f822c809b00f40264c0b8b9e16d25fececf181636241b28bfc934b26946b48d5d06b635ca307c60f00a13a266f78f7c9cfb02547e84c85857a13020c4c6bb0d060cec0c48e88855f0abc73e4c6b990a31b41dd8d8a8e8f321463683b518d5027604e838885f70bec3a34fd186763a2a7e2c35f1ad52fd66b783b71abd1cf639e8bf507722ff2218c12908613b2e7659044946301e45184f75835a04a40a8459b8aee17a42cd4f659a8a2f941af8d349e8f06742f044c182660a6201fc4c1007d3cfe21686b69e7306e405845038372140c1a34dff8a1237fa792cac315553bde071854f1fbd3b0608383ea9d6b071c8234ea1832e063c0be4e458c063c0a2ddc0a70b75361e10e82049a9b08841024d4b9d4a40ec0bd4d4989ea37fa667c1bd1de92f165e28cce9a8f002c00481630281350e6328cc304b235ea60fcc1f04aa2aaa60fcd43185e092c60f4d438492095c65a44198bc210645104d3b8b52168c2f04d398706402a218c1af08621b5a624cb1306d628022cec2a90b391d0662487409a6f137c27085e08ffb018c7f24301864615ac18047c79faa1f1c07187fc9a5b361c46549a387fe268a656c06900d613c2655d01f20423912641c65509063d1a62bcc5718e73164633c3cd18cd315e1e783d11abd314e2fe8f7e98a331cc1e48c6c989f13b414e4c4d898a15841994c4b87fa2562623c4a5097a3a82621c30b19060c225b7c10716db15841f64b6b835e10c41a347418e82334259ecfd90f052b266f884cc818f031c1b58b69159233d425e84a11a6a15c426686e90cba37ec6534ac986d6031c698441589d610541ab407180e213bc1024a21a0ba0ec250fc06b06fe0d4a324c5cf0b6503f620a9038818f312c1b280c71a862dac6a28cab0ae219ca063cac916da314c59e80c7189e0ee462b40c7989600f400f8ac906da31445108a1f05ea0e942078f87183e)))) (q (q (ReplayFast.packedGroup 6 0xb1405e870e8d3f3e8c53083b914e11a3e512819d0e1a11bc23882f90d2e27c22eec3dd1c3d0e66238847306b63e7c1cc8a368ba70464730453780761612297ca0f049e27b228fc441085623a223ac4410f650e764ab842f12b906760ce839d033a11cc238842b07e226321cec46f11950e66583825914c10d6e1ad8a47142a093c511435b92722aa41268a7086b3110c2158858867f125424584fc833b0cfc0ce836306b60d641ad83991f82075a1ccc0db0346172c2378473032a17642b9812110310d6e1ad833f9f3a1a3a0cec35b0852068c2378195033a11c44e5833f13fa0be40a580db023204840bd87c5085a1f0a1adc35b08de11d428f869e86b711bc23884750a3a0e641a8835b147e14ac34f8af5017a1b4c250839d066a2b844e5803d147e1bc426586e30dce183431186770b0a14dc577435b86b611d4238839906a211bc2958b1b0d3d0d6e295836106b62b5c19a8aeb13b6147451f8a6d0de2129c2e984cb0a5e1b8c30686771cd22c0a2e9c2f703a2129c26589af0dc50e66295839889e3001c7b543998bba174c34784f10d3e0e643698af506b62b5a369c36706c22b1a1ccc03309120c341cc8ee28d3f1a7c504836315e91a7e1b6836113f91a3e23884751c763ed43478ad706da27da347c36706d2282233fc4450e05198e28c847505be263a325c85504b23152322c40107fe267a302c6e31ef91686325810b07d511e609f858d1f2e0a7403881830b11118e2f4881c86431114711400d88f200343028320801b11e41138479001a19141c887550cc6118c2d885810e8616843a5446380960b1c231804b05461d0c2d08e230ec610bc3b0466387221d5402582a30852388c3a146458a5611e22d0c04b05461d442168e22864317142fc8320891b179427a8f1288f308dc1058409009511a66fd80230ca6196c32a8ddf0c460f7e3088ee504ba0f7a204c2eb045907ce27a8e08810f06ac3224017888e28c2006c00d002e125c1aa905f09190036043804b001a0b0c397400d846e003428e85a0810f1c8c04381ab046e024c0f980b10c6218fc39b874b0cc61cfa1efc4cd1e9a014207cc0f701f200fa043c237001a021c28e804b041635a43af40878e6e00342f2827f00960a8c39181ab010e04a42bb8ef6810f1cfc2318750801b00341138758801b003439187430eaa1d3411b804b054617d440e8e250d1a18d423c801f0d0a38dc35d8e230a163c3c74f8ebb0e3e0d8c1ef8409010d0f7e02582a31c4a1a3c2fa8467046e0b5c36f83df1c3e1a84355842b1e51079e1fd8f4e810f3c3c74f8ebb0e3e3ca435786a90c4a1a7c7a783f91c3d00363ac84690cfe08ac24b801706aa089c00b800d010e012c15187230e5e1d2c3a181ab1d16079c3a8467f88d2089c166804a891b1234408874b0ebe19fc39b448d891a40ca234c497002e0d5436987230e961d343a184691d461d7a234c23700960a8c2f4881d208a1a3434386bb0dea391c787875106ca0d8c23184690e7d1b4e82f804b091a003416188110e961d7c39b8de50cff153c5fe467d8fba1f841fa88dc8cf7010c543466f80f238ba336c5e50a9616647548fa481e704fc079458b8cfa162a128ccc504a23292332c0a5003519362bc8734810b06f40cb81790107020c04285968c970fa41bc856504810c6632683188137026c00d41898872141c0c44639888a3522268c03514f100fe332803e899f134424084ce8b0b00844f244c38986413217dc2fb0b0904f617d813c84670bec119463385f63b1a313c2fb20ad01ce17d807280270bec009409985f602622dbc2fb1d4d167617d8e5081230bec048410985f604222cbc2fb1bb1006e17d801a893b0bec24e457b8872141c27a85e50aee062438985968aeb1154303401980320034077455586ca0dac680453d83363d1a257c1b705d1126e1e48d8a88d317a42ce440d8546307a1a2c35f06890c86588804a861f131451342a78a7a21e212fc4b3095d07be0dd877083b715744ff41cf866a0c3a04fc2fb041608dc04f41af835e1b5a096c0a50641023e0d690048097023c096804b07221d543a582270e8610fc711404b839e012c24b801706aa3a3404781ef046e1d2c3a687511e7e1d5422c852b0b71023e04781cf091a125c27e85b8811f073c02584590852023c09687431c461d52047c225011d04b63a58497091a097c28e84fd03b607640e78e790e7e012c09682370936124c2dc842908ae1d4435b874d071e1d12141cd33018e2f7212fc759045204b2115c48d092e3e32096c1ef025a0a9439b412d8e86089c047c1db03b2073c73c873f039e012c33d81c1135208dc16b849b091a125c249827904ee09b439187590ea21d74395873b01261424234812c80f717c438e404b8e5e023c391822b011e012c0ed81d9039e39e43a182a7035a076c0ec81cf1cf21cfc093874b046e123424b822909fa1d6407a85f31c621d44346857b08761a0c2068a631c8601ec3138e3484570894391808f846e0b5c24d81db091a125c2498093035619bc04781ef024e09b413c82770e761cdc3ae872b04622a8431c41ef83b607640e78e790e7d023e04787430cde06ac0f3c2e30d1a190c8028736811f023c02581cf0ea214ac07ac5fb1d65023e11b80ab0b41012e337875508ce1cbc0d781db03b2073c73c873f024e18cc11b82d70096) (q (ReplayFast.packedGroup 6 0x4a4205464d832e19324afc16b02be069a1d4c2431caa1b6a068c0d107511d1e4af809087af176407743bf98d61d1c1eb83be96f3158c2b9498f93961c1a4a5c98f12960d941b58c6896d7129c75b81e086a312541a84ad1959a1254568441d883a2172543c0d501a22a1c11f44eb8be63c12273c4e709d525c620783ac8c2f185c7e84809901225c2063cbd1018e33da2aacd070aaa2f52596c5c11d552c6e82788d495532aa44524b118c0215ca583c5f70b692c0e7e988189347398c383482188ae060220ac4150711206e4d1881b1041268e1fa89a295eb1f8c1fa88de95df173c2e2857295d71254102464d831e05e2156c2ad0c9907560d981d48467012c119408580960212187c043061d2b86207848906ae005424583b0944f06ac76541d58a12382202ec1d500b925ae15e8fde86030c041bc495b837a412a4a2c8cf11960fdc4634865878e21921e5c3cb18a121961e68a26909b312c4ad42b590ca251415982b510990f5612a824b195d0efe1df83d51b21251648e82b710a52196432896b056225124a3c5e320250ea606a81a68133012c04c413b802a04ec1d44187924625cc4a68975030e251a536ca6d16f1075e1b281d688831104596835d166911061b5835f172510fe21f844094db35c465f86731ac12176069872088831104221885c901329b440449ed93da172a547c8bd118622948208a8e957b223c55e887c95af228c33842a985521f52551caa31fea22d2037c06f06a52ab655687d48ea30b343a882c6958f400c45e4ac3835a0ba2560c8bd07fa230255ec2b510552ac62c18a4685531f9c15487d2913b0aa444e4aad8fce0ad43db4aa991860ad44194aa385660ac442148e18bde0b9246ec8e111da0fcc46e48e187fa0fc447048d591aa1f5a45cc8bd07e222e20cec889033a2212473c8b31082023c47349f79c7227da547c321116d238e21a88e2951b1f6446383f9119504de14f81370eb20a6a4c8c0151f11216e1208afa886f0d644c8843710b50d6621f8358898f159c263495f8ace257a543c2db034d29f60218107066529ce25e8fb91dc929c6253876084d309a40894a6d87f225b2530c4ed040529665f483651ba5294e083856c949f01143194a478bf216ca51fc561022528de1f085ca92231fac4868910946332a40d34a27879632424f8c0670711143628689f0944b176c0d083ee91d323a437846278c4e15ca147c4ed051d288e2c68fbe944304dc0d380d10541255e0078956942b0654199428f851e080a507c6d91cc528260ca833093fb005405449af8b4e26ba4fdc195065927de0b180d68b43060c2d043d587aa1d1a4f3c9e712d527c62c3849c93db29f42b3849c93cf201c1fc896092bf0c8c263447388e60ffc1fa895e93cb1c8438345358a6a014223ac3e3034d10ae215847493b706d43b549cb81a6398a4d7c5ad0b95252e4a58c80931f2eb45dc835d17610f2e1e783d10796365a4c6c4c3065d08de105823705be07f41468597034d13ae27585ca930317ac2f6898092f700544e3495d89ca12724abc015022524f6668857119991dc6347816702b61dc249cc53b115924d614682c491d30a340d348798b4a16ac2e548599cca271a1f3c04307cd21560de817890270dec71c48118b6a173c400c4c701211406391870f0a011ff60378f888fbb17dc2d947c38ad61c8a3d9c0331dc51dc608981a68ed30e241d04765896a13f23b1c25917e11d8601d84bd13f5018e031808a817318cc0d340b5817202d40d3475f8ebe1da407187648ebf037c07087768ebb1d745e684a117951d7625384ad182d1d6e0df813302f5055e26a81568eb314ec120441d883a14f217dc2fb0849075e02d81d687cf0f9c768475580de0d5a3a8c1bf0bc10946792825118411d3e14387168e9b17ec229847e8e9740ec09047458b960654547459f8a92113c2cf4743813e086a39fc4a3049e386a39dc4a31bb91cde00a80ee82b31a5c0ac81a68e6b2aec1278a9e8e6701b40d3472f838204cc15e81788cf722fc45b84f51185108e1aa835309d6108a0cac1950cf5130e0ca84c28e5706546474727832a1ff2391c1951a6d10660ca84188e430654510471d832a333a387c1951a751c360ca88128de3065449a4245832a091236fc19512f51b6e0ca8a4e80c7065403146d9832a417236bc195201d1b4e0ca90608d2f0654556453b832a14ea347c1951de517860ca8ef481a70654069450d832a14322ecc1951be5172e0ca85e0834f06540d3408f835a0ac482c808e8a5f1164737447390060fc4400446f8b5e04321ccc1950cf60cba1adc60120dd075e74180291e41068e32a86111eb506560d18195111a0654237847307fa0fcc49e41a38b9617642b9419d87ee22320cac1950b9611bc23985d90ae620620cac1d7033a1c340d18195151a048217cc36b1c09075e1ad8a71157a094c0eb8aa9148e03340ce870d05f23734507435b86b60e62238c0231ec10e660eb8aa314a6096451280cd033a1c3417c8dcd13e10d6e1ad825507320f0452c439984aa095c0ce870d1f860be44f3435b86b62984583825515610d6e1d28fa3073109260668ac0840f005410341d786b60924123819d0e1a11bc23881d705f21a5c4f3435b8a5e036c117835a8a5f08bc347852f06b51a7e0038eda8a5f0be4117869f0a5e0674386817505d6) (ReplayFast.packedGroup 6 0x226c0ac87350c9d1c9e09681790bc300c47b480ee82f304b47b4833f021a05e4297907b033a14f61288273048105e60868ea302f2094467d4179825a3da419f810d0482090c7618eef1f22085425a82650bc2070c19b892b103104b6096817901ca039c0de833f021a09dc116809f063e301429e8d5f02fe04c45c9453d825a05e407380e5013e0b7c08e8a36863f3f2c45681050e3905e66b9812d0c9a1c7442a8131138e043429782771ba608b2096c10d02f20704136821d13523a8c08681c1025a37446af817f0e4e0e841c4831d103104b6086833f025a17f416c8fc10b4614f419b831f125615b20bcc10d1d4609f41d08c8b103104b6086818108b220846b989ed04fa07040bc8727025a12d47fd8768825b193401b87b1025a0e824f6c26d05ba04340c088211ae60cfc1168c8f096a38d410b870f0ad627b271ac18108b2374a715c1b91fc5376619b838b066535be068823c98ab0c8c1f44bdb8b821c524b4ce3d0435138662a8ce1077630ba09bc4e105b637d409b882785ba099c39147e9901e209c3f4850917b625a25d8cb251646096459b47698ed20e8a5b4c3bb07a235ba526c57109463df24fdc1c70241244619a8378921f003419a8bb1074110d66588dd1008910ae21584348ed30cd43b4425f9bb2097c66884a31999213e2b8873a8517099c14585ca900b0b6c11e47b984aa091c7b2441d81a610722a8c7b9109d077e299824f0aa2077a3dacfb10f6a2012486cd010e0d182652689fa85db0bb430447b9908a211c0ea87b88fdb2e2c1278b68890300f4384906709023d5430e476f87e61dba3f4c911121a1fa43f6490d922224344874e25847a14fc14f4dbf808202a23dac1ef1c111ec60e08232886b1ed421a87b09963012c6df895a849732c4660824b19d527b61d587068e8f1d1c4f64bf58bd614823f4c3f708061fa2206c40d17e927f6388869713fa03c224dc6d90935386e12e827c886703b462b41f5850207d21acc3590865381e7338fa109220bea6b9c199032205e22c5c54f0b1509ae1c1833682131cdc0778109019a09aa29ec51b066d0a5e1328267052e14f40d34d2785b20b6c56b4b83998215c4662435fa03a373c692835f1706093c6934bb18712199605086648a371c8c28d85ca8eab1d545d84d5f8b9235ca42bc94f0562215a605c5c71815340e039812097b7290c70444c7864e131a4c8c3ab1cc6264420f4b85943a2e125e8ca3702410ede5e883b7079a2f6c7028ce097d31cd45284bd1913a2fa45e84bf1823a069a5edc3cd0eaa2f6c1238fc51b9d2f6e6a2835f17c92e0e7e28bf0946f05a40ae81a690c729546948dfc8e6f002439b42459a0609145c1901907b1126e7358411146e126a3aac3cd0eaa2f3a21bc43717b60f5221bc863086d11d62b88ab4883b10742eb83e1141d1076391851b141e107423a4d25996e34941278d5e9c033b84456853f0ab523fe48e88ff0ff607544a14297834e0a5c48a4df3821209aa6eec23f04a105260a48c109bb3097c25884a71b3536f66628e051abd1d1e2e887469b2f08f4395823f01a20e1472a449b8db2399a1dac3b5093535667008aa697b70f1c1e48bdb19a1218e1e383c91abd126e24d8d97076e36f221bcd75079a3562219c437086611344314dd3990a0e8218fc31f066d36fe0bf81310b6d0c7e18f83a09b1b22b41208101024134a669480d89a9f060472c8fca9a533e5c38b43d587aa34a25a5cb5d04962d2a543c2d720fd1d561af8cde87ab0f5467382471a9d1c9e27187548cd32a1c12044f986be0dac6da44ed82ca018a0b0c16d02c21c9a1e0c30509f10a563348b8906da2ca2122d0291b1a321c1e08c6e840f13b414a8207048936460ba8e749a5f00ec25e8d2e9b171e3403c883c949f293c0bf434d869a11721ccc0910b65006e0ca81a70732028400d4d69832a069c034801a918f233c1f988c68e6701a439946db819a1b6a2c4ca2300e216226b0cb3d116d293e6e88a4e970b0dfc0d34873a0ee116a087c71910e602ca052c10f014927c61b58b84865301844f840a5814a0ca26aec06b06ad0c1670383049a9312bc7158e269a77160c1624d37906201e43c04beb8ab63e5c81c4be797d62f9c6ae836d1ab134ce79c8eff10e534be72f84ca95e312b457881e49a37379400587209a031b641d54cfb911a0ff420087fa99bb33740f04cf79d4604321f2c3e51395333e05e8f3a999303441204caf806a1a5a653c3e70711329628c85bb014e395a648c1710119323e7c88ffb0435197e0f6865f0e75321628c80a7043532062e584c30ad931ae05e87b288cb3fac23280cb019202d474b49ab817a3b8a2becefd0afa28aa495c31d074113a610b84e89253158433e492581aa0a7a48ac0d1048523ee273835508360e1c0d348659e6e0ba44b389aa879721941e542fd9252248c48a88fb12560bf449243d987b2406a62ac3b907a230a261dcc3b1b7e0eec64a4c3b87720f4464349a787720f4461d481f87e20ffc40f4825934e0fd441248019432200209ec13d00dd31466cb824f1a5d1efe07180e10f7d0a261328289034d312e1278282983f2ec45f4c25517b7091c69a4bb199a2092c653489d97623342154c2a907fe23bc44e88ae97a310346af4bb187723322206c3cd0772355a128c40d04a12eb61e783b718bd2e4e4e3821a8817))) (q (q (ReplayFast.packedGroup 6 0x9ec13b8273038a08a420b852f01b6047434b81a7001211e403780d706b2090c4738967012d11e6091847910f6035c73f88cb106a110c4fb487b90f60ed2297cf0d024214bc080898f892216b673183b4882f32ac218821f016e09ec13b8273038a08a4055842908ba11e46b7898f01b604740d38123082e090c2d68e7f13ed16b62d68991178a091c063498f838a3c345294431816e09dc0e28229058a10c4237833f131e04740d38f450769263e0e28f0d13960efa218c277058a0a8c05b827b038a263c54380db023a069c09f822908612a1e78688d2931f2a1c13b82c5054602dc0e28229071e263c06d811d034e048c09f835900de035c4fbc9f71195263e1c781c51e1a14bc248898e950f09dc16282cd0b0602dc13d81c504520bb422e813f0dca069c08e88d3038a0e3c19b84c30a5d19161e68bfc8aab15542d6cbc515221106220864485db16b4176485790ae248a52cc05b069128567ee8ed5111d10fe21f8a1494a709440ce4a439332265c33d8d7a8c97192c6a98ced049a325a507c99904a2283a50ac8ef089e20f2507ce79043127de41a88cd0be206ba48ac9cb1caa283a149c33f0cd101ce01b807280db01b41498f93122927b604089e595720be4528453d86120c2c245800b0a7a21fa45ec0d11179276e5a689a99696091c12a8b7093332a8c55e498190660ac445248bd999239543ac48bb882e01ba27cc4f906ca361244ac895055620c2218c833118222f445d8981086102ee4c88bfd04aa2f1204bc871118a229c46688351196142404b81ad0175264652c8f0a921b24345fc8c1706ce3042486c90d1b320da46e1490d86da0dac6c9404d9b96061453d8a81009a3cd4242861f07ba1954486497b894e128c2508cec9287247c381894292d312d427e8ffb1ea6412427180071dcd25967128d8c921b37046078eed19c120165d08b4504b22d62026c185009a2a020f7c1ef10091e8e0f7890d03621e8a34fcc4d0d3e05740ca495d842a08da486c1ef100a200a443c1b1150d21ee20d835290b3324c1b58bb68e1f0d9c1ae8c7c8c8b2e245c08365165116861bc85a0883f229c15988d082f302340b6806281e70d040798179083e0e2c57789ff03b60ed42b08990883f05e429580f306820cdc57789ff03b60ed42b083ab083e0dec1d04179868203cc2fb827b0a563c540bc8fb708b22c4422980ed0ac224320bcc52b067e0d042d780f304f208b42fb827b04ea3c5438783a10bae1584642826b02f2115c68087070e6e22b40ae885882f303b40e6898e81e70d042958f15113619141398e6f01e60cfc2d585a502f119162958341113603cc2d586451e0603b41e546458a56257413e84f30c891e5e60f8d24888b0b1c6ee439d873a11143cb48058372276a3acc8050eb11ade441888110d2221c35b887a89db023401884ec92c70e54086470f8e1e14641d0495d85d603ca492c093012e1e1a481c0610151226e2d780f2904f290c3dd482188ce11ac2368998902f258c21c89588f2f0e7421689648f2b1e543d087970d6e1e72234c4a708d120566fb8bea9023159c62a4515857a3ae2263c515098d1fa615f8c528f7307644ae47b58b8e279218cc2f5063119b60af89f682b300c40ac44e9856619b20b2c4e902c915962b28e6a8c8b20646458fb10f6a141c322881707fa20523d8c5fd10211d56319817e8e6b321411642418482249411f472793e614ba391c8cf08021f62272c3cd2049081e27289031d59059610385ca825b25a411640f38e4609dc079812d02ca13cc1c5887d111620ac709888282cb1c8c1398165023e3d4c19f810d045a0b7c7e08337074209ac28c831d139615b438783b481e71c8c13b872302ca04b4086833f04e622b4079838b070e3f047358f9b011a0eda1afc35f0f721d52079c72302ca09cc1168fc105be0cfc0b288ad023a047c0968f53021a0cdc1d0831d0a3209ac642856d034e1c3c03683d5138e03cc1ac472382ca04b4076452f8dba0cdc7868a1482cb059413b89f304e63a4c36e812d1ea60cfc086852f0e4e12d427e8ffb09c61da42fd89fb14a61c8a393c70718ae060c73282188a5f0594139833f021a094406a81831f2212d4383424390fa2224552882a82f30cdc1d08381063a32020b2c179111a059409684f3043a222c2f58242884f13947568fe11992240a121c77f110221a4544882a81ab090411f80d51cb505e60b2833f021a09441368241047e005406a8e5b09ca361a0b2c16502f2223420087ce82f312d46f2800b09fa3e44096833f021a13cc1288d290482090c4138f971cb617ec1ac8199191e37f43f44165867e04340b28cfb02f209f210cca4910f905e61c3817904310e1e2fd8453155508663838a55075505e62fd8219077e16d42c080d882cb04b4086827d02ca17ec0bc847f025a09f40b2810d04a2086622980d90e0d05e6128810d0bf60cfc0c8847d1abe16d42c18243002a271c4c9416584a2099419f810d039a059410c84e502f225ec121417985ba05e210cc2511a520efa0b2c26704ca0b7422e85a90e1e209c0b28d291f2e090c48a801501aa109c1c3835482f3160c14980a3034d059616e81651f3224520b2c2191fc104b619f810d025a05e40b98031181641a47718e8d1d861c9c2978ed31cd6393c13b819d1f9600c4045806102ca05cc03a83d5023a) (ReplayFast.packedGroup 6 0x2f447f80a5085206042218550814b08a43888942813706d40dd87f0806f02fc05b8225017a087c0098229040e0134086822b0b56026c13a8037071e034452a8818806f08a408685ab009a0e6c07f803702763abc31980a517ed04ee02682c5051229545fb40ff8eca1f0c4b4409b802608a408685ab045602fc05b8225017a087c2378207009a09f404d838f205621e42b080ff066e10741df40ff871e08a419f810d054613cc02684b51f2204ec160881b08e617cc172903d0e2a1a24284867901fe23f209dc66905460134114880f058a288c1ac881b08e61c0c122409b84520134086839b1d2200dc04d8eaf0c66029446a409b845204342d5804d04fa0e6c748833f0b4a11bc162809b0a360e041bd828d1c7e28843da409b813601c47db809c81370b143348ff9144204ec0cb809a848b40f481685091215081e00984f3045207241cb8393040e043419f85fb070e087c8158225016e0a3c14b8244851f08a40868387067e07242798669048b094417e4207802608a4086846f0b5636c2009c28f040e004c11280ab0c4e09d4148833515de1f743f6825103060912148c04d158d0a3e10380bf043e02dc1148397072616d413a8568840f004c05f80b7044a081c148828f04ea0cd4026832b065b24a44ff432b809a02ac3a88043048a034c1f18112851f081c313428d851e23a414683e70e890a4610380bd044a01342e882910bee41bc46a4291859a0b1c3ad8429206108ee73a89fe840f0e4c1cb8013017e087c05b8225009a081c13e860106b61b5c1968a9d0c12001c148830b058a19b445b4207847629541958a9d040e1822009c0bf043e02dc11283a9002609d4372804d15de1f743f6872704a11fb6444887d110219fc44746e584520e5c1c985698c0222f4041c25110fd004e1d480bf017a02dc112804d04fa004c372808280db099403681a68107013413e8cfb04a209940d38569071e34b4041813d92222062041c04b006e04f404146e5809a09f41cb837910150ea610f82250dca09d41d486268ad3013480843a9817e02dc1c9823b14aa0e5c2b4423b8452099406885fb0ea1034613280d1075208ec51846e5817a02fc10f80b7044a1b92388c04d045223fc38187f111f206d46ff46e58e22013413e856f0546372c0558aef03aa1b94393c5a10cf907560268229111221a443e888b0f9e388c0ea8f430852414a388c04d04fa15bc6e5822901560e4c30088bd0dca0e5c43f46e59502061453d84bb007a013c4bd8ac88b6b0e5c2da4627809a3f9a2e8c04d10190ece1d9895715d516d60268fee8ad30134405453d889a20fa261c56113fd124e7fb88b088b3292444a821887330a742e78aef1f590c964538e2311950bb62d88e75100107167db85730eb2004462640979e4e1332026c0bd064a025c176804d03360714114817f04f60e6481d8493021a11645604399809a0bb413d8325038a025c0cd817f0bb608a41cb83990102124c086833f08ae39ac58244938baa17342d98493098628145008a0b0ae21ce2261c08106d60f3458e449385b60b6476f886d15750c9602681a1012e0bb40d282d90ea205d42ea85cd0b623f0404083c7079a2c32176c04d03420714090409982b62fc2026c0bd009a0bb481d8325012e0bb407380e5016e0714139804d04f6047404c871d034e025c0ad81350452204c1da8e6b067e16e406b8186864b0bb405b8324886b30144394325812e039407381c5023a02640d3815b086902660ba8099146d0bb613d81c51e1a01347f940858b9217442d9404d84f60132041cbfd1322095c4a5404d812e0714026811d017a02dc51b81a702b604d404183350869020e0e2809719620cdc1928fa1076901361c7839704e6025c0e28115045202ac78681211d2604040428083066a02f410f895b08de0bb445e8915009a0672041c097038a048404281031e1a0e3c1cb827704520cdc3938979061e124c041895b05da26bc26182c70b1a116a297ce050fd9139625b862688f33f8462786f0848712b473b8eec812f090c04b89f305b60b6408a80ab058a40ec50b82db05b23d5c48089c3202e2942121c38f072e025c4f98f630bb608a413d824307330cd41afcedd11b9090e16c82db058a27cc7af87110baa17342ed8081066e11e40868f530b6a0ccc22e8e4f081e090c1af839888f317542e685b31a4e27b44f744318b0617ec2d9441789ca2272209c5fb1b610cc626183308733229c46583c70e05081e2488ca90ad1025e05e80968283012c25b8398812f09dc13981c5012e0e5c0a0874b20760c2c184819700121224245821f040a36347fc853c8283025c1c9839704f609dc13981c50452104c05b821f0282363445e833f0bf6290a0a0c04b082e0434103874d1cf23e6c0398121034e176434b8009028101ce08e8072882f290c3a685fb082e1b74065869700123dfc0a044178dca3fca209c09707260e5c13b8273038a08a4166874d0bf611fc23780b7043e22f420988e90202041c08e89150e0d104e08a80ab1ff201bc43f88b719562f142208bfd202e093c0634097838a025c05b8caf1e1a0ede13d88dc812f09ec5608431043e02dc13b8273038a08a41c78337012e3d4c086833f0e4e29f46c684270bb21a5c0d38e7900121ff40a083b7086e090a1dbc413076e090a04bc33706260e3c218821f016e)) (q (ReplayFast.packedGroup 6 0x11ce2598a90877f0efc6e6419b9e3e066c16c81711ff108261048b1288e311fc40c44658a3e238c47742b98bca17cc15c443f9bda3b9221cc5a1075d10be36e8854864306dc171868d0c6a02c404a843f0642262421c899a86430c842178986887f262c4ce842d134110de4ba894f0566248a148c53b052110ce2718764883f06a40d687d4883b00a430b42678b8e099c3ac43fb975a0eec6ab416189e2058404641fd802a00240fe874283cf3df40f38f1687cb0f941fd43e786e60e7a1f2c3e517ca0f9c69f8411866a3a921f3ccf91aa212f465a841d1aa612b41f386550c22196c31186530c1a2dc4791847087cb2dc465a83e70ca61a7420880290cb618ac32b86ef083a354c2568f311a8a073c1f2441d87f62dc47488411996a0cd41f2cd3f07ca35421fdcd351aa20f9c32a86110cb6188c67c8cb516e212f423884011ca50f9e6a88cb51bf62dc21f2cdfb0ca6183433983e507f63c5a0d1c4a7034637ea1f2c4a707c700f40df43bf809a03947b343b386f60cda1d4c0b11e721e8a1cdc5c70c910e6601d81be872712b466e438798e21c3c636836118d10d66379872c816b032405a432d80523cb47e6424184f208b210cc19f194d027604e821d0481027612084b5002603cc04e808d0a56086408683a3073e071c2fd874d0cc6358439e429799fe32641278cf284330a5c295801304820b7c25a80f3013a122c08683a3073e17ec28c80a7065a0e1c10c829101b2063c23e8c0b13fe0fb44054219990a3e1c2dd82510e0e10cc33183ab07c608640c68398865b14ac25a829708de0f2a14bc09d01d90906009852b045a0cac25a801301e609e414b80130a5609b417782eb05b20cac25a80f3013a122c08684270b4603b412080828657004c29582fd84ee08b2172c3ef07d6171c2e784250e410a861f281a680270894026801305370b7478d409d8a56043404e804d1d4602fa04ec52b096a03cc04e42978c0e2032148c2970cd10a3e3698a3e851b0fa451285cb08222172118c47f0c060e7a07bc30d12b5011e118883d008e0a4441f40478a3a20cc1468843107e08c441e80470f6e01343ba8277106206dc1c580f7106d0a36118883d008e1edc0e3804d0eea09dc4188f770d1a20cc35d874d071620d441d8e7d106d08c602387b7009a1dd40dc847707fa0fc4420883910661c040839075062620dc04a8231108610fc2f3850720e220fa118c0470f6e2dbc2b0828d0bee415436985cb1056060c41682d905b620c44178a49058a08c454f4047851e011c1fa88388313179427a8efc808f011c10e8291107e20cc2008841051a18042b0804705be172c82a8843072e1dd41c58837036220c407bc1f31069011e148883f0802210441983970eea0e2c41b8507012a11b40d8873110520b5c0c488310be609d42578eeb1e0a3e9c704882d0d1a011c02484a109ae03dc35d818b145601743024189851a0e2c41b83970eea158430082d90c0e172c41a9055108613d42f2848d0afa1bfc189818907d2104441d4291872a20ca0f9c50703e50a3641985d7051a20fc14889c510810a46146883f072a0ff441e428d85360b9441e85d7051a0a8476e8335038e1b54026808d106a0a4441580f30a9a2ff2146c29b106a0a442f5828d106e01343ba85d710860a8427a8edd062615f2172c3fd05210a8614883f310710a6e3db840105210a4e704868d0c6a1aec7b980b0851b175c76c828c85233edc420428f87fe20f2146c83906e60e2c41e828d10820fe413d87b6851b100c41b85d70f6e0a3c146883c851f0e2c419428d90663b641fb883884bf05cc23242459d4603b211fc04d10160e5c40c422b847a08fc00a8f92840f115478141d58b96099c39541bf80461c2a0dac52b1e2904ee7518962816f17ac762409d99ee0e8a01bc1ab00f2053a009c013036a00dc04e81d504ea02dc114810d0bee06fc026813b02ba3d2c837870c827708a40868aef160d027611481b5006e04342d5906f002606d402682750456075201bc1b5013a00dc052caef0fb900de00981b5044a09d40ea80bd037e087c04e8207048a0134055813b08522bbc05b825f146e17648188337006e0f8c052828d00e21fb420f86450aa9029621480a5051e01c47c5428f9c02373c3cb832506d6363a146ce0105362b5a09dc013036a089413a81d5017a06fc10f809d040e091409d8e01086e1fb2122c35b009a3d2c0df8f0702ba02dc3864207813a02f40ea81b500260134268803515de1f74103824520760b4c7c58737071e12241aa4245809606fc0268dd716da293c19a88d4840f0e5c81d409d83aa06d40098175047607540da801302ea3c1c5778225058e081c0ad80bd043e09d402680b70d1e027406b807110b60a8424a85411ab21cdc1ab409d816e1d445778fb7009a0ed40c18afb00e20274212833707c60eca04ec04d04520e6c40484c720a20272115cf4b016e1dc2103c1d5002605d410f81b5044a013401a8aef20a637947d580ef09122bec7f0868e8137026c3fd81b312390756009804d01d906d62da86268277375c72c86f081ff093c67a40d197561d8c5df40bf865a3f9a052c229021a0752021cb59023230aa01bc0430225004e1038037014a004c13a80b7017e01b443188dc802702940098229016e02fc14940a5806e0944103801309e601341148225043e) (ReplayFast.packedGroup 6 0xcd40d083ef047e20641ca8f14812f013478a8193034204847b1827b0baa0b6c16c852b012e0b1416381751c2d025e2ea82db05b2291c23a408187da1de4413407d89560d647054059896600ac0f0865b06d6195c377862b0ca6199c24c82af0e59013e5228059009e020416d85df0bb601f44ec82cb02ea27741e989ce80fb01644dd83e300b229140cd89b480b302040128a1705ba0b647ab80591466193c522819b1402282c4f5824f08be3d344844059942e020402782dd05b2016403e80ab009a3c7404b407d81023d5c027805900fa0b7c204407d942e12f4012851d188e132c1b586e90cba37ec2958a6a80b3299c02c80ab00f9016602c807d80ea3c540da851d18922c4c1048a6480b3285c1148e4100ea31241b4846f1611013e05b8a8303ea285c04085df034a0b640278a670a56264c0558472809f02dc2798a8303f607d450b803b010200947ab82f30bbe069416782d9040626c45288a4b00b214ac4c980ab009a013c75e80970ec21874310820d041e377c4e9862917ea3b9407d807d0dfe107c0a2818a8407285c25e803b05b211a20fdc0b703ea285c01d8a330c9e29140cd8a01141627ac39f852b152507d605b8a8313aa13cc0408a1705b60b3c16e8f59138626ec4d689bf1f1e194c32c86670d0229140cd8f63136a270402c8247050207d444881fb041e14ac13084db113e0ae476240978076009425284bd012d02de50b83bf097a020417980b71466193c522802f1f1e066c3298657141627bc4f58a050dde16542998a11077a27a205bc08113ca0c145358081077e129450b84bd05e6074c0158f8f0ca6377c32a8611016e19442668545163902de4d98a17077e12f404084a505b60b3c16f84d304062a5c26c84db13b23b9472984cb0aae02da182c08105b60b7c18284d309ae080c17c8a4a860b02041b5802b077e12941828081077e12941b582db05b23b5c27d43bf81022ad458982090956299c01781e10cae1bbc1df8e49162d0efe04083bf18910f8e17c8080855f06ac1b58e0b15ba30243968a3b089e17941578efb1c510efe0cd8a4480ff17cc56140579e9201fc02b821086c300ec2c285711be21cea013c365004d05361bd8e3282970d94707402789aa016c72486f3004d05260a4814d02962fb20a4c1491ae10a9e1538706863f04bc20d8a7f1ba90c6e2718f8c8633135418c425f888e011a000c4bb1efa2dac37180011ea907e602a80b5039e02d41b6825f07a207e46d282d315c20ee46d0425f839e36a20fcc1cf18ed015602a8bca81372b846f2800900162b4202ac0b501362edc02a81cf1832093c5f185a1019a00d4169825f1bc203bc1d7848b1ab2287c18f4055839e2ffc2568055007a2cca02ac1cf17fe0d8419c82d31666122401181e50ca6199c30683171c3e0c6c1b984831bee0d545ec8055206e07e21b0c3db07ba3034733848b05a5026e25680b5039e2ffc04d8b32816b0efc1ae8365000a2fe427c80b5176e40ec19a8c1916662ffc01e8035166612b41b08115037d0d8653c82bb8772303212fc24f04aa2f8c1248bec816b0f4460c4005816a0efc1ae8005006231bc1e88d9a816b0efc1ae80051b360efc1ae8005016a0f4463740b5877e0d740028081016a0d82002c36109f212b40028b171742097c752833507c636a212fc1150232097c263400587a2001204dc11907c5001620883610ad22d1427c83610ad231dc01983bf007a026c060802303a20bdc05e8ee31e763114631805f000a383204dc361062213e42b48c77007a0efc26a8a5d028605dc6318e0d04aa165432986590cae183434086ef07720aec27b8c8705c2398c1d883db08aa0c6c25f907b0136148a2b4c0330ad10d861df836106ba364c1b28c11006615f46e28b9b0b0204541dc8a791b7516061df836106ba364c27c8365182212b420883e31b4915f61df8361191a0f446e244f9877e0d8467183bf06ba33341df8365179600cc27c8569833602d227ccc2b07a233aa1dfc569180e13cc27c857d077e00d46db83b914f236b21dfccdb095a31fc66d8b9102320efa2becb9119b612b466d8115077f0e6468740eb8a4e0e8a05ac173077e03ac06580b51ecd15a66db8569079236ba2b4c0bd07a23ea463f4159833605622a6cf631271055e256815689db066c276434f8bf61532133c5d704cd08662eb8218814302841a741ef8f4611dc0f7455584520faa2a8c1bb08ee203c0268e2a89bf175c47d41379c422192084c4df026d006600c8108878312ac1e041d983b235a2025c04b0ea9077e25881de8a9b160480a45418aee251a16ac2d50bc6155c2e14037812a04a419d80370c7a1ad436183770b821a42102c7330409131601a8dda87db06a40d581ad0ed50fae04e8f90865f0fb41f584c5065d10f608c8398881f103c2f685ef12a1103e4c185f512a5090e12c8d9a81133cac2078495143e0ec404480d282af0d9402d8eed02ae13541b2832d087a090a263cc95098e30ba29dcc95185e131c5a4451f80463e3c32a8611094e12f4729851b88020e62263cc41094e008c01d81e10caa18440df84011fa23252257c03d1e663c5a230cdf5144605d423042cb858a0b2c16c887887bf1a4c34d86951bbe18941ef419b9e5e3d8c2e685db0ae6175416d82d9033616cc23ac4af111a19c423a8aba895f0b6c16c88a317d1))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae5b48056812f03dc18484890616002404b810320760d5c217801b037a013457f80eb05e608643a54027971e2e645cb8b43165e009c5bb40f78206025c00d80f705a63f040ba848b073639ac72783b6825f26f41d540f7812e1b7442a82c1037a3a4c83c8105084e41ec15c8dcb0036045419a827b01ee0672081c1032076256a081c103006a256a081c0971bca12d419a8e7513fe3b74080c01b11b9025e00d845b037a025c7e0817b030204cc08140978036116c4ad8097037a0b4c2448d5d1baa04740d340978036116c0de810104f6145472c82a30036116c2328325012e23bc71188b48203006c22d81bd020205fc081c2eb058d040600d845b037a04bc08082d302b6122c6a783b108ca0f54440888f1112025c5b783f11109040600d845b12b5028615c8369070a0e7c2888ef91fae0eb204bc44b1fba371c6d983651829018e7bb90011455012e5fe836506d60ee46c04045836e410a00dc04d00360e54751810d037a018c073810109da025c63c81030c0e3ad472c804b1ba205fc1c58ad700de028419a804482070134031810101ce039400d839507da027c081826f0459040e03180e701ca04041f6809f009a0034332815d085213b404b8c7900360e54751810d037a065c70084c1020606846f284870916244c2c783b108f60cd41408ec104f615b20d0ca1f01761ada0cbc46f034212546c6410381b63804260888111a2232444c88931d7e162a04bc06302ea181c00d8395009a039c07281bd0202056c04b81a68203047403140a1932221b46de4097813e08b2031c277037a028400d839520f6081c167838b04f63a8c086811500c63b5461d897b012d018e031888c81ef061453d8a8100833cd402040a1803627ec080810320f602846ec847b131d028600d8395009a3a4c2e4899313f602843d9864c8143006c1ca804d1d2617244c9822d1d4606f41638237006611ec4ad406398760fcc2b88937127e24c449d857b1281010629d83e507760934670401b837a006c0208063207641ec36e80f7090e0b7a031c27300363914751810d037a0134118804107060dec23f85c51d6a181c050806312b6035c08e871d030d018e75181bd009a018c7b48ee3032e041c08e8ea110b6124416f40a180363ad47228ea301ce0282028cd0b00a1010600d804112b606f423f85c9009a08c4749838920d200cc7228ea31d6a028608689970cf614ec1e78d9c8083006c78881bd009a08c423f85c920760ed4073804d001a03943328389037a3e8418f80a10b2e069a00dc455065e041c00d8040865f09ec197845508523a8c026899709360fcc4be87a7124e25dc0db82b30a81126e446897f0f562614159843f836e0fbe2f482e71d52166a197c27711490b3e7d08e93057101061f78ec10aca41ea00dc107009a00340de9079087e0394073815d0082199400d832f092239aa085c5610a321c6c18e85bb02160b3c839435f86be3f9a24cc00d045a16744c9447988f216e2242c24d07c911e669d85b088eb011c0d681ab0f01022606e8056809f013c04443d7809e0f5a150c04f05410586027816085cb013c1724473809e346a0eac04f03a90cc6027833080db013c0364291809e0a42144c04f051111be02784788133013c04c445f809e32ba21fc04f17a1109e0278d6e883f013c34f428b809e0a2a0bcc04f02f1059602781648837013c2134419809e126a1f6c04f146d0f9e02789fc87c7013c6cb43d3809e1d1a1dfc04f17090ef602786da86d3013c6804063809e018a0ecc04f03b1006e027801a86b3013c26f430d809e257a182c04f09cd0bce02789ae85bf013c50442dd809e263216dc04f0a010656027819485b3013c39542cf809e1062165c04f0e410ae602786de855f013c36c429b809e1a5a069c04f01a50a4e02786fc8503013c2e541a7809e069a130c04f1caa1b6211fc1b70a0e02541498f76843f013c7a580a907ad08362e7850c841309dc13c8722840b0bac02b40b9809e06f405c42038286037c3df87f4836b245c499892f09d61e6a05bc3cd079e14ea02bcc631842319c62c8057016e319459f81b518c208245d58eed02ae194c1028c5d0c1a073c1018c5b0a3a0f9c7c14209836a31846108b3f004602dc63284ad18ce31647c786530cae081430686ef061a122429d85931bf231740e78e3317e6316a0dacc21167e008c6338c59036a2eac7c782051d4906d66338c5918422cfc01180b718ca12b477686530cb6195c306869d0c561bbc1028f31036a3172102c6550c22196c31186530c1a308459f8023016e31942568c6718b20cd40f38c5a84072cfc6108c6718b2073c0d18c5a83f715c429d40ab8c5a194a02bc057015602dc63280bd167e2eac1b5801f06ca0db462c8c5d18c2073c04d8c5b18be318c1ee848480af02f45d58b3f003e089402680ab016e31940fd87d9114e30840d98e311dda1a1410f865b1c6e21c4315850900ad07ee11488cc83eb027418d40b7967e02dc5d58ed318ad02de610801f18c6129c63980b70ca6196c32a860d0c46184425a81e718b60cd418441b5839e026c62d867718bd06964c0887e8343013c102419b897a10fa0c9c00519d1025e29d83bb1a222e641cc8ce0809f064c04b830b009d064e02780350342064c16c81210535051617b805b0c2502de2538fcc812f3c6404b85db009e) (q (ReplayFast.packedGroup 6 0x9f20d8ce07084102ce04980b31b2a3c3a0bcc4ad0659019e033810380663862017c0ed0a7500ae0158025005e2c92045c08b02061ef20b0c1b703621f52089c22f20ed040e06f80e30fe5022e06f80e1109100c601882291e763da413c82750a5617fc2b98aef0aba39d442d87b302f100c60458395006209ec11382750a56088419885ff0ade08a40068075066e00cc8378fb71dc613c40468f6920d218cc3ac811302c22bbc2dc842503e9022e293803115fe09ec2ff8229011a3a8c781810303c500c613d8227066208a41c6850f07220ca4045808d006240c411b84291d41078e1989073045217847528f6909e20c14111827103c50c16820818f87f6015a0bcc5ff0ae641c42ae85ac829b17bc02240a98452023429680a9045213c41c6814d00ce38e4182848f061e0ccc1f0842304420582054c221066a08a42788367072a0e3419881790152089c0c7830d062a0ccc2488382862b41ec088827c831f0cc419a838d072a0d9c0c7907b1fcd063e11484f10666124418a818f04ca294a0bcc33506ce0e54198817909220c8c18a8383831e09cc40c4315a0f220620c7c2291ed213c40c781131b1a294c79d83ca82f3089c19a822901e613c41b38395071a0cc4199907b04fa41ec0308009022205e41868d2d062a33ea1b3c0310452022c0acc06102b21cda198c331071a0d9c62689c486630d9c2ff83310ae50d9e11484f0860b0c140a643318b9e1584198435d920e35243d44351974a30b41b28c26841b08a400682c7041a2bea1a5c9990ab62b5a1a2cb3d14c90d0e02388a71192023c4404201842a0802197cc8b10190c96293828085fb013417e42d5832a3132027c04f05a90c8602788868317013c0c5431f809e185218cc04f0c8d0c56663838704a6269216dc03b097a0f7a167cd91073502e608280b8846f2c6c40641f589822b5c536842b06420e7440b89e682b3047408f815883c7044c0b041a1852209420cbcd8b119505ee22a8135038605ea095c38b08aa0d4a055c0fd08f60a02027c1970156013c09583d113c104ae055804f136e02ac02781f51406065c0d08a07095240ec19a857113f23df46f7812a809f07d40d0819708da00cc0f1830b1bca0cd424f86a7137228f41dc857107a2290451a8a13145a013c0e880231f9212ec01e8a2f0a8e0c620f1c0bd03c60ee40cb41e383ea08dc306903b066a078c4e489d683c707d411b860d059e40ec0198de50916399c48883350342065c0958ae915ce11ac233831514b615c40f1865b0d8210141e4811519662b92167c1f508d6273457e8f1715c60abe19a903a846f06840cb846b08ce194c35f8237139a2c0457e8a5f0ae238342028aaf022a332a11bc6e30d7e194c0fa80330342065c81d8de5066a127c2458e67122208dc15781e3162a093457442af83ea00cc6f2849f20760cd40cb8a6914b609362b88f7c846f11ac23389d70ae210141e48115196627420f1ce0d19222adc45681e3154107d60cb8237032e0c940fa83d1145107d61268f6d03e90936197819683eb02ac19289f4815707d40cb82cf01560f34353903b159d02ae15781f5032e0b6c1e680ab2076033c18f8ac515b209344b884950a722b3476e8736863f11b452b8f7b0d5e197425486ea81570f341e8846d1452026c5098a3d145e26e40558dfa85b70cbc81d83d1188628d2167c3c9032d0abe0d0832515aa07d40d0819707a240ec52041f5864a06840cb81f515aa0cd45748b15062a128c2b88e8883eb0c940cb846d08d607d41578ad315ce275c01e83170d421aac7bd8af3147a0ee41e482d315fa2b8458542af866a2b4a0fac325032e11b42b881f5066a0f441dc83c914522b2c567824d158a3dec35486110e7629d2126c37b1d360d4456c41f5832e0c942b881f5157e065c23383d107720f245168ae315ca033c04d82d315be122c1b28e6311960d6c46741f58ae212a474483148343065c0d083cd0499068625a81f5032e068418d82ae83430cd40d083d11f8228b20d0c46d08d6068418a8317007a275a0d0c6a10c1a1aac371834b059e068454a42cf8976128c25a857109920f4428e8fc11f22286a157c3d11f8228ba126c1f5032e2b4c2b8824d072e03ca126c1f501e607d4236846704520e3c08688210986267a0face91032e07d411bc3cd07922b3a0fac1971d2207d404e824d059e0c7c13782db06860f3451483b915960abc73385670f722b4c11b8a8a86870f3455f431f859e0274137824d1d22065c18f8419065f0c941dc8aca864b0f340cb431f879a28a2167c5290b520432137c5251ff507d674881f5032e0f34562424d87a2065e0cb8a6e834314ac1f54197832e2b6c4ef8a850a3e2c620cbc1a1032e3a4458f41a1832e2c7c0d081f515ed068658c81a113bd08de18a8de70695068653781a115360d2c83186ae834306840cb8b1f0aaa03ca0d0c1a1141a065c7698b1e834329bc0d08adb066a277c5768b190d4a0c520d0c4b30689065e5378237141a06840cb423783422b6c11b8653017a1a741268af70cb61a645908367161e013c7ec8706825711b4235812a849b0d741a1423793be008c25681e08343277c01184ad034228347018b1908da18347c1841115d9068658c89df08da37ec329860d0d3a3e0c7bd8aed039e2bda0cbc2f915b5040e7b4808d040e0b2a07bcf431115) (ReplayFast.packedGroup 6 0x6ee3378552836306dc0dd878c8353025c2174107820e41d2041c52b01050656145854c82ff025c6f0410d89a2025c26240d585b62be205fc4bd1d31027616d86c68107027400981f5017e04347c8839f0e6a09b413b817f0396089c175821d067e106c06a8ea301da020a0bfc225044e0e8a044c2b70111055675184c3117104ee04b907a805f285401741138faa1d9c75887da82230bac6e740f585b208f418d842681e7047c0e640e380763dc40f440bf817e03ca06ec4bd09763432058c4ad2045024643083f310bd015602a8c16809b0334778809701e100de026803715e9013601b88df009a011c00d80dc809b03d408888f3012201343c788cd028614f40bf81ab117e0e2c46c8095016218c431f815501c6222a088c143009a1e3c0bf88cd035600dc46f811111ca22fc1c588d9012a0cec05886c91c2104460e3874c81eb00dc46f80dd87e223aa048c2b71115023e228866e806f00dc3f1808f11d609dc01b87e3003601343c788b1012223c475a888b0852011c0d583ad05c61a340bf8e2e812322c401b87e3009a1e3c00d804703560c5404888f30926113c6aa85490d120fbc33a88e5032a222c16680e30226096a048c0370fc6006c02381c7009a1e3c3a68e6f11ca05fc214812914c60eb4445408f806e1f8c13d83fd11e100de047803704f2024201bc8b1006e3a8c47980dd0566222a06ec0371d4623cc2f481b305ce1a1c37a80dd080223c4300820711ca166c2a7888a81bb00dc75188f30896233201bc03701ba124c08a82cd02750376023803711e6222c15b811505d604ea01bc0371115024620088f0806f00dc047c3ff11d500de2fd804701ba06a408a80ed022200dc09d8205116209f416282e3011e15842c1868d11ca0a0435d8453027e3f3c1be850508260ce446c8e1d0f1d00de02380dd0546233445f809107160e5c07a88d90f1e00dc472411182220eb413688b082230454076804701ba081408a813b022215ac07685fb008e037445882c50b06023c14088e508a604fc7e78f0903621e3c466808d02fe14f45da41b183920a4c1ac4195808e23cc45885e9035a227c156888a82ff09c4466417d871222020b8c739119d034e0698260826b070409a86c5017a05f20adc6cb0cd608420acc09712b5039614a80e4817b02f40ac906a81cf295413e40e5966227c45ce4099897a0eaa04bc0e70036013413d80971bd603cc560409781320394026800d01ce04740ad83ed013e057413b827b003606f4116809715820cdc0ca85270a5a16dc20c806b11ba393c2e7839b1f15025e13b80e501ce04740ad83ed013e01341168dcd013209cc13d801b022a0b4c293852d093e153421a80971c5a1fb456b8a15052e33141cc8b7e82b7026413b811d04f6006c0de804d09da39646e8817f026204d40d8822103b2056c0b841d9938e04346af821a83630cac04c81bd009a0474276817f026a396413b827b003616e40b8cad7142a11946ba415b8b72026604c804d001a056c0de82e5032a16dc03580e701ca04740ec866502e205d413b827304f6006c57f833501e60e8429685270a9a12dc06b804d001a06c416582fb041a0ccc2bf83d285f720444a242e5809a003407280e70132199400d82e500d62bfc19b8fb306a90b960ba80e501ce026404f827b02b6006c17241b1809a00340d88e7305f50b9608e82fd0a4e0b9446e43d5880e29621dbc0ed0ebe015c3c0877f075b0ac402340bf845202fa0bcc36502f101f61b5807c80cb0024032420185822ac2034c06904010c6e114831a8533156c099853f05310eae01d8468838b2de40e2439d85ea12ba147c28f05010d662e48358826f0b8409b4037887600da150c5390541026608f8098871f09c43c8438984e21dfa1c3cc1700aa24321c2c4f508960e0e596902c86f71bfc6f14329808e03b4194433184ce0bfa032c01500ca1d0a16ec0931c4e3a5431785bf1cb90abe1bd8aff117603f423e847b032a0b72067c1ad036e1dda053c92b1519007680583e68007000c00e8bcf00462cda00ec003014e008c00e83b9178d007605380230006372c198802b003a033c7db903b055e026c1e48bc8855f0e341c7890e814f372c001856f00560abc59284b116660dcc6f48b2a80070dcc015801f00522d745ac8383066a0e340538b5116b6000c35086ab1ef62d4c1dc8b5501362d741e48b568707372c81d802a86cf047408f81a6866300ac6e5838b207500ae0158d65169e007c5e0432d88f20b32194c20300ad08ce004800f0e6e08ca191d07b11a5098613083b081a73f5c069431b8a22143c7eb402f984a00ba18ac5ef0bd622c2186c5790df21662182cdf709de0efa17fc2eb15f509c603c804684df15447678852846f02a419b42238a5607d60538e9081570e2c05541d582b6059c0d34005800a324a037c2ff00de0d4c7ff8cad034d04ee7ea80ed00ad042612982550a7502fe0868091009a02fa053c3eb013a029c04880130742409c0868765066a10cc2dd84970e6a10243d840a7802602441d081f5013a13f413784e301e61da4053824081230e5c04e852b07d6258c19f85fb012216bc303847f03221262048c397013a258c295831b04de04ec1f580f30122181c13c81f4812300347a980910bf613f408481d5067e12640cc8fcf08e63f0450780ea83eb226c08641e38032))) (q (ReplayFast.packedGroup 6 0x358218bc0131b150c560098d368623004c278408d80260232181c0130ebd0bee0098ece85db004c69c42e580261db2116c01304590b76009879885b3004c3cf42cb80261e4a152c0130efd0a4e009878c851f004c3b3425b80261e02126c0130f2108e6006849c846f004c3be423380261e1a114c0130f05088e00987a48427004c3ce420180261e2a0f8c0130f1107be009877683af004c3bd41c980260e7a0e0c01307410676009878482e7004c3d6416d80261e82006c0130019055e08c8b24811b07040e4402d83ae2dcc016822316f900b60eb8b73005a40ec0f7402d83ae2dcc19a8b75169a00b4593803916fe06741e8824f02d900b6016807100722d34253802d0a3a02a45ba84bb011a132c374865d10d502365a68b7f04b2055a016c013011a00b40b981ef80ae0f445bf402d81062df4016803916fe16e42b88170805b055c01c856f169a00b430b8b5e83af2dfc18183cd16e5073e0388036833b00a425681e50caa18441268b7e82db015c0268b66829b28e40b6814d0a5617e40bb81cf006238b4751823708220c441cd8b0282db05340b9822909e214ac2fc822102ee073c1c6828f00623a8c0b6907b010a06840ce41cf829a00c4751817306463a8c406414d8a5605342dc418b871a01c20bcc23700e10536018852b045239d40468ea302d6057c0a68d4b01520d7a0a6c2290a5600342fc84b705da02a40384095811a039203ec0b5173d01c6110818b118201c403e801b1fd901c6114818b039e01c403e82a3029a1a3431a902f08521e0c437880d1c4e01d40ac407d80e2062c0e782e10a5608a41668d610bf201f4207835d0e0610a4196407d839e08a46b0818b07220252038c1cf00fa01c20a6c8e105c606dc3d5407180e201d40c581cf04521e0c46081d710dd01f643f82e10a56410403e81a480e314ac43f81cf05c20534038904100fb0a94100889680e305340a181cf045201c43c181b7031623047b786851c6e21bc049851d007201f425381ef1f9a195430884cb14ee12e4109407d8a5614746518cc3018a2efc03e8cb6829b14ac03881cf05c208a428e81a5029a328c66180c5177e135c0158cb7167a0f020a6c1cf05c2069401c851d02f101c60e782e10a3a01c40a681a5007208e40bcc4a703de00a41198eed190605e20f7c039094e073c170818b0a3a2c9c5e9802303dd05e6114851d068905360bc8a61029a14ac523414d828601c40f881cf05c2062c2959041007225ec0a682398a5600e428e823882f3050c03881cf05c214ac28e8201208200e40bc8239818a2f140158cb7188e32620bcc1cf05c2410401c807103e2062c253814d829a00a41198179132e35aa119c52b0072073c170818b0a3a2df467e81ef9a5e29cc08a8e1a829b00e425381cf0a3a2c9c5e9802314e20b747dd40958f06230404a814c83af17bc40e41cf844e22920c5c227114a030c1138a8f02aa08a40618d6115fe00c400182930a3a089c13d81a501da022c0f782e316462e9c5d28bb70d1a29c431a809307510606076825a8187030c1148155011a35842b7827b01da022c6e58ba5176e185c5d340c384f6089c061851d044e00c4820852b072222dc2b781c3030231e401c823306a6133c4c886e9061240ec062865d1b9625ec2458e7103ca09d4222418183860e442ff82071e0e08141ad8227045200c445b85ff014209d42ff852b0ae62bbc025855d06120c2c24480090016353442d414b858216e20a4c013074503160628223198503160a4903b0189052619a8cb902921b9c01c8a4d198905260a483351972052c5df8039169a1a8c3568f170cee0f6c65e809b197604bc1b283d4829700e425083351972052c0a4c149197d052e5c18039169a052c02b80210ba5052e0098fa882930f2466240c5998a00e45a6805706c2326201cc14b010635dc01c8d5b06d6031201cc039029601d404180588073052c5bd801f010635dc55980570292359c05a82f700b6135466081d11af2096430d81d715e23a1c329865b015e02b434e80390c560d2411c86e10252141c0c5837a8293052402b809b077635b20a4c057029601d40a4414b97da052c0abc0bd00ad052e1e88d78829305240c08046818b3814660405997da036c6608d771dda194c32b860d0dde052c02c8d1d018a0be46ad40c5839e37dc5bd8d6306e600f418b8f811af20f7424187051ada026c6b840599dda195c3778653095a00a406d80591ab600d40e78b7b1ac60bd401e8d7913a606fc70a81151ae2026c6b68fab018a34aa0a5ceed0cae1bbc32d862b0ca61a7425680291ace02d40ab805b09aa3de43708f7b029613ec1a481ab0252141c0a88efb1bc50ab60dc8ecd0e31030e076904101160b3402b40398072030c305404d806a013214ac0791d910a4e110886e843f1cdc10f409581260254482428f920635ca058c4b101610a2e1308c7507a2368a130c3bb077214ea12dc08b00ad095e1d6888884930ffc3ea4225933204cc56b421b89d20acc5ed4211903e2092106c5f3062a22ca102c0fd11760d4c1318a1f034e003c00a828e83eb02d466b404b8e7a012c6c7417f82fe3eaa034c2eb019a3ebc143816700d201b411e41e9806a09220ecc03502fd06ce0d98382839b02dc61183d119a1072e0e5853b04aa2ce20e5c25304ae2d720e4c76f0ee507061fa84010f5d) (q (ReplayFast.packedGroup 6 0x43415d402180fe046401087d9016a014203fcd2d000b015403380bd0009012e0358388805302f403f80290096020c5fe81f5079a2f14683805b8ae21072025c083017a00a403f836506d6016c6be8bfd0106012a02dc06f0052014e1898336805300a403f801b00de0e5413d805b06ca045416980b5093e021c06b8571027e04340ec8052827f0cd4669405386ca014c03c8867077213d40ef8d4081af0cd46cf4087816a0d9400f81151e6a3d0466f405b806a01fc014801b00de020c08a80d7027e36d467482f700b60cd46d3803d03a2007c043413f84f6007c04181150ae23cd444681d9066a33541278d3c81af00d400f8db919da0bdc02d81d1066a36ac01e80878c1e0304078407f805201fc043806f010602f460d811500aa2f340118f35066a3002043c0bd00fe020c3228bfa80ff01bc05e808300fe2ff404183370097035c23d81f50ae2035c02583cd08323edc5e28273111a060c625407f80de0cd405a802904f602f403f8c03178615c40ec888d049e2f7a03fc4a100fe3d045e7407f8ae20ee408681d9111a2f841278bc6805302f4041844100522cdc1dc810d165d00a60378083017a09ec00d802917463e542b8835e8053020c05e844106ca2e5419a8f95171a2d4c2b884bb00522daa037c11d038e006c043807f027e39bc3a68305024e287c247848906ce0a6c0378d4707220afc1a4413f810e006c7de407f80fe04a603881c880ff04a42c8903b00fe02f40418bfd01ae11ec0438391027e14641bd413f81062f140ca81f50ae20f340ef8282825340ec03f80bd01062ff413d8996810f40ec13b807f017a006c0d2808317ce10a40434127943a0efc83e81a6810f011c1ae82290376229203fc27b00e2047406d8277124600dc00d8047038e01fc0b784291cde39b411880870b8a049c09f8273030d049e0d3837f084901fe02388a700fe1a2433a892312e6049c094894d12de1d344ba8235045e0b3483b416f914e011c01b822310ae17cc513408792ea088c4b9808712dd041e42681c1129e05bc083895882df25640adc3ff0fb104960498127024a056a083c10707e2255206fc35b04f603b4411887d01be14ec2a7880707ea258206fc27b114e029415180df0fa9058e200888c829f245c16e891f1236246473e86b50dee053c0c48920829f0b7448d891f122e246473e86b50d9a278c48e86bd0c6e3a8c0d588468113096c13b828f011210041264089851e050c07682a505d6022405282ca829311340d6816f038a04540a781630292071c01b85f300fe1a34345838b0d061aec37d82330a0e07cc29082cb06ca1d341ba82010626102c70883a51d8207c20e2c16f05c2050c14780df05460e0a0b7c44d1b1205bc0a181ad04ae06ea0b7c1ad072a00dc11f81bb07160ac4441414f835a11341478163072a00dc03f868d0c861a0c359816f071639b411981f30596114c10081290676053c1b783c3081505be2fd860105963fc41264163954a0a4a0a4c14302920e5455281968293050c18d40df808e113406f83151fb60ffc32088af09fe096c0d588a90716229206fc047089a020406f90591fb5037e06f803707fe0c5c1ca831a81bf011c06f844d010205bc0a48e310d1a0ffc3218fdb06360c5c1c5816282df02040b783f51156130c20088b282df011c06f844d010638c434683ff0c863f6c7ba8271062e0d3c1004163808e037c2268081029238c434686431fb609c411981f30595052652e8083062a3cf45f78bb91d02304a006cbcb179e2e94592836117790006261867d001a0cd44ff80831cea02947408fb7098617dc2b78ea3069e09c41b487d909c20a2c61d83f5094e0002008c07102910036052801102c60b142fb816f00e200320b7c38d001b020c116834903fe00320b1cfb713fe020c73a84c30bee0b3c22b80c386d21c1a008c9ff010639d405280c30022058c0b782d5066d004600880c395fe030c0e44011814a0b144ff80831cea076c7db84c30bee0cdc62681c50022398c16b8221072a162422e42d78abe070423e812d126a0b5209cc5f70e0e268c7a8836902723f3c0a440a581060292101c203008d0a560408e310d1a0a54226866e852b08fc3e080e1109506462ac8346803b064400e41ab83560a52106c51d041906560ca83bc826b115409a42cf81060b3a0a5c08302950a9e04182c30bfa38b2053c0a7029101be271806e81eb03d41f14281865e2062137c2a70795075e296832482bf0bec2a8815f04dd05e61af88ce82ef031465b416b85ae024c18c415f836e075a04acea314b9019652e8177017a0f2c04a837b05d629740bb8033020626ac03283490b923c0c0e0409582f229740af817702d6352c04a85cf14ba05dc7228031029a0bac05482c70b1a161c7e988dc812b31ac293852d029a3d7419882808027004c04a421f8026087a0d8c0130361044e00981128713004c6df40f3802603ca1c1c013076d034e00980d286f7004c20440cf8026033a00ec0130039029e00980a686bf004c1c7400d801a1392137c01304dd05f6009817c825b004c096435d802611d2050c013014102e600680b8832f004c0cb4081802602020dac013036908c6009823086b300346f94241802609021aac01313250d26009873480e7003403943458026249219fc0130f290cae009876886470034681431b8026) (ReplayFast.packedGroup 6 0x18ec08d86731875012606b80a500ca114c2fd8fb706b60da4151838b00023a8c13c84e101be010405482950605010629d83b9134e30ec02d8bb2804f035c22985fb1f6e0d6c061400181ae114c000802705e611f40908041025208647c382eb00e1010600080d700ca372c23e81211e1a114c74982b90bf6009c14882f3054610a4751838b061e09ec04184e101620a2c08a8277009206140208a7a8093223443e81e5019e17bc173865b0d1a188c3418f4f00fa01240b682d9042607bc19d83a68093033c173868d0cde3c144254027804e000406b8ccf007e11f40908073042e02b2013c087042e035c28c812908fa048478685170a2604142298e9305720004032827b007e175c2d38ea306460c1c11c8543084e0afc02388c7029221f40448bbb1165000608a80d7010611f400080f71d263c3436e8049066a011406b847d08a60ae404185fb1d4602140d084e1051629740588026809317ec094851901f216ca022c0d7007e0e6c055400181ae11f407b8f0d08a63a4c15c86dd010617ec751839b0b66021421881a101f20e2c05583350516020c27080b101d60454214802700ea09dc0008e7f00be17cc19f804501260122013c4e11b96079432d86231e9e098401340f981ae11f409483090616121c00482df082903de04185fb0282020c1cd80f71ce63b74193812881ef020c2fd826f0b65035e04185b9010617ec2d885831d46181c16240d38f92223205ccfdd1b8d018e1218c6e80a732140114051914e05cc028838b1316014c03140018002053a05ac001027102ce0008170815f000406940ad80020dea01bc001006d029e00080a6815300043e340a3800204b2043c00105f901fe00080f680fb00040da40798002090203bc00106a901c6000834880db0004195406b800204da033c0010cf50186000881a80bf0004428405d800208b2028c0011329012e000834d03810126422900711ed00fe000837d04c6114c0e0403d875a011c45982ab056e22843f488f48063000418a8106804700040e0401f848e0f9200ac215126a0d9a007c9a900590016007801500d609a40d34001844e14740e78395000222bc1248227000214740e78395115e09ec1fe88b2800314740e783950316088400281b10002008c1688e210e061a3434286350d7600c413d801e8063388434686bb0e0608dc119819d0062097a00fce370852043c6998075015a007c0ac804704e205e40a38077118a1d2443883f7063e3a7c38f803f01f60e72011c0010a3a073c1ca818b11ae0a4c46580490d1a18d40d5804704f604ec46e40018a3a073c1ca81b10316088401180470002235c149887511961f8401e868b009306c41748f6f05c617a447682a3014a23ba01ec51d039e0e54002852b09fe1ae476487191e1e3a7c1b281a30232014461640018046011c0c58221007a1ae4000823704660674018cf0f0672391c1008e8d0cfe0b2a000c03d09fe062c1108d330a3a073c1ca818b0442089c01885f503620ba4381867f0d1a0d8c35d804900023f9a024c8771e1e236a01ec68b1c4100c6011851d0316088400288c510e21f6420184cf0dce18ac156801f1e021b8478740238a3a073c1ca81b1031608841138023007a012c024803109fe34cc03c80011a5901260a188d70ea621d43ab88cb032e1f8428581ab009218bc71b86b50e3e3aec7878e9f01f2137402f81250641012e0a1804b10ea23bc0cb82b508c5012e0a185f51d3a234443b8271089a0d14281403d828614740e783950362062c110810f09fe1a2c6aa80310442062c087862f1c6e14740e78a5d072a001429588d710ea232c0cb80b30e3e1d7459a833d0dda29da018c6d10bea110c1a340238526067414785bd1d3a100c15182cb014a0932010c2a304fa26641128ad70696070c14e80a300d90016010807101520012010c021004601c411388a7072a232c381842902b2056a010c0710a56008460b838700aa02d45fc8395166614ac60b8071071a37dc5ec84d7004614741e78025176e05d404b8039044e20545e583930b220aa2010c02300e20e3429580311bee02d40104031804601c42958061016a0dac0188335121a347c01e8eed199900f6038838d01fa0cd45c386530cb6199c3118add0416012c0eb8d05061e00ec1f6858518dd00c60388061072a0d941b5836d004601f417a80671a42135c0ac8b9b19c600c400f803d095a3bb40df80af015a194c08b86670c1a017456e816b1a26083c35e83771f8d01f60fc8d7e80cf018405a8071066e01c41ca802300a2026c61d4061804601c42958021872a00846498051812e3f9c838867c80630a4c14783f90901008e0118071072a232c0238227154a229a011c02300e214ac05a8f9503ea305c19a827119d2369c01e80b10e11008e0388047029201c41c68df7008e0e5401182270629008e2958c17166601545ec8bf909ae00942958c1700e20e3428e82271796096c45488af08920e4a010c52b07a23722002c075066e14ac032803900ce00c403e806500720cdc1ca852b0042019c30f86550062064c002802304a60772018c06514ba089c081813118d600c40a683951dbe0a6414f8f970b9e3f4c4a240218a560144635810314ba3d74188814d006201940198067026201841138039044200840de80b912ca14c456b405197fe00f42c28bb71832)))) (q (q (ReplayFast.packedGroup 6 0x97401788050076096421e8d1680772edc61e80e31f9900be02e820b00e2002412e8007005e372c04180b100aa194c32d86550c1a377c3118611066a021406e81eb16c100be02e820b00e2002412e800b04b2372c041800700aa194c32a86671bbe1844017805b15ba15c401d86170e9e30c2004cdcb000e020c005818301120154329865b0cce188c004806304b22edc6498add188900266e580830162015432a86110cb6188c3298ddf0c1a199c005804f00920cd40428bb115ba0022024c04903da3462038c081011201c4094404f8caa18443298ddf0cce020c005825900b6013c56e8f8517610226143822a810b02640f38d0c80c714ec40285371a2d00ee6e580550ca6183412c83350076321c61e85dd18ed016e12c884f187d013e6188099001100be0178bb08077185c5b584bb186d00be7728ba680132d9459d83c516c5001e017818300120874003800b0106016c05e840d1b1e1cf412a82f900fd00be13982750016020c004821d000e00bc05e80ed0e6e3fbc7f38001071631e476a835300fe02ec702402f84e609d40038fe700160004017803b21020362004c00b0106001c04280cd02fe02f4133800900c6060c39e840d1b1e095417c807f05e209dc02780ec810b002c003810918ad01fe6cd8b8b01323422031c26d00b9001e03180cd04ce02144568ee10306124414380ad190a05fc003807f1f7a03b44ff8e4f06660cdc7f9408580c6020c65580bd1aca0bac139827501020214105806901da3a0425b81e10ca6199c1da8717075e09fc0a58301142a134c0fb8d2319e202645b2408580c6020419b827304ca05fc07682ed03a9020613a82731fdd01fe0ba83b480ef286403b4063816e0bac005807f00c602646848259186901fe5a08259171501f612c848480f70f942b88d3080eb34c45ee841d19e9018610884f500c101b6036833680e706340cc845f0db9005e0398277002d01ce13b87d880df153c21f405f81d60424270405b801609440c1803a80a30acc028405581620782025c04b024d013e0b28e0080932e8c5a3825916b50116000880c808300041664011859a0004008403f80521cba01dc3d90212063a014c029057a2972014ca5d026609b410e82f10a623d743ac8ffd12d5009e3ec8017806e009c00b87d504f21f9200bc029051e005c000803e802f005c3f04027802e009c00087e0804f00ec0138029051e00fe02381530fcd00ee00b84f50fc200043f340278bd60a3c0148017007e009c3e28a890075009e00085eb051e00a402087cb1512009a020c00106820a3c014827114ba152460d403f80520a3c00b87bb100600044038aad011e1c4c2cf403b843a1faa014c017051e1f8400087e700761f9413c87d502c200a41c2403b802e1f8400087e709ea00ec005803f043a04d43e6826d0fbe142424687d10aee1bec027403f80021f9c3ea82b302260e2c3eb403b8016005c3f080010fce13d42a5803b04361f5201dc2a3002e1f8400087e709ea179410e82bd0f9a1f4c186848c80530acc0054017802e36243ea4017843a0a3c3928729002e06e42f887cd0a1218e43f3805d05860a9c3ef842d0c3206443e9401788ee0a3c0118011005213d43f38047002e1f347f384770bee042c33e402988ee0a3c1388011004601ec02387cd088e0a1436786b106e20ce42dd831d0cf9009e10e87ee8017002c000888f006e220427a802710fa09e47ee8083005205f452e8c1a8053002c00d8037004e21f413c888d000200a4041838b00fe00ec3ff85490fb21fdc225857b017211543fc403b804e21f413c81628053002c00d802710fa09e444684010fe5009e013800b0716220c1528037047e2202013c2a5039e002c00081b705c224b449190410709002e44483ff07fa223413d87ce80030004122800101ae114c751806f0716002c01482770685002e50f88bb06cd00160f6803b0a6900060008ea3000a022c00080d70106001404a812908fa17ec01380411016002c4a582af007e0dfc1bc828d04fa0bac1cd400b81ae114c1848c4306161224245800900160d5c1d88c7b17660d946444041804e035c0418005012a114c23e85fb06b602840208c8710b2310c637404183b60d6c0028fb7004e020c04a80d708fa17ec22980a10ade02d4130830906162ecc6448c29091200241b2841d06ae30e2013c00500021f64013835b07ea25b2013c001201a001600080d708a6009c0028041008a1c1c06c82eb01ce1982022c00100823a8c19480450412229a022c3ad110101060028ea300020104041804514ba020c612894a80830014013838b0002035c229847d1d460194020803f015622ec50f82a10e0d01060418bfd129607d42b880d2800b015417580d700aa01941518049066a009c1c5800108a611f42148ea304fa0de40978041007e02ac45d800506a50106041805b0152010202dc08d0102020c0208823037608fc048404180820d4202ac049066a009c1c5800101063a8c022805b04fa0de40418a5d184a01541a8405b81ae0004041845308fa17ec7518a5d043a02bc612835100aa0e6c1f44055811a09c43ae8055175e3d045914049804e00040248911041209f2024c0010cc1009e00080d708a617ec751856f162202947db835b0ac60a8c1b48027066a0124101804705ca1f64270828b129209e445382e30d12) (q (ReplayFast.packedGroup 5 0x560038014801b00b400282cd0002057c15180db04f60034214801d024600dc023820d02a206bc31f88af0d0e01aa00ec36704d600bc00e400d801a24d40cc80770599003601682cd000200140068366805f08547fc402d859a001401a800101e603c414d802d042a0172016c00501963fe2014c007169e333464d893d0335004e02e84590025009602e89990027082c0094005800e00140e64015879a3282006c26b0045001600380050016003406281cb00ba0eb410580150fa9003652e800d059a00041518025085200c47118196804b00141668001047604f413e400d800e0032002c087000e09ec139800b000a031412883ad1332060c000839b1c9e00f47f488ae800b001c52e8dcb041604540128faf00090096166800100a5001653d8185000a30741e88ca08027001c0bb802d004a004a013c007004e031401c817719322e0c01580be802b001c0218119002a307432f853a803f001c00f4027800e05dc661836b177d007e0ab8ba4802b001c021811903f5004e0038039005a001464c400f804e1004059400980c22a32003c0830016001c00f800905d6003c1288297017a044401c80b10a361072004c009017a002c00380651e490026004800b003e020c00380290076002c0418009005200bc02e800b010600240148097002a004a017c02f1c0a0f341e38e810106243407280991a2900be005800700fe093c03d80748027002c0418029000e045408f811d012e004c024802f079a2ff4093804b00021184164402f8106002c0038c4b00fd004e00580830052025c08a8007005e004c4868099018e093c03f8d1905f22f5a024c0830162002c003852f1c0a0e6407f807e805f359404180550cae1bbc00580b1000e14bc702839919de2f5403f8c511c2a341a014c00700fa192c29d8741049e0be45d440098012019405e802e8013002c00f8083000e0024014803b80b2003c04c8296803f001c12a801e8053001c0048029009200d4740803b02ce01740278aef15f608541eb404f858e00240b38e81006a001c073827d08e2171c2e481fd06b1012601a8e81010608ec73a81e28077020c07482cd019208ec73a8fac8053017401a8007023e025c16682c512ba01cc82d40098016001c03e818514f614ec12780991865001e00380090052087417782f104da03d2004c03b00ca001e004800b000e020c0268109005a350c02b80d11dda096432d8cff0c4614da004c2eb001200ee003804d005f002c0848057005a00e412c809919fd0026041800700ba002401a80cd03d201a404f87430b923edc50c832d058e025c0b3828904f9002602e820b010602c400580710012) (ReplayFast.packedGroup 4 0x260038003000a006c09d8023076609ec5e2894480070cd40098005002e005401183730006002401a810d0e6e0b4c0778aef09120304064801902d23a0409380a51f150066003823b154e11941ab8b57193e33945e48cd9193a074c0a24009802a00140098017001241cc827819f15323edc04d806c8013002c00c80a500110066011800900f20b046524009800e138421c80090c95005600380050026005c0008f0706b6005401a8fab1d02057457780c5053a2b5a00bc27d12222064003827d122200040e1838b002a00d47d58019043e0b4c1eb85cf0912085401082ff01890056003817b025e1382009c00504f604ec080400d800e32ac6e58b39183a30b46158ba518460b6c747400594ba001400b827704f203b400f840102f1001600280bd000a007400680ed000e09cc0c18416801b00140768007000a009400080f3001a00b400e802b1956002c08a811d00260c145e280070f2e276c125809d00290096002802501d900b600280ed001a16e401240139cf2004a012c115001a009200ec005006a05fc0068005001603b400380c5023e007422f81991cca116200ec00715460312006c005059a000400680cd04ce013419b801d05e60e04011401d9f5e00040798a1901da033413382731b1a060c2488e4f01450036002800d01d9))) (q (q (ReplayFast.packedGroup 3 0xbc417782eb0016094410e826d007e03d2004c00500060bac17781a900120bc410e82791fce00042ba838b001e02bc6c740098006001400582eb03520bbc0048035043a09e410f838b1fcd00263978d8304a209b411e4003800602f40098065001600cc4d582511a52017a001c00700060cdc004800d00460ecc5e280a6801b00540048003066e00140e1860107163c1c1038205001a107c588400d8016001c5e2800d01c21f6200ac0070012000c002800b04fa005400080130e6e005c740812b004e2f1402888a6802f001c13e825d19560004014802b142a33ac5ae8ca119ce03545e740158502008a009c0070399) (ReplayFast.packedGroup 2 0x10dc111894f00de25ba006c003000a2b1c00080090006055446181cf0546001478384290fae229403381b2801300140018fee800b09ec0008003003606f404b8a868003000c0008005034a0602002c0030021000613d8003000a2b04000827b000e2aa44cb8cc4800b09ec0208ac10007001400480bd0006)) (q (ReplayFast.packedGroup 1 0x112002c00104f2001c001899700ce33b2000c003000a2b1c0038009000600040aa88c3039e003400586011e0e081c214800f09ea4104661400f9186) (ReplayFast.packedGroup 0 0x41800300020bac0028277014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21963 : (runProg 6 (evenMask 217) (s21963,get4 s21963 0) p21963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h84 h86 h88 h90 h92 h102 h104 h106 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5006,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1070 u86 86),(R Z6090 u116 116),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z7007,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z272 u22 22),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1452,(R Z6288 u83 83),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z7150,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3602⟩,⟨⟨(R u79 Z539 79),Z5435,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6667,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7354 u83 83),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3832⟩,⟨⟨Z722,(R Z5783 u36 36),Z722,Z722⟩,⟨(R u104 Z2009 104),(R Z6840 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3153 127),Z7742,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5051,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6119,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2343,(R Z7042 u82 82),Z2343,Z2343⟩,Z3353⟩,⟨⟨(R u79 Z341 79),(R (R Z5361 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,Z6407,Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R (R Z7187 u82 82) u83 83) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3645⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5541 u90 90),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1798,(R Z6712 u122 122),Z1798,Z1798⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7483 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R (R Z3911 u22 22) u86 86)⟩,⟨⟨(R u79 Z752 79),Z5834,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3203,(R Z7784 u116 116),Z3203,Z3203⟩,(R Z4821 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5086 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1285 u90 90),Z6163,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2360 42),(R (R Z7067 u83 83) u122 122),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3455⟩,⟨⟨Z406,(R (R (R Z5380 u22 22) u36 36) u86 86),Z406,Z406⟩,⟨Z1536,Z6536,Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3730⟩,⟨⟨Z669,(R Z5576 u90 90),Z669,Z669⟩,⟨Z1885,(R Z6738 u68 68),Z1885,Z1885⟩,⟨(R u113 Z2958 113),Z7606,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4267 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),(R Z5978 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u42 Z2144 42),(R Z6907 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3238 63),(R Z7842 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4913⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5170,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z6212 u82 82),Z1356,Z1356⟩,⟨(R (R Z2399 u102 102) u106 106),Z7124,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3500⟩,⟨⟨(R u42 Z475 42),(R (R Z5406 u22 22) u86 86),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,⟨(R u113 Z2731 113),(R (R Z7282 u82 82) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3774⟩,⟨⟨Z706,Z5742,Z706,Z706⟩,⟨Z1932,(R (R (R Z6778 u68 68) u83 83) u122 122),Z1932,Z1932⟩,⟨(R u127 Z3050 127),Z7701,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4602 u102 102)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6031,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2229,Z6965,Z2229,Z2229⟩,(R u127 Z3263 127),(R (R Z4948 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5012 u36 36) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z6096,Z1075,Z1075⟩,⟨Z2303,Z7014,Z2303,Z2303⟩,Z3316⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5336 u22 22) u86 86) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1479,Z6310,Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z7161,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R u79 Z550 79),Z5482,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6690 u116 116),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u63 Z2815 63),(R (R Z7361 u83 83) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3866⟩,⟨⟨(R u15 Z732 15),(R Z5792 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2029,(R Z6846 u68 68),Z2029,Z2029⟩,⟨(R u127 Z3164 127),(R Z7747 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4793 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5073 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6131,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2348,(R Z7047 u82 82),Z2348,Z2348⟩,Z3375⟩,⟨⟨Z349,(R (R Z5365 u22 22) u86 86),Z349,Z349⟩,⟨Z1504,(R Z6448 u122 122),Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z7218 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3663⟩,⟨⟨(R u15 Z622 15),(R (R Z5546 u36 36) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R Z6721 u68 68),Z1809,Z1809⟩,⟨(R u104 Z2899 104),Z7584,(R u104 Z2899 104),(R u104 Z2899 104)⟩,(R (R Z4059 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),Z5860,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2095,Z6888,Z2095,Z2095⟩,⟨Z3217,(R (R Z7795 u116 116) u122 122),Z3217,Z3217⟩,(R Z4864 u36 36)⟩⟩,⟨⟨⟨Z152,(R (R Z5105 u36 36) u90 90),Z152,Z152⟩,⟨Z1294,(R (R Z6170 u82 82) u83 83),Z1294,Z1294⟩,⟨Z2364,Z7097,Z2364,Z2364⟩,Z3462⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1549 u90 90),Z6546,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2668 u36 36),(R Z7251 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3741⟩,⟨⟨Z688,(R Z5619 u102 102),Z688,Z688⟩,⟨Z1896,(R (R Z6747 u68 68) u122 122),Z1896,Z1896⟩,⟨(R u42 Z2977 42),(R Z7620 u116 116),(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R (R Z4277 u22 22) u86 86) u102 102)⟩,⟨⟨(R u79 Z793 79),(R Z5995 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z6913 u82 82),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u127 Z3250 127),(R (R Z7852 u116 116) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4919⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1377 92),(R (R Z6223 u82 82) u116 116),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7129,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3521⟩,⟨⟨(R Z506 u90 90),(R (R Z5411 u22 22) u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6595,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2739 113),(R (R Z7290 u82 82) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3800⟩,⟨⟨Z710,Z5748,Z710,Z710⟩,⟨Z1942,(R Z6808 u68 68),Z1942,Z1942⟩,⟨(R u127 Z3062 127),Z7710,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4737 u90 90)⟩,⟨⟨(R Z938 u20 20),Z6042,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2236 u108 108),Z6984,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3268 63),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5023 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R Z6102 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2327,(R Z7031 u116 116),Z2327,Z2327⟩,Z3320⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5340 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1483,Z6328,Z1483,Z1483⟩,⟨(R u113 Z2531 113),(R Z7169 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),Z5504,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6700 u122 122),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2841 127),(R (R Z7387 u83 83) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3875⟩,⟨⟨(R u79 Z744 79),(R Z5807 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2064 104),(R (R Z6860 u68 68) u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3177,(R Z7758 u122 122),Z3177,Z3177⟩,(R (R Z4797 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5077 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1236,Z6140,Z1236,Z1236⟩,⟨Z2352,(R Z7053 u83 83),Z2352,Z2352⟩,Z3393⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5370 u22 22) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1512,Z6512,Z1512,Z1512⟩,⟨(R u49 Z2550 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3672⟩,⟨⟨(R u79 Z646 79),(R (R Z5553 u90 90) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R Z6727 u68 68),Z1815,Z1815⟩,⟨(R u49 Z2920 49),(R Z7594 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4127 u22 22) u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z5887 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2134 u106 106),Z6893,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3224 u122 122),Z7813,(R Z3224 u122 122),(R Z3224 u122 122)⟩,Z4894⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5135,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1298,(R Z6190 u82 82),Z1298,Z1298⟩,⟨Z2368,Z7103,Z2368,Z2368⟩,Z3467⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6558 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z7256 u82 82) u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3761⟩,⟨⟨Z694,(R Z5713 u36 36),Z694,Z694⟩,⟨(R Z1918 u102 102),(R (R Z6755 u68 68) u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2987,(R (R Z7631 u116 116) u122 122),Z2987,Z2987⟩,(R (R Z4294 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6015 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6919 u83 83),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,(R u127 Z3254 127),(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1427 92),(R (R Z6232 u82 82) u122 122),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3561⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5415 u22 22) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z6618 u116 116),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨Z2750,(R (R Z7306 u83 83) u122 122),Z2750,Z2750⟩,Z3816⟩,⟨⟨Z714,(R (R Z5757 u36 36) u102 102),Z714,Z714⟩,⟨(R Z1948 u40 40),(R (R Z6817 u68 68) u122 122),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u44 Z3085 44),(R Z7727 u116 116),(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z4747⟩,⟨⟨Z1023,Z6060,Z1023,Z1023⟩,⟨(R u44 (R u42 Z2243 42) 44),(R Z6991 u122 122),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,(R u63 Z3272 63),(R Z4968 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5043,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1171,(R Z6108 u83 83),Z1171,Z1171⟩,⟨Z2338,(R (R Z7035 u116 116) u122 122),Z2338,Z2338⟩,Z3335⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1494,Z6344,Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R Z7177 u82 82) u83 83),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3639⟩,⟨⟨(R u44 Z580 44),(R Z5534 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1788 u36 36),(R (R Z6707 u116 116) u122 122),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2852 127),(R (R Z7397 u83 83) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881⟩,⟨⟨(R u79 Z748 79),Z5824,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2075 104),(R (R Z6873 u68 68) u122 122),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3199,(R Z7766 u116 116),Z3199,Z3199⟩,(R Z4815 u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5082 u22 22) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1260,Z6155,Z1260,Z1260⟩,⟨Z2356,(R Z7060 u83 83),Z2356,Z2356⟩,Z3403⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5376 u22 22) u36 36) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1522 u22 22),Z6526,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2595 49),(R Z7239 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3684⟩,⟨⟨(R u79 Z657 79),(R Z5561 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1871,(R (R Z6731 u68 68) u82 82),Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z7599,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R (R Z4259 u22 22) u86 86) u90 90)⟩,⟨⟨(R u15 Z767 15),(R Z5959 u68 68),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6899,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R Z3228 u122 122),(R Z7817 u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩,(R Z4907 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5160 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,(R Z6196 u82 82),Z1308,Z1308⟩,⟨Z2390,Z7118,Z2390,Z2390⟩,Z3493⟩,⟨⟨(R u65 Z452 65),(R (R Z5394 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6566 u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2713 49),(R Z7268 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3765⟩,⟨⟨Z702,(R Z5721 u102 102),Z702,Z702⟩,⟨Z1923,(R (R (R Z6761 u68 68) u82 82) u116 116),Z1923,Z1923⟩,⟨(R u63 Z3031 63),Z7693,(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z4302 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6022 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2156 42),(R Z6943 u116 116),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R u127 Z3258 127),(R (R (R Z4943 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨Z262,(R (R (R Z5327 u22 22) u86 86) u90 90),Z262,Z262⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z6270 u83 83),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2478 u40 40),(R Z7144 u122 122),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3575⟩,⟨⟨(R u15 Z519 15),(R Z5420 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6628 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u22 22),(R (R Z7331 u83 83) u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3827⟩,⟨⟨Z718,(R Z5775 u36 36),Z718,Z718⟩,⟨(R Z2002 u40 40),(R Z6835 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3128 63),(R (R Z7731 u116 116) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4757⟩,⟨⟨(R Z1046 u22 22),Z6067,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2249 44),(R Z6998 u116 116),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3292 127),(R Z4974 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5008,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1071 u86 86),(R Z6091 u116 116),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2261 44),(R Z7008 u122 122),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3298 127)⟩,⟨⟨Z275,(R (R (R Z5332 u22 22) u86 86) u90 90),Z275,Z275⟩,⟨Z1465,(R (R Z6290 u83 83) u122 122),Z1465,Z1465⟩,⟨(R u49 Z2514 49),(R Z7151 u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3613⟩,⟨⟨(R u79 Z543 79),Z5446,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1712,Z6668,Z1712,Z1712⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7356 u83 83),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3847⟩,⟨⟨Z723,(R Z5784 u36 36),Z723,Z723⟩,⟨(R u104 Z2010 104),(R Z6842 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3154 127),Z7744,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R (R Z4789 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5052,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1217 88),Z6120,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2344,(R Z7043 u82 82),Z2344,Z2344⟩,Z3357⟩,⟨⟨(R u79 Z343 79),(R (R Z5362 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1500,Z6408,Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R Z7191 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3649⟩,⟨⟨Z618,(R (R (R Z5542 u36 36) u90 90) u102 102),Z618,Z618⟩,⟨Z1799,(R Z6713 u68 68),Z1799,Z1799⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7487 u116 116) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u79 Z753 79),Z5857,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6883 u68 68) u122 122),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3211,(R Z7786 u122 122),Z3211,Z3211⟩,Z4855⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5087 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1286 u90 90),Z6164,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2361 42),Z7069,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3456⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5381 u22 22) u36 36) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1542,Z6538,Z1542,Z1542⟩,⟨(R u113 Z2632 113),(R Z7246 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3733⟩,⟨⟨Z671,(R Z5581 u90 90),Z671,Z671⟩,⟨Z1892,(R Z6742 u68 68),Z1892,Z1892⟩,⟨(R Z2961 u122 122),(R Z7609 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R (R Z4270 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),(R Z5986 u68 68),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 Z2145 42),(R Z6908 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3247 63),(R Z7849 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4916⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5183,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1364 u28 28),(R Z6218 u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7125 u116 116),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3501⟩,⟨⟨(R u42 Z478 42),(R (R Z5408 u22 22) u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1627 u24 24) u28 28),Z6579,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2732 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3793⟩,⟨⟨Z707,Z5743,Z707,Z707⟩,⟨Z1933,(R Z6787 u68 68),Z1933,Z1933⟩,⟨(R u127 Z3051 127),(R Z7702 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4618 u102 102)⟩,⟨⟨(R Z888 u20 20),Z6032,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2230,(R Z6968 u116 116),Z2230,Z2230⟩,(R u63 Z3265 63),(R (R Z4949 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5015 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z6098 u122 122),Z1129,Z1129⟩,⟨Z2317,(R Z7015 u122 122),Z2317,Z2317⟩,Z3317⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5337 u22 22) u86 86) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1480,Z6311,Z1480,Z1480⟩,⟨(R u113 Z2527 113),(R Z7162 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617⟩,⟨⟨(R u79 Z551 79),Z5484,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6691 u116 116),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u63 Z2826 63),(R Z7368 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3868⟩,⟨⟨(R u15 Z741 15),(R Z5795 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2061 104),(R (R Z6847 u68 68) u122 122),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3165 127),Z7755,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4794 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1228 88),Z6132,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2349 42),(R (R Z7050 u82 82) u116 116),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3378⟩,⟨⟨Z353,(R (R Z5367 u22 22) u86 86),Z353,Z353⟩,⟨Z1506,Z6494,Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z7219 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3665⟩,⟨⟨(R u15 Z630 15),(R (R Z5548 u36 36) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1812,(R Z6722 u68 68),Z1812,Z1812⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7585 u116 116),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,(R (R Z4060 u22 22) u86 86)⟩,⟨⟨(R u15 Z760 15),Z5869,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2130 u106 106),Z6890,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3218,(R Z7796 u122 122),Z3218,Z3218⟩,(R Z4866 u36 36)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5107 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1295,(R Z6174 u82 82),Z1295,Z1295⟩,⟨(R u42 Z2365 42),Z7098,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3463⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6547,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7253 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3756⟩,⟨⟨Z689,Z5660,Z689,Z689⟩,⟨Z1897,(R (R Z6751 u68 68) u82 82),Z1897,Z1897⟩,⟨Z2978,(R Z7622 u122 122),Z2978,Z2978⟩,(R (R (R Z4278 u22 22) u86 86) u102 102)⟩,⟨⟨(R u79 Z794 79),(R Z6000 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R (R Z6914 u82 82) u116 116),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,(R u127 Z3251 127),Z4920⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5314 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1393 u83 83),(R Z6226 u82 82),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3524⟩,⟨⟨(R Z507 u106 106),(R (R Z5412 u22 22) u86 86),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z6596,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u113 Z2743 113),(R (R (R Z7291 u82 82) u116 116) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3810⟩,⟨⟨Z711,Z5749,Z711,Z711⟩,⟨Z1943,(R Z6810 u68 68),Z1943,Z1943⟩,⟨(R u127 Z3063 127),(R Z7711 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4740⟩,⟨⟨(R Z939 u20 20),Z6050,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2237 u108 108),Z6988,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3269 63),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5027 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1154 u24 24),(R Z6103 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2328,Z7032,Z2328,Z2328⟩,Z3321⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,(R Z6338 u116 116),Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z7170 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3632⟩,⟨⟨Z562,(R Z5529 u90 90),Z562,Z562⟩,⟨Z1765,(R Z6702 u116 116),Z1765,Z1765⟩,⟨(R u127 Z2847 127),(R (R Z7392 u83 83) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3878⟩,⟨⟨(R u79 Z745 79),(R Z5812 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2065 104),(R Z6861 u68 68),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3194,(R Z7763 u116 116),Z3194,Z3194⟩,(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1238,Z6146,Z1238,Z1238⟩,⟨(R u42 Z2353 42),(R Z7055 u83 83),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3395⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5371 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1513,(R Z6521 u116 116),Z1513,Z1513⟩,⟨(R u49 Z2551 49),(R Z7225 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3677⟩,⟨⟨(R u79 Z647 79),(R (R Z5556 u90 90) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R (R Z6728 u68 68) u116 116),Z1817,Z1817⟩,⟨(R u49 Z2921 49),Z7595,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4182⟩,⟨⟨(R u15 Z764 15),Z5947,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2135,Z6895,Z2135,Z2135⟩,⟨(R Z3225 u122 122),(R Z7814 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩,Z4897⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z5144,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1305,(R Z6192 u82 82),Z1305,Z1305⟩,⟨Z2377,(R Z7104 u116 116),Z2377,Z2377⟩,Z3488⟩,⟨⟨(R u65 Z447 65),(R (R Z5391 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6559 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z7257 u82 82),Z2700,Z2700⟩,Z3762⟩,⟨⟨Z695,(R Z5715 u36 36),Z695,Z695⟩,⟨(R Z1919 u102 102),(R (R Z6756 u68 68) u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,(R Z7632 u122 122),Z3018,Z3018⟩,(R (R Z4297 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6016 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2153 42),(R Z6921 u83 83),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3255 127),(R (R Z4940 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,(R (R Z5319 u22 22) u86 86),Z244,Z244⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z6242 u83 83),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7136 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3563⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5416 u22 22) u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z7321 u83 83),Z2753,Z2753⟩,Z3817⟩,⟨⟨Z715,(R (R Z5759 u36 36) u102 102),Z715,Z715⟩,⟨Z1977,(R Z6829 u68 68),Z1977,Z1977⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z7728,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,Z4749⟩,⟨⟨Z1038,Z6062,Z1038,Z1038⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6993,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,(R u63 Z3273 63),(R (R Z4969 u36 36) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5044,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1181 u83 83),Z6111,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2339,(R Z7036 u122 122),Z2339,Z2339⟩,Z3341⟩,⟨⟨(R u79 Z331 79),(R (R Z5358 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1495,(R Z6347 u122 122),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R Z7178 u82 82) u83 83),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3641⟩,⟨⟨(R Z586 u28 28),(R Z5537 u90 90),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1789 u36 36),(R (R Z6708 u116 116) u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2855,Z7412,Z2855,Z2855⟩,Z3884⟩,⟨⟨(R u79 Z749 79),Z5828,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6878 u68 68) u116 116),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z3200,(R (R Z7767 u116 116) u122 122),Z3200,Z3200⟩,(R (R Z4817 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5083 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1274,Z6156,Z1274,Z1274⟩,⟨Z2357,(R Z7062 u83 83),Z2357,Z2357⟩,Z3434⟩,⟨⟨(R u104 Z394 104),(R (R (R Z5377 u22 22) u36 36) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1526 u22 22),(R Z6530 u122 122),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2597 49),(R Z7240 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3686⟩,⟨⟨(R u79 Z658 79),(R Z5572 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1873,(R Z6733 u68 68),Z1873,Z1873⟩,⟨(R u113 Z2953 113),Z7601,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),(R (R Z5962 u68 68) u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6900 u122 122),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R Z3229 u122 122),(R Z7837 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩,Z4910⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5161 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1311 u28 28),(R Z6199 u82 82),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R (R Z2395 u102 102) u106 106),Z7119,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3495⟩,⟨⟨Z459,(R (R Z5396 u22 22) u86 86),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6567 u122 122),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2718 49),(R (R Z7269 u82 82) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3767⟩,⟨⟨Z703,(R Z5723 u102 102),Z703,Z703⟩,⟨Z1929,(R (R Z6762 u68 68) u82 82),Z1929,Z1929⟩,⟨(R u63 Z3037 63),(R Z7694 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4306 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6024 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2189,Z6960,Z2189,Z2189⟩,(R u127 Z3259 127),(R (R Z4944 u22 22) u86 86)⟩⟩,⟨⟨⟨Z265,(R (R (R Z5328 u22 22) u86 86) u90 90),Z265,Z265⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z6272 u83 83),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u104 Z2494 104),Z7146,(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3589⟩,⟨⟨(R u15 Z524 15),(R (R Z5421 u36 36) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6660,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u22 22),(R Z7343 u83 83),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3829⟩,⟨⟨Z719,(R Z5777 u36 36),Z719,Z719⟩,⟨(R u104 Z2004 104),(R (R Z6836 u68 68) u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3140 63),(R Z7732 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4764⟩,⟨⟨(R Z1048 u22 22),Z6070,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2252 44),Z6999,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3293 127),(R Z4975 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u86 86),Z6094,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z7012,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,(R u127 Z3299 127)⟩,⟨⟨Z284,(R (R (R Z5334 u22 22) u86 86) u90 90),Z284,Z284⟩,⟨Z1470,(R (R Z6291 u83 83) u122 122),Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z7159,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R u79 Z544 79),(R Z5465 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1735 u36 36),(R Z6670 u122 122),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2806,(R (R Z7359 u83 83) u116 116),Z2806,Z2806⟩,Z3854⟩,⟨⟨(R u15 Z726 15),(R Z5788 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2013 104),(R Z6844 u68 68),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3162 127),(R Z7745 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R (R Z4790 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5053,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6128,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2345,(R Z7044 u82 82),Z2345,Z2345⟩,Z3359⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5363 u22 22) u36 36) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1501,Z6410,Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R Z7216 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3651⟩,⟨⟨(R u15 Z619 15),(R (R Z5543 u36 36) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1800,(R (R Z6714 u68 68) u82 82),Z1800,Z1800⟩,⟨(R u104 Z2888 104),Z7578,(R u104 Z2888 104),(R u104 Z2888 104)⟩,(R (R Z4057 u22 22) u86 86)⟩,⟨⟨(R u79 Z754 79),Z5858,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2083,(R Z6884 u82 82),Z2083,Z2083⟩,⟨Z3212,(R Z7791 u116 116),Z3212,Z3212⟩,(R (R Z4859 u36 36) u102 102)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z5088 u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1287,(R Z6166 u122 122),Z1287,Z1287⟩,⟨Z2362,(R Z7079 u116 116),Z2362,Z2362⟩,Z3458⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6539,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),(R (R Z7247 u82 82) u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3735⟩,⟨⟨Z679,(R Z5583 u90 90),Z679,Z679⟩,⟨Z1893,(R (R Z6745 u68 68) u116 116),Z1893,Z1893⟩,⟨(R u42 Z2968 42),(R Z7611 u122 122),(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R (R (R Z4274 u22 22) u36 36) u86 86)⟩,⟨⟨(R u79 Z789 79),(R Z5990 u68 68),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2146 42),(R Z6909 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3248 127),(R (R Z7850 u116 116) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4917⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5189,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1370 92),(R Z6220 u82 82),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2401,Z7126,Z2401,Z2401⟩,Z3505⟩,⟨⟨Z486,(R (R Z5409 u22 22) u86 86),Z486,Z486⟩,⟨(R (R Z1628 u24 24) u28 28),Z6587,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2733 113),(R Z7288 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3794⟩,⟨⟨Z708,Z5746,Z708,Z708⟩,⟨Z1934,(R (R Z6792 u68 68) u122 122),Z1934,Z1934⟩,⟨(R u127 Z3056 127),Z7708,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4733⟩,⟨⟨(R Z889 u22 22),(R Z6034 u82 82),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2231,(R Z6970 u122 122),Z2231,Z2231⟩,(R u63 Z3266 63),(R (R Z4950 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5017 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R Z6099 u122 122),Z1141,Z1141⟩,⟨Z2319,(R Z7024 u116 116),Z2319,Z2319⟩,Z3318⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5338 u22 22) u86 86) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1481,Z6312,Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z7167 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),Z5495,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1761 u102 102),(R Z6698 u122 122),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z7369 u83 83) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3873⟩,⟨⟨(R u79 Z742 79),(R Z5802 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2062 104),(R Z6848 u68 68),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3166 127),(R Z7756 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4795 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5075 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6135,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2350,(R Z7051 u82 82),Z2350,Z2350⟩,Z3380⟩,⟨⟨Z354,(R (R Z5368 u22 22) u86 86),Z354,Z354⟩,⟨Z1507,Z6496,Z1507,Z1507⟩,⟨(R u49 Z2548 49),(R Z7221 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3668⟩,⟨⟨(R u15 Z634 15),(R (R Z5550 u36 36) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R Z6723 u68 68),Z1813,Z1813⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7587 u122 122),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z4114⟩,⟨⟨(R u15 Z761 15),(R Z5875 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2131 u106 106),Z6891,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3219,(R Z7805 u116 116),Z3219,Z3219⟩,(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5111 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1296,(R Z6176 u82 82),Z1296,Z1296⟩,⟨(R u42 Z2366 42),Z7099,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3464⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6548,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7254 u82 82) u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3758⟩,⟨⟨Z690,(R (R Z5663 u36 36) u102 102),Z690,Z690⟩,⟨Z1911,(R (R Z6753 u68 68) u82 82),Z1911,Z1911⟩,⟨(R u42 Z2981 42),(R Z7627 u116 116),(R u42 Z2981 42),(R u42 Z2981 42)⟩,(R (R Z4282 u22 22) u86 86)⟩,⟨⟨Z810,(R Z6007 u68 68),Z810,Z810⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6915 u82 82),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,(R u127 Z3252 127),(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5315 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z6228 u82 82),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7133,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3536⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5413 u22 22) u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u92 Z1645 92),(R Z6599 u122 122),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2744 113),(R (R Z7292 u82 82) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3811⟩,⟨⟨Z712,(R (R Z5755 u36 36) u102 102),Z712,Z712⟩,⟨Z1944,(R Z6812 u68 68),Z1944,Z1944⟩,⟨Z3068,(R Z7720 u116 116),Z3068,Z3068⟩,(R Z4742 u102 102)⟩,⟨⟨(R Z940 u20 20),Z6052,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2238 u108 108),(R Z6989 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3270 63),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z6104 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2329,(R Z7033 u122 122),Z2329,Z2329⟩,Z3325⟩,⟨⟨(R u15 Z309 15),(R (R Z5352 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1491,(R Z6339 u116 116),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z7171 u116 116) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3633⟩,⟨⟨Z565,(R (R Z5532 u36 36) u90 90),Z565,Z565⟩,⟨(R Z1786 u36 36),(R Z6703 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2849 127),(R (R Z7394 u83 83) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3879⟩,⟨⟨(R u79 Z746 79),(R Z5815 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2073 104),(R (R Z6862 u68 68) u122 122),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3195,Z7764,Z3195,Z3195⟩,(R Z4799 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1241,Z6147,Z1241,Z1241⟩,⟨(R u42 Z2354 42),(R Z7058 u83 83),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3397⟩,⟨⟨(R u88 Z382 88),(R (R Z5372 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1516,(R Z6522 u116 116),Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R (R Z7226 u82 82) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3680⟩,⟨⟨(R u79 Z648 79),(R (R Z5558 u90 90) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1845 104),(R Z6729 u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2926 49),(R Z7596 u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R u15 Z765 15),(R Z5954 u68 68),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6897,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R Z3226 u122 122),(R Z7815 u116 116),(R Z3226 u122 122),(R Z3226 u122 122)⟩,Z4900⟩⟩,⟨⟨⟨Z194,Z5145,Z194,Z194⟩,⟨Z1306,(R Z6194 u82 82),Z1306,Z1306⟩,⟨Z2378,Z7105,Z2378,Z2378⟩,Z3489⟩,⟨⟨(R u65 Z449 65),(R (R Z5392 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6563,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7263 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3763⟩,⟨⟨Z696,(R Z5719 u102 102),Z696,Z696⟩,⟨(R Z1920 u102 102),(R (R Z6758 u68 68) u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3024 63),Z7689,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6018 u68 68) u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2154 42),(R Z6922 u83 83),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u127 Z3256 127),(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5323 u22 22) u86 86),Z247,Z247⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z6255 u83 83),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3566⟩,⟨⟨Z512,(R (R Z5417 u22 22) u86 86),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6624,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2767,(R Z7322 u83 83),Z2767,Z2767⟩,Z3823⟩,⟨⟨Z716,(R (R Z5760 u36 36) u102 102),Z716,Z716⟩,⟨(R Z1998 u40 40),(R Z6830 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3124,(R Z7729 u122 122),Z3124,Z3124⟩,(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R Z1044 u22 22),Z6063,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6995,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,(R u63 Z3274 63),(R (R Z4970 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5045,Z35,Z35⟩,⟨(R u88 (R u84 Z1213 84) 88),Z6112,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2340,(R (R Z7037 u82 82) u83 83),Z2340,Z2340⟩,Z3351⟩,⟨⟨(R u79 Z335 79),(R (R Z5359 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1496,(R Z6348 u122 122),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R (R Z7179 u82 82) u83 83),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3642⟩,⟨⟨(R u92 Z594 92),(R Z5538 u90 90),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1796,(R Z6710 u122 122),Z1796,Z1796⟩,⟨Z2859,(R Z7441 u116 116),Z2859,Z2859⟩,Z3885⟩,⟨⟨(R u79 Z750 79),Z5831,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6879 u68 68),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3201,(R Z7768 u122 122),Z3201,Z3201⟩,(R Z4818 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5084 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1282 u90 90),(R Z6159 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2358,(R (R Z7065 u83 83) u116 116),Z2358,Z2358⟩,Z3451⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R (R Z5378 u22 22) u36 36) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1529,(R Z6532 u122 122),Z1529,Z1529⟩,⟨(R u49 Z2598 49),(R Z7242 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3688⟩,⟨⟨(R u79 Z659 79),(R Z5573 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1874,(R Z6735 u68 68),Z1874,Z1874⟩,⟨(R u113 Z2955 113),Z7603,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4263 u22 22) u86 86)⟩,⟨⟨(R u79 Z785 79),(R (R Z5964 u68 68) u82 82),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u42 Z2141 42),(R (R Z6901 u82 82) u83 83),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3232 63),(R Z7839 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5164 u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,(R Z6210 u82 82),Z1341,Z1341⟩,⟨(R (R Z2396 u102 102) u106 106),Z7120,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3496⟩,⟨⟨Z471,(R (R Z5404 u22 22) u86 86),Z471,Z471⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6568 u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7270 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3769⟩,⟨⟨Z704,(R Z5724 u102 102),Z704,Z704⟩,⟨Z1930,(R (R (R Z6763 u68 68) u82 82) u122 122),Z1930,Z1930⟩,⟨(R u127 Z3045 127),Z7695,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4308 u22 22) u86 86)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z6026 u68 68) u122 122),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u44 Z2191 44),Z6961,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3260 127),(R (R Z4946 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R (R Z5329 u22 22) u86 86) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u92 (R Z1443 u90 90) 92),(R Z6280 u83 83),(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u104 Z2495 104),Z7148,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3593⟩,⟨⟨(R u15 Z525 15),(R Z5423 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6663 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7351 u83 83),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3830⟩,⟨⟨Z720,(R Z5778 u36 36),Z720,Z720⟩,⟨(R u104 Z2006 104),(R Z6837 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3151 127),Z7733,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4784 u22 22) u86 86)⟩,⟨⟨Z1063,Z6072,Z1063,Z1063⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z7000 u122 122),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,(R u127 Z3294 127),(R Z4976 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5011,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u86 86),Z6095,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2295,(R Z7013 u116 116),Z2295,Z2295⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1478,(R (R Z6292 u83 83) u122 122),Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z7160 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨(R u79 Z545 79),(R Z5469 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1754,(R Z6672 u122 122),Z1754,Z1754⟩,⟨(R u63 Z2814 63),(R Z7360 u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩,⟨⟨(R u15 Z731 15),(R Z5791 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2019,(R (R Z6845 u68 68) u116 116),Z2019,Z2019⟩,⟨(R u127 Z3163 127),Z7746,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z6130,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2347,(R Z7045 u82 82),Z2347,Z2347⟩,Z3372⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1503,Z6412,Z1503,Z1503⟩,⟨(R u49 Z2545 49),(R Z7217 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3661⟩,⟨⟨(R u15 Z621 15),(R (R Z5545 u36 36) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R Z6720 u68 68),Z1808,Z1808⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7580,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,(R (R Z4058 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),Z5859,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u42 Z2084 42),(R Z6885 u83 83),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3213,(R Z7794 u116 116),Z3213,Z3213⟩,(R Z4862 u36 36)⟩⟩,⟨⟨⟨Z146,(R Z5104 u90 90),Z146,Z146⟩,⟨Z1293,(R Z6168 u122 122),Z1293,Z1293⟩,⟨Z2363,Z7096,Z2363,Z2363⟩,Z3460⟩,⟨⟨Z429,(R (R (R Z5384 u22 22) u86 86) u102 102),Z429,Z429⟩,⟨(R (R Z1548 u86 86) u90 90),Z6540,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7249 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3739⟩,⟨⟨Z680,(R (R Z5608 u36 36) u102 102),Z680,Z680⟩,⟨Z1894,(R Z6746 u68 68),Z1894,Z1894⟩,⟨(R u42 Z2975 42),Z7619,(R u42 Z2975 42),(R u42 Z2975 42)⟩,(R (R (R Z4276 u22 22) u36 36) u86 86)⟩,⟨⟨(R u79 Z791 79),(R Z5992 u68 68),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z6911 u82 82),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u127 Z3249 127),(R Z7851 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4918⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1371 92),(R (R Z6222 u82 82) u116 116),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7127 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3517⟩,⟨⟨Z496,(R (R Z5410 u22 22) u86 86),Z496,Z496⟩,⟨(R Z1630 u24 24),(R Z6591 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),(R (R Z7289 u82 82) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3799⟩,⟨⟨Z709,Z5747,Z709,Z709⟩,⟨Z1941,(R Z6807 u68 68),Z1941,Z1941⟩,⟨(R u127 Z3061 127),(R Z7709 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4735 u22 22) u86 86)⟩,⟨⟨Z934,(R Z6036 u82 82),Z934,Z934⟩,⟨Z2235,Z6982,Z2235,Z2235⟩,(R u63 Z3267 63),(R (R Z4951 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5019 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1142,(R Z6100 u122 122),Z1142,Z1142⟩,⟨Z2326,(R Z7026 u122 122),Z2326,Z2326⟩,Z3319⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5339 u22 22) u86 86) u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1482,Z6316,Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z7168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),Z5497,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1762 u106 106),(R Z6699 u122 122),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2840 127),(R (R Z7374 u83 83) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3874⟩,⟨⟨(R u79 Z743 79),(R Z5805 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2063 104),(R Z6857 u68 68),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3175,Z7757,Z3175,Z3175⟩,(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5076 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1235,Z6139,Z1235,Z1235⟩,⟨Z2351,(R (R Z7052 u82 82) u122 122),Z2351,Z2351⟩,Z3392⟩,⟨⟨Z364,(R (R Z5369 u22 22) u86 86),Z364,Z364⟩,⟨Z1510,Z6511,Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z7223 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3670⟩,⟨⟨(R u79 Z645 79),(R (R Z5551 u90 90) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,(R Z6725 u68 68),Z1814,Z1814⟩,⟨Z2912,Z7593,Z2912,Z2912⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u15 Z762 15),Z5882,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2133 u106 106),Z6892,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3223,(R Z7812 u116 116),Z3223,Z3223⟩,Z4892⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5112 u90 90),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1297,(R Z6184 u82 82),Z1297,Z1297⟩,⟨(R u42 Z2367 42),Z7101,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3465⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,Z6555,Z1553,Z1553⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z7255 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3759⟩,⟨⟨Z693,(R (R Z5708 u36 36) u102 102),Z693,Z693⟩,⟨Z1912,(R (R Z6754 u68 68) u82 82),Z1912,Z1912⟩,⟨(R u42 Z2984 42),(R Z7629 u122 122),(R u42 Z2984 42),(R u42 Z2984 42)⟩,(R (R Z4290 u22 22) u86 86)⟩,⟨⟨Z811,(R Z6014 u68 68),Z811,Z811⟩,⟨(R u44 (R u42 Z2151 42) 44),(R (R Z6916 u82 82) u122 122),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,(R u127 Z3253 127),(R (R (R Z4938 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z5317 u22 22) u36 36) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1426 92),(R (R Z6231 u82 82) u122 122),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7134 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3542⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5414 u22 22) u86 86),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u92 (R u88 Z1649 88) 92),Z6608,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2745 113),(R Z7297 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3813⟩,⟨⟨Z713,(R (R Z5756 u36 36) u102 102),Z713,Z713⟩,⟨(R Z1946 u40 40),(R Z6814 u68 68),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3071,(R Z7722 u122 122),Z3071,Z3071⟩,Z4745⟩,⟨⟨(R Z941 u20 20),Z6058,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2240 u108 108),Z6990,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3271 63),Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5034,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),(R Z6106 u83 83),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2330,(R Z7034 u116 116),Z2330,Z2330⟩,Z3326⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1492,Z6342,Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R Z7172 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3635⟩,⟨⟨(R u44 Z574 44),(R (R Z5533 u90 90) u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1787 u36 36),(R (R Z6706 u116 116) u122 122),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2850 127),(R (R (R Z7396 u83 83) u116 116) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880⟩,⟨⟨(R u79 Z747 79),(R Z5816 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2074 104),(R Z6872 u68 68),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3198,(R Z7765 u122 122),Z3198,Z3198⟩,(R Z4814 u90 90)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z5080 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1247,Z6148,Z1247,Z1247⟩,⟨(R u42 Z2355 42),(R Z7059 u83 83),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3399⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R (R Z5373 u22 22) u36 36) u86 86) u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1519,(R Z6523 u116 116),Z1519,Z1519⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),(R Z7238 u82 82),(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,Z3682⟩,⟨⟨(R u79 Z656 79),(R Z5560 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R Z6730 u68 68) u122 122),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2929 49),Z7597,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R (R (R Z4258 u22 22) u86 86) u90 90)⟩,⟨⟨(R u15 Z766 15),(R Z5955 u68 68),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6898 u116 116),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨Z3227,(R (R Z7816 u116 116) u122 122),Z3227,Z3227⟩,(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5148 u36 36) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,(R Z6195 u82 82),Z1307,Z1307⟩,⟨Z2384,(R Z7106 u122 122),Z2384,Z2384⟩,Z3491⟩,⟨⟨(R u65 Z450 65),(R (R Z5393 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6564,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z7264 u82 82) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3764⟩,⟨⟨Z697,(R Z5720 u102 102),Z697,Z697⟩,⟨(R Z1922 u102 102),(R (R Z6760 u68 68) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3025 63),Z7691,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4299 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6019 u68 68) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2155 42),(R (R Z6931 u83 83) u122 122),(R u42 Z2155 42),(R u42 Z2155 42)⟩,(R u127 Z3257 127),(R (R (R Z4942 u22 22) u36 36) u86 86)⟩⟩,⟨⟨⟨Z249,(R (R Z5326 u22 22) u86 86),Z249,Z249⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z6256 u83 83),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2454,(R Z7142 u116 116),Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u15 Z518 15),(R Z5419 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6627 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2775 u22 22),(R Z7330 u83 83),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3826⟩,⟨⟨Z717,(R Z5774 u36 36),Z717,Z717⟩,⟨(R Z2001 u40 40),(R Z6833 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3127 63),(R Z7730 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4754 u90 90)⟩,⟨⟨(R Z1045 u22 22),Z6064,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2248 44),Z6997,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3291 127),(R Z4971 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6117,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2342,(R Z7040 u82 82),Z2342,Z2342⟩,Z3352⟩,⟨⟨(R u79 Z340 79),(R (R Z5360 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1497,Z6406,Z1497,Z1497⟩,⟨Z2541,(R (R Z7184 u82 82) u83 83),Z2541,Z2541⟩,Z3644⟩,⟨⟨(R u92 Z603 92),(R Z5539 u90 90),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1797,(R Z6711 u122 122),Z1797,Z1797⟩,⟨Z2870,(R Z7450 u116 116),Z2870,Z2870⟩,Z3886⟩,⟨⟨(R u79 Z751 79),Z5833,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6881 u68 68) u116 116),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3202,(R Z7775 u122 122),Z3202,Z3202⟩,(R Z4820 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5085 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1283 u90 90),(R Z6160 u116 116),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2359 42),(R Z7066 u83 83),(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3452⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z5379 u22 22) u36 36) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1530,Z6535,Z1530,Z1530⟩,⟨(R u49 Z2606 49),(R Z7244 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3725⟩,⟨⟨(R u79 Z660 79),(R Z5574 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1879,(R Z6737 u68 68),Z1879,Z1879⟩,⟨(R u113 Z2956 113),(R Z7604 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4266 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z5970 u68 68),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u42 Z2143 42),(R Z6906 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3234 63),(R (R Z7841 u116 116) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4912 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5166,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R Z6211 u82 82),Z1355,Z1355⟩,⟨(R Z2397 u106 106),Z7122,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3498⟩,⟨⟨(R u42 Z472 42),(R (R Z5405 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6571,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7271 u82 82) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3773⟩,⟨⟨Z705,Z5739,Z705,Z705⟩,⟨Z1931,(R (R Z6768 u68 68) u83 83),Z1931,Z1931⟩,⟨(R u127 Z3049 127),(R Z7696 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4310 u22 22) u86 86)⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R Z6027 u68 68) u122 122),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u44 Z2197 44),Z6962,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3261 127),(R (R Z4947 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R (R (R Z5330 u22 22) u36 36) u86 86) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1447,(R (R Z6282 u83 83) u116 116),Z1447,Z1447⟩,⟨(R Z2503 u108 108),(R Z7149 u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3595⟩,⟨⟨(R u15 Z531 15),(R Z5427 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6664 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7352 u83 83) u122 122),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3831⟩,⟨⟨Z721,(R Z5781 u36 36),Z721,Z721⟩,⟨(R u104 Z2007 104),(R (R Z6838 u68 68) u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3152 127),(R Z7738 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R (R Z4785 u22 22) u86 86) u90 90)⟩,⟨⟨Z1064,Z6080,Z1064,Z1064⟩,⟨(R u44 (R u42 Z2255 42) 44),(R Z7006 u116 116),(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,(R u127 Z3295 127),(R Z4978 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21963 ok21963)
