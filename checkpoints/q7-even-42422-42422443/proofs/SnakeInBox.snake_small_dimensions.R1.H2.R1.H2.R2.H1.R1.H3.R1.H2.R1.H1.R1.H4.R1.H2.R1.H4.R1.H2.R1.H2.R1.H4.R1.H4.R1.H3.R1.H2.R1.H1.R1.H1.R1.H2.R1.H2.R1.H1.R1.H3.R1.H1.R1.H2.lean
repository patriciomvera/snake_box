import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359035) (lf 936852081955274788) (lf 90117)) (node (lf 8486322024707362447522) (lf 819747494782369816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 663623) (lf 8053850188) (lf 663623) (lf 663623)) (node (lf 7852630117) (lf 7248150536) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797105876965343236) (lf 3539313) (lf 1044932977064558640) (lf 9887797105876965343236)) (node (lf 35737416622097) (lf 6862945485923151052828) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125265038) (lf 909832137485139980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 666609717912698892) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108525670533) (lf 1080959579020197934) (lf 7674755359649806499890) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 837761896110571560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 860288695843356722) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 909808493555646484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117414157133615939732) (lf 7895963147455695224848) (lf 936852083834486844) (lf 8117414157133615939732)) (node (lf 139101174472891) (lf 927841585239539766) (lf 139101174472891) (lf 139101174472891)) (node (lf 138003407790235) (lf 76968229961736) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050865) (lf 9002920916466635718676) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3293509) (lf 990902974870536228) (lf 1089541)) (node (lf 26940786647049) (lf 1080959575597105176) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1080981565830070358) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 936849882931986440) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 3539325) (lf 945863679390810160) (lf 9731956871)) (node (lf 133602945163411) (lf 9297978754052024352796) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750395921) (lf 860288693830090772) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753663541480) (lf 909804095509233676) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 963870385950048390) (lf 105564055994432) (lf 9003056040948131495986) (lf 963870385950048390)) (node (lf 8120639529) (lf 954855486422417448) (lf 8120639529) (lf 8120639529)) (node (lf 1098995421161226388) (lf 882808887433527356) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366109) (lf 828743699055116308) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 819734303461523472) (lf 909834884116725828) (lf 1564833)) (node (lf 1564847) (lf 102262635069498) (lf 1564847) (lf 1564847)) (node (lf 53332555767837) (lf 846758097832804360) (lf 53332555767837) (lf 53332555767837)) (node (lf 3178765) (lf 846767993437601828) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 828753594659766310) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 105559559241752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 6375637000) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461608) (lf 945863679390810120) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 82209907356971112272592904) (lf 963859940119330832) (lf 1098993765584617520) (lf 82209907356971112272592904)) (node (lf 4094107685) (lf 85769960652828) (lf 4094107685) (lf 4094107685)) (node (lf 102158438002440724053245970) (lf 1098983322371915796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 9002839847275296391180) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111123) (lf 138549404860512) (lf 9002893914660080746552) (lf 14698111123)) (node (lf 67623924949035) (lf 7084387489496965791790) (lf 67623924949035) (lf 67623924949035)) (node (lf 5839167513) (lf 108858899685446) (lf 5839167513) (lf 5839167513)) (node (lf 1139548161054572732) (lf 801722104780570644) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 4362346521) (lf 9298023783451228373008) (lf 8560280150977884684358) (lf 4362346521)) (node (lf 680003) (lf 105561169952832) (lf 680003) (lf 680003)) (node (lf 1135028616763703452) (lf 108856349065224) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3359007) (lf 101158828245028) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 9003056034351061729318) (lf 2885787659)) (node (lf 1433647) (lf 116556286296088) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 12818677768) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 1098992666072973320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403094675) (lf 8053612568) (lf 7674692309255023198258) (lf 10403094675)) (node (lf 65424633258023) (lf 1080949680529866780) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704933445) (lf 7248535588) (lf 5704933445) (lf 5704933445)) (node (lf 8121147479) (lf 8560226075896518934540) (lf 8121147479) (lf 8121147479))) (node (node (lf 86322065875085) (lf 6198808649475800924176) (lf 9003056044246666379320) (lf 86322065875085)) (node (lf 9224227824150620029082) (lf 8855392014166615818286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 991257) (lf 114356457824336) (lf 991257) (lf 991257)) (node (lf 2023663) (lf 8560136008302017871892) (lf 2023663) (lf 2023663))) (node (node (lf 10773348921001831055364) (lf 1080943082923098128) (lf 9003002015344788996178) (lf 10773348921001831055364)) (node (lf 6912860231) (lf 1080969471739166784) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 1098969576328445960) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 936846584397053988) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 1098981670956531748) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 92365419511832) (lf 1384489) (lf 1384489)) (node (lf 581641) (lf 954876377143345230) (lf 581641) (lf 581641)) (node (lf 7852564517) (lf 891810587452260360) (lf 7852564517) (lf 7852564517))) (node (node (lf 10537246859) (lf 3375481) (lf 936849882931986480) (lf 10537246859)) (node (lf 62126769446953) (lf 8855193845887406506012) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 990896930777956364) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 801717702841630732) (lf 1974385) (lf 1974385))) (node (node (lf 116558232961156) (lf 927841589735833654) (lf 9002920932959310135346) (lf 116558232961156)) (node (lf 3825655833) (lf 864783493874843688) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 1004410480989077554) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255135803) (lf 1098959680723779604) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 9297915697060171284496) (lf 9003002003250161090620) (lf 270363)) (node (lf 12953559197) (lf 981884780768084022) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956933029609626) (lf 846753699786227720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 8117513229723985657876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 990906273405468708) (lf 4630585349)) (node (lf 57727112224777) (lf 100062001020952) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291179273090748661770) (lf 1135024762164019286) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 1098979471933243400) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706443) (lf 3506559) (lf 1098986069003108400) (lf 13892706443)) (node (lf 1089973376418857106) (lf 8855274910680699322396) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7583965201) (lf 891817739512496148) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 6789203536828359393292) (lf 1990771) (lf 1990771))) (node (node (lf 84626873552489231146975240) (lf 10939531340) (lf 7674692312553558081592) (lf 84626873552489231146975240)) (node (lf 66524816023577) (lf 963862687287787560) (lf 66524816023577) (lf 66524816023577)) (node (lf 5839151175) (lf 891820484734795844) (lf 5839151175) (lf 5839151175)) (node (lf 114852675792886373586534460) (lf 936830091722620948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564827) (lf 837748700628860944) (lf 936856481880997956) (lf 1564827)) (node (lf 96718788228421268288176160) (lf 963872581281824826) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 68725718556749) (lf 936830091722391560) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457297) (lf 936839987327189028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 990883183661023270) (lf 13355835527)) (node (lf 11745452171) (lf 113254932774936) (lf 11745452171) (lf 11745452171)) (node (lf 59929625469003) (lf 105015708942344) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 1098986069003108360) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817677) (lf 1080953530431176720) (lf 127550597431344) (lf 114909770817677)) (node (lf 7852204069) (lf 927827293198991388) (lf 7852204069) (lf 7852204069)) (node (lf 118211795902611) (lf 105015977410596) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389599349) (lf 7674728317161321299980) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618171440365453450) (lf 819734300642705424) (lf 8117477220718175928376) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 7822284274044454305838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 991319) (lf 990902981514461258) (lf 991319) (lf 991319)) (node (lf 1007727) (lf 7305739396888977145876) (lf 1007727) (lf 1007727))) (node (node (lf 6510092321) (lf 79172890886160) (lf 8560226109981379395658) (lf 6510092321)) (node (lf 1728707) (lf 954868680561950784) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 120952453365768) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 111055640854564) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403029131) (lf 3309923) (lf 7231925411090868355114) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 117655797940248) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300615) (lf 134148203995144) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788191944845590604) (lf 1098999263142838280) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 7305793456577180106802) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 7084333443002902364200) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 105014769352746) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 9003001976861882023948) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730843) (lf 7084252365015470014480) (lf 7674728343549600366652) (lf 121508719730843)) (node (lf 4362575931) (lf 963865985822670894) (lf 4362575931) (lf 4362575931)) (node (lf 67626206978123) (lf 115455969452114) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445859000902036996286) (lf 7453367392674450538516) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 56627600613383) (lf 9298239956233342550032) (lf 1099005860212736104) (lf 56627600613383)) (node (lf 98531217821735768159698950) (lf 1080977167783411788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 93465736462344) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 1098976173398310948) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 990899676335603748) (lf 1335429)) (node (lf 57727112241189) (lf 819750793317302296) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436383241) (lf 113257751511118) (lf 5436383241) (lf 5436383241)) (node (lf 16443547845) (lf 990889780730806280) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246853) (lf 3473785) (lf 1098979471933243440) (lf 10537246853)) (node (lf 11216124835161333678120) (lf 7084333436405832597532) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5436465169) (lf 105012756578316) (lf 5436465169) (lf 5436465169)) (node (lf 62129722499121) (lf 909804095509135372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691192343) (lf 864793393975787578) (lf 936846586276347954) (lf 3691192343)) (node (lf 66524816023607) (lf 927833887450169384) (lf 66524816023607) (lf 66524816023607)) (node (lf 134704470319253) (lf 990896933328093234) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980598971) (lf 7231871355800711905300) (lf 16980598971) (lf 16980598971))) (node (node (lf 221207) (lf 783705505100316688) (lf 7453376426261984362564) (lf 221207)) (node (lf 1135012671898730652) (lf 1080963974181027894) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725987057755) (lf 76973061799944) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 990873289130475540) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 1044950569250865188) (lf 2483200005)) (node (lf 57728185999369) (lf 102261024309272) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 1135039055815114848) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121098345) (lf 936852081955274760) (lf 8121098345) (lf 8121098345))) (node (node (lf 7600842263877932630150) (lf 734172510832263184) (lf 936859778536783920) (lf 7600842263877932630150)) (node (lf 3825623061) (lf 7822284264148849655836) (lf 3825623061) (lf 3825623061)) (node (lf 14027440272) (lf 945860935041040404) (lf 14027440272) (lf 14027440272)) (node (lf 7718199347) (lf 801717706734059532) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 1080977171206242382) (lf 9002857885863061717048) (lf 6107144219)) (node (lf 105565532897448) (lf 1080956277062631464) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804116066455) (lf 990899676537126980) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 1098959680723877908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 837748703581650960) (lf 8560280149878373056580) (lf 1564815)) (node (lf 869299194305118368) (lf 1080966172667281466) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 105181121531399715726983244) (lf 1098959680723648520) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3326229) (lf 93461709930532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 891803995751956615) (lf 3277149) (lf 8560118003799113007142) (lf 891803995751956615)) (node (lf 15771984011) (lf 131948912148504) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 108858027065352) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1098987168514752520) (lf 7315742763) (lf 7315742763))) (node (node (lf 114359947894926) (lf 95668450738200) (lf 7231952437086679138354) (lf 114359947894926)) (node (lf 7852236821) (lf 963856088607408156) (lf 7852236821) (lf 7852236821)) (node (lf 133605361377491) (lf 111063492804644) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 9002893890470824935436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51131384569877) (lf 927820693310210064) (lf 8560226100085774745656) (lf 51131384569877)) (node (lf 138001394393267) (lf 864786794020339758) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120967253) (lf 111063493083210) (lf 8120967253) (lf 8120967253)) (node (lf 115457138689183988937637950) (lf 8117396136133673811988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 105563922071696) (lf 954842292282884112) (lf 1044946171472969802) (lf 105563922071696)) (node (lf 125908377182341) (lf 8855401031261475225664) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827023) (lf 91262686642184) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 127550328537124) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624270987) (lf 3244397) (lf 8560280135584721895466) (lf 13624270987)) (node (lf 855780147877691534) (lf 1135026961187029016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858267791) (lf 76972189581324) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 666609713080860684) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 92369916461096) (lf 8117450195821876772914) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855220874082240544808) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158293) (lf 105014769844266) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 747678904554389524) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 8855139796094808195088) (lf 9002893916859104002108) (lf 121506840682637)) (node (lf 8389107771) (lf 1135002771931267118) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 120959097733212) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 8560172037099036901396) (lf 8658067553) (lf 8658067553))) (node (node (lf 100617059377319) (lf 864776894657298456) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583311200390) (lf 116556286296140) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990851) (lf 103358119936008) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 909828284765110308) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 909835981346619428) (lf 1204363)) (node (lf 31338833174537) (lf 927837185984806936) (lf 31338833174537) (lf 31338833174537)) (node (lf 860241) (lf 1080980466318442580) (lf 860241) (lf 860241)) (node (lf 7047274535) (lf 846777889042399240) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301739535) (lf 3391869) (lf 1098981670956531760) (lf 5301739535)) (node (lf 3959873587) (lf 783712105122873372) (lf 3959873587) (lf 3959873587)) (node (lf 6510223437) (lf 105013292859412) (lf 6510223437) (lf 6510223437)) (node (lf 111225898279995991730552880) (lf 76973061996556) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429642899) (lf 1080966172667043898) (lf 8560280139982768406578) (lf 14429642899)) (node (lf 4362543145) (lf 1080956277062467624) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 882810542673657912) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 6789167512429386874900) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 8855220860888101011472) (lf 9002902928456405270596) (lf 86441664369572614215221262)) (node (lf 516143) (lf 9298023806540972556346) (lf 516143) (lf 516143)) (node (lf 51133398229021) (lf 765693303332175880) (lf 51133398229021) (lf 51133398229021)) (node (lf 3350935) (lf 1098959680724369428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3162451) (lf 127550597431332) (lf 13221601413)) (node (lf 15570641062) (lf 927847081589604376) (lf 15570641062) (lf 15570641062)) (node (lf 1053955576127045770) (lf 76972189384712) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404841) (lf 1098981670956531720) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175837705) (lf 864780748316999696) (lf 990906273405468720) (lf 26939175837705)) (node (lf 7852236851) (lf 9298023790048298139676) (lf 7852236851) (lf 7852236851)) (node (lf 16107839632) (lf 1044940126843371540) (lf 16107839632) (lf 16107839632)) (node (lf 16443662515) (lf 7453313345080875483148) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537361547) (lf 1080983768276009050) (lf 7748515317645549535288) (lf 10537361547)) (node (lf 12886417576) (lf 9298239969427482083368) (lf 12886417576) (lf 12886417576)) (node (lf 1108007568553853078) (lf 1098986069003329604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153060609606975708) (lf 7305712375291212873748) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 9003056050843736145988) (lf 2214830097)) (node (lf 1153027620231119008) (lf 1135009369001230394) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103053717661) (lf 97859890610184) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440925) (lf 909820588183601188) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751602697) (lf 3440993) (lf 8560172046994641551398) (lf 2751602697)) (node (lf 1540266) (lf 113257751363608) (lf 1540266) (lf 1540266)) (node (lf 59928820162573) (lf 115455096930312) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250187) (lf 1098989367538040840) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 10939531288) (lf 8560118010396182773810) (lf 3422724115)) (node (lf 11363716799950966112276) (lf 9298140883638609985564) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 8929206032956583854226) (lf 120959097602084) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138554908754132) (lf 8560199054298754662412) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 85837127663781805736280084) (lf 79171279847440) (lf 8560280143281303289912) (lf 85837127663781805736280084)) (node (lf 138001260109995) (lf 1080959575597350958) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120868889) (lf 945870277333106768) (lf 8120868889) (lf 8120868889)) (node (lf 2105535) (lf 7231970434992514236436) (lf 2105535) (lf 2105535))) (node (node (lf 417827) (lf 8855401004873196158992) (lf 990906274479308880) (lf 417827)) (node (lf 1026937276495052932) (lf 981890279936835648) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 876647) (lf 936839987327189000) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 846774590507466788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1155085) (lf 3285391) (lf 882803388063301680) (lf 1155085)) (node (lf 8781505959233624260750) (lf 131949449314328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 860290892316508172) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 7231790286609372577804) (lf 16175194319) (lf 16175194319))) (node (node (lf 5704458261) (lf 95668450983982) (lf 7748524321546269409330) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 819747497601056808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852433477) (lf 111063492804656) (lf 7852433477) (lf 7852433477)) (node (lf 8121131113) (lf 828743699055018004) (lf 8121131113) (lf 8121131113))) (node (node (lf 121508719730837) (lf 6862945479326081286160) (lf 8560199080687033729084) (lf 121508719730837)) (node (lf 68723839311901) (lf 837769592691966006) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733373595) (lf 1099005860212703327) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 9002902902068126203924) (lf 8658034753) (lf 8658034753))) (node (node (lf 127005875314855) (lf 1080949679992307736) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436399685) (lf 119853210615884) (lf 5436399685) (lf 5436399685)) (node (lf 7315726437) (lf 114354578391048) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 101162317971492) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 990895278289027108) (lf 286725)) (node (lf 8486285992611741450374) (lf 837761893560287256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094343) (lf 138546787385420) (lf 7047094343) (lf 7047094343)) (node (lf 7315693637) (lf 134148203610120) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 1098976173398310960) (lf 9887797112474035109892)) (node (lf 62126769446959) (lf 7084306414808068325404) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 909804096918732812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 9002677717688710758412) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771907383428) (lf 95668451344430) (lf 7748542335944778924082) (lf 85771907383428)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 64327672045589) (lf 860290894866645042) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 936830091722522644) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 756683908678221840) (lf 9002947960054632546364) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 8855364996966898057270) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 76969035268104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050817) (lf 8117504222524730900500) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3342661) (lf 1044946171204288548) (lf 872488965)) (node (lf 57727649128485) (lf 95665565057048) (lf 57727649128485) (lf 57727649128485)) (node (lf 50033081294923) (lf 117655798022230) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 990893079265738760) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745239183) (lf 3359103) (lf 990899676335603760) (lf 11745239183)) (node (lf 837769598262853778) (lf 7084387479601361141788) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418129) (lf 860290892853379092) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124957392) (lf 936825693676109836) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1677893641) (lf 1135012670153392192) (lf 1098976173398786098) (lf 1677893641)) (node (lf 8120639513) (lf 954855488033030184) (lf 8120639513) (lf 8120639513)) (node (lf 9003002017000365523092) (lf 936852082962071612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 846758097833033748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1826977) (lf 8855256889685120040976) (lf 9002920942854914785348) (lf 1826977)) (node (lf 1581121) (lf 927843784262795322) (lf 1581121) (lf 1581121)) (node (lf 68725987057741) (lf 882786895388639240) (lf 68725987057741) (lf 68725987057741)) (node (lf 3244301) (lf 882796790993436708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 846767993437683750) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 1080969471201902616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132458688581) (lf 14965571592) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108541542568) (lf 990899676335603720) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 82209907429036952849072140) (lf 981874338628845584) (lf 1044956066809086000) (lf 82209907429036952849072140)) (node (lf 4094107669) (lf 1134992876326453276) (lf 4094107669) (lf 4094107669)) (node (lf 102158438020455122562727954) (lf 105014769303588) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 9002857861673805905932) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627467) (lf 702640708586242064) (lf 8560181064089500958776) (lf 12550627467)) (node (lf 67623924883483) (lf 837765194645454894) (lf 67623924883483) (lf 67623924883483)) (node (lf 794711) (lf 1098987168514957382) (lf 794711) (lf 794711)) (node (lf 1153060609204125884) (lf 9002812830075578630164) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6509830169) (lf 927820693310636048) (lf 1044943972449714246) (lf 6509830169)) (node (lf 1614019) (lf 1135012667535753280) (lf 1614019) (lf 1614019)) (node (lf 138553297895580) (lf 111055640756232) (lf 138553297895580) (lf 138553297895580)) (node (lf 3408159) (lf 103358119936036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 1098969576329019430) (lf 5033271307)) (node (lf 26941189349415) (lf 1135023662652096536) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 7248535560) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1098993765584617480) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013707411) (lf 13087211544) (lf 8117414167024857743410) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433491) (lf 134153237332004) (lf 7852433491) (lf 7852433491)) (node (lf 8121147447) (lf 936825695555420172) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186389) (lf 6420169578360718196752) (lf 1098979471933669432) (lf 103914386186389)) (node (lf 9224227824150619963546) (lf 954858786567913518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449786155032) (lf 1098992666073096272) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023615) (lf 846758101054357524) (lf 2023615) (lf 2023615))) (node (node (lf 1368103) (lf 79172891050000) (lf 9003056058540317540434) (lf 1368103)) (node (lf 5839052807) (lf 9298239982621621616704) (lf 5839052807) (lf 5839052807)) (node (lf 1876163) (lf 828755793682972680) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 990889780730806308) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 891820483057057828) (lf 1106053)) (node (lf 26940786663461) (lf 1080956277062172696) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047012361) (lf 963883576398102606) (lf 7047012361) (lf 7047012361)) (node (lf 6778560549) (lf 909824986230177800) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720901) (lf 3408249) (lf 990893079265738800) (lf 86321394720901)) (node (lf 62125695639569) (lf 756690507358601244) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535523155985) (lf 990868890211549196) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946281) (lf 828739301008506892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954848892909928580) (lf 100066497658934) (lf 7748569357542543196210) (lf 954848892909928580)) (node (lf 8120639543) (lf 8855301938875533361192) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785941) (lf 891817741525762098) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 747678905225494548) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 6715398548333900709904) (lf 1044938474891575356) (lf 270359)) (node (lf 16980123837) (lf 1080963973644025910) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956382669815962) (lf 882782497342062600) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 8560235087493820203028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1044949469739221028) (lf 1409392645)) (node (lf 31339370061833) (lf 100063611633688) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291233316286277107722) (lf 119854821277786) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 882808885621522440) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3539327) (lf 936857579513495600) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 837755300651417628) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192721) (lf 909832138022010900) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 7231925394598193938444) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 131952334995532) (lf 8117414170323392626744) (lf 1269787)) (node (lf 66524279021593) (lf 9298122875837170237480) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986667591) (lf 909834883244310596) (lf 7986667591) (lf 7986667591)) (node (lf 139105067245789) (lf 990873288056373268) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 7896044212248988041232) (lf 9002947964452679057476) (lf 1826971)) (node (lf 96718788228421268019740704) (lf 963872582892437562) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 51132995575837) (lf 945837291111350280) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490065) (lf 990883183660941348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 1044926379994775590) (lf 11208417415)) (node (lf 15772016811) (lf 116553870311448) (lf 15772016811) (lf 15772016811)) (node (lf 51132458688525) (lf 107764957872136) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449976939) (lf 936857579513495560) (lf 7449976939) (lf 7449976939))) (node (node (lf 87970662170764) (lf 89619862323216) (lf 1099005860212703280) (lf 87970662170764)) (node (lf 7852204053) (lf 954848889352650780) (lf 7852204053) (lf 7852204053)) (node (lf 133605361361107) (lf 107764957872164) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131093) (lf 8117450174931155845132) (lf 8121131093) (lf 8121131093))) (node (node (lf 1286173) (lf 837748699420622864) (lf 909828287046959160) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 7896071250339426730030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 712729) (lf 990902975072010314) (lf 712729) (lf 712729)) (node (lf 1007711) (lf 7453313349478921994260) (lf 1007711) (lf 1007711))) (node (node (lf 10805813393) (lf 1134986279256686608) (lf 936859780415881290) (lf 10805813393)) (node (lf 1613893) (lf 8855392024062220468288) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 127550328438792) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 114354578391076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3342691) (lf 7674647268860702900266) (lf 11476770955)) (node (lf 96218744414351) (lf 1135024762163740696) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967755) (lf 860268902083624972) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429788193594314358860) (lf 127550597431304) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 12013756563) (lf 864783498371137576) (lf 7453367409167124955186) (lf 12013756563)) (node (lf 101717107957927) (lf 783718699239850024) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 909832139498405930) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1044912086612508684) (lf 16577880279) (lf 16577880279))) (node (node (lf 88521223348365) (lf 702640711807500304) (lf 8117450201319434911804) (lf 88521223348365)) (node (lf 35738222026781) (lf 981880384332185646) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398212635) (lf 1098993765584724050) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 7674728321559367811092) (lf 2105473) (lf 2105473))) (node (node (lf 88858040197222780681601030) (lf 1134986279257047056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 113257751363660) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 1098971775351734280) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 846777889042399268) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1044942872669356068) (lf 1138823)) (node (lf 31339370061863) (lf 837765192095219736) (lf 31339370061863) (lf 31339370061863)) (node (lf 860229) (lf 1135020364117311566) (lf 860229) (lf 860229)) (node (lf 134155989721284) (lf 1044932977064558600) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 702640716170477700) (lf 3187075) (lf 882808885621522480) (lf 702640716170477700)) (node (lf 11216124826914795094032) (lf 783712102170083356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192783) (lf 76973062479884) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 936825693676011532) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838675991) (lf 927843788759089210) (lf 9002947954557074407474) (lf 5838675991)) (node (lf 31339772715033) (lf 954855485617045544) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206597) (lf 1044940128856637490) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315739) (lf 8560036929110215540756) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 7822203192758487072784) (lf 7674737355146901635140) (lf 188431)) (node (lf 532543) (lf 1135007169977974838) (lf 532543) (lf 532543)) (node (lf 53332555816989) (lf 1098955282677071880) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 9003001981259928535060) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3408207) (lf 1044956066809085988) (lf 4630683653)) (node (lf 128105521160359) (lf 1080966172666970136) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314768011) (lf 138546787582048) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584161833) (lf 990895278289027080) (lf 7584161833) (lf 7584161833))) (node (node (lf 1187857) (lf 783715955024183312) (lf 990902974870536240) (lf 1187857)) (node (lf 7852204083) (lf 864776896805077020) (lf 7852204083) (lf 7852204083)) (node (lf 131955422773392) (lf 945837291984273428) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 9002812825677532119052) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959644179) (lf 1135020366734786638) (lf 7305793459875714990136) (lf 3959644179)) (node (lf 12886417590) (lf 92367030583336) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568553951430) (lf 1044942872669577284) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719037) (lf 6789203541226405904404) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 9297996761853464100880) (lf 990899677409542212) (lf 8191210140627507527822)) (node (lf 1153027620231151800) (lf 102262635233338) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139103053766869) (lf 91262015537160) (lf 139103053766869) (lf 139103053766869)) (node (lf 3424537) (lf 801734195516096548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 8560136018197622521894) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 8053686296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388872717) (lf 111063492804616) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 990902974870536200) (lf 7181262891) (lf 7181262891))) (node (node (lf 114359947894924) (lf 100066497314840) (lf 7453313365971596410930) (lf 114359947894924)) (node (lf 7852040213) (lf 963856090218020892) (lf 7852040213) (lf 7852040213)) (node (lf 120410953375891) (lf 111057050353700) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 8560181039900245147660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 51131384569869) (lf 954842291477086224) (lf 936849884811231288) (lf 51131384569869)) (node (lf 103916399583387) (lf 9298023799943902789678) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510256153) (lf 111057922941002) (lf 6510256153) (lf 6510256153)) (node (lf 2105595) (lf 8560117993903508357140) (lf 2105595) (lf 2105595))) (node (node (lf 303139) (lf 8855391997673941401616) (lf 9003056054142271029322) (lf 303139)) (node (lf 125358554259650) (lf 963875881427320896) (lf 125358554259650) (lf 125358554259650)) (node (lf 8657838173) (lf 828753594659684360) (lf 8657838173) (lf 8657838173)) (node (lf 3326245) (lf 7248150564) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11476885643) (lf 3260781) (lf 1098971775352274986) (lf 11476885643)) (node (lf 1071961176664260774) (lf 131948912312344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405532717255) (lf 105012756086796) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 6567707499954620760076) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 819750800632234030) (lf 8560172053591711318066) (lf 1220629)) (node (lf 135802102669479) (lf 783718702192640040) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820741) (lf 1098983323848310826) (lf 6241820741) (lf 6241820741)) (node (lf 16577650871) (lf 765693303332306964) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719763613) (lf 702640714760290320) (lf 8560181066288524214332) (lf 121508719763613)) (node (lf 68723570860061) (lf 1080959576134516782) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139091) (lf 1098999263142862940) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 882786898073387028) (lf 8658067521) (lf 8658067521))) (node (node (lf 96218610196615) (lf 85767007469592) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035941177349128326) (lf 1135023662652096588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990819) (lf 107756703318024) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 936849882931986468) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3178821) (lf 1044943972181000228) (lf 1335435)) (node (lf 57728185999399) (lf 954858784151683096) (lf 57728185999399) (lf 57728185999399)) (node (lf 663561) (lf 116556286394452) (lf 663561) (lf 663561)) (node (lf 6912794663) (lf 882806686598234120) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239499) (lf 3416479) (lf 891820483057057840) (lf 3154239499)) (node (lf 92487031319406406267060242) (lf 9297942725255005323292) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7583965261) (lf 81370236092436) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 1098955282677268492) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159239) (lf 963875884313002048) (lf 990889781804892210) (lf 12282159239)) (node (lf 4362543129) (lf 92367030419496) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269653364932) (lf 882806688410271800) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846119099) (lf 765693307761541140) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 783705508053106704) (lf 7674755369545411149892) (lf 1319067)) (node (lf 1581247) (lf 927843783054819386) (lf 1581247) (lf 1581247)) (node (lf 68725718605853) (lf 81367081844744) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178761) (lf 765703198936973348) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 1099005860212703268) (lf 13221666949)) (node (lf 127555698237606) (lf 954868679756480536) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053962173196812426) (lf 105013292728328) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789388457) (lf 891820483057057800) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361882121) (lf 89619861962768) (lf 1044949469739221040) (lf 44531361882121)) (node (lf 3422855189) (lf 954848888547278876) (lf 3422855189) (lf 3422855189)) (node (lf 1728595) (lf 1044916484390510612) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 7674674273965792755724) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550643867) (lf 131952334995552) (lf 8117450199120411656248) (lf 12550643867)) (node (lf 1531963) (lf 1134999473396580392) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 945864779774967878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 7453286327881157722132) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4362346525) (lf 864770299735310352) (lf 1098986069003436100) (lf 4362346525)) (node (lf 565315) (lf 927847081589702720) (lf 565315) (lf 565315)) (node (lf 138553297944788) (lf 101158828146696) (lf 138553297944788) (lf 138553297944788)) (node (lf 3473693) (lf 936842186350477348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751668233) (lf 3473761) (lf 9002893904764476096550) (lf 2751668233)) (node (lf 1392780) (lf 1135020364117164056) (lf 1392780) (lf 1392780)) (node (lf 59929625468997) (lf 120952655151112) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 990906273405468680) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 13087014936) (lf 828760195219259442) (lf 5570207763)) (node (lf 11363716799950965997588) (lf 1080949679992864796) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8929206034056095482002) (lf 127556167467044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 134706416615636) (lf 909804097791148044) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 85837127663781805736280076) (lf 1080943082922508304) (lf 990893080339775544) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 95665565302830) (lf 138001260044443) (lf 138001260044443)) (node (lf 991329) (lf 990906280049344592) (lf 991329) (lf 991329)) (node (lf 2056439) (lf 7305757411287486660628) (lf 2056439) (lf 2056439))) (node (node (lf 1368227) (lf 963849493148254224) (lf 9003002014245277368400) (lf 1368227)) (node (lf 1026937276495052932) (lf 1080969471202164800) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 106994141370981130044981282) (lf 990883183660941320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 882803388063301668) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42333143932939) (lf 3408241) (lf 936846584397054000) (lf 42333143932939)) (node (lf 35737416622121) (lf 1135039055815114776) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 882810539720867852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 7453151215494289850380) (lf 16175194287) (lf 16175194287))) (node (node (lf 5704491029) (lf 963865988708352046) (lf 8117459203021131530290) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 819747499211669544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704818709) (lf 12818677808) (lf 5704818709) (lf 5704818709)) (node (lf 8121131065) (lf 846758097832935444) (lf 8121131065) (lf 8121131065))) (node (node (lf 121508719730829) (lf 7084306408210998558736) (lf 909830486070214716) (lf 121508719730829)) (node (lf 8389107741) (lf 864791192066850870) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139035) (lf 134153237332076) (lf 138003542139035) (lf 138003542139035)) (node (lf 8657969249) (lf 8117477200926966628372) (lf 8657969249) (lf 8657969249))) (node (node (lf 100617059360903) (lf 85769960259608) (lf 100617059360903) (lf 100617059360903)) (node (lf 581701) (lf 119854821228620) (lf 581701) (lf 581701)) (node (lf 7852597349) (lf 115454224236552) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 1098979471933243428) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 1044938474622779428) (lf 90119)) (node (lf 8486322021408760414342) (lf 864783491727163416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436399625) (lf 131949449314380) (lf 5436399625) (lf 5436399625)) (node (lf 7315693605) (lf 828760191729549320) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3277173) (lf 846777889042399280) (lf 86321394720907)) (node (lf 62125695688721) (lf 756690504405811228) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712209) (lf 936825694683004940) (lf 1712209) (lf 1712209)) (node (lf 16040714415) (lf 747674506507878412) (lf 16040714415) (lf 16040714415))) (node (node (lf 954848892909928580) (lf 1135002774548742190) (lf 8117477217419641045042) (lf 954848892909928580)) (node (lf 4362543159) (lf 864783492532666408) (lf 4362543159) (lf 4362543159)) (node (lf 64327135043605) (lf 882810542271004722) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 1044916484390027284) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414155484147122316) (lf 8855193839290336739344) (lf 8560280145480326545468) (lf 8117414155484147122316)) (node (lf 16980091067) (lf 954863183003811894) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 801717702841434120) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952513) (lf 8560226080294565445652) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 111057922768932) (lf 1409359877)) (node (lf 31338833158153) (lf 1135002771930857496) (lf 31338833158153) (lf 31338833158153)) (node (lf 99740291233317385855918146) (lf 1135024762163822678) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911047) (lf 1044936275599491080) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892722831) (lf 3383707) (lf 1044942872669356080) (lf 13892722831)) (node (lf 1089973376620322978) (lf 837755297698627612) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7584096337) (lf 882810540257738772) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 990868890009862156) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3825410069) (lf 113260637044812) (lf 7231970454783723536440) (lf 3825410069)) (node (lf 35737953443865) (lf 9298113868637915480104) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269653250196) (lf 1044938474623066172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 114852675792889672658288700) (lf 882786895388868628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 819734305072136208) (lf 8117504248913009967172) (lf 1269911)) (node (lf 96718788228421268288241712) (lf 954865382027067450) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332555702301) (lf 891794094777597960) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293453) (lf 891803990382395428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 882796790993518630) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 105561169854488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 12818186248) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582760) (lf 1044942872669356040) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 82209907429036952849072136) (lf 89619862126608) (lf 120953527566384) (lf 82209907429036952849072136)) (node (lf 7852236857) (lf 927827291588378652) (lf 7852236857) (lf 7852236857)) (node (lf 120410953392339) (lf 12818186276) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 7305793435686459179020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111115) (lf 756683904919994384) (lf 9002902921859335503928) (lf 14698111115)) (node (lf 94902964506261946789871642) (lf 837765196256067630) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120967255) (lf 936859779543466058) (lf 8120967255) (lf 8120967255)) (node (lf 1056863) (lf 6936804515414115024916) (lf 1056863) (lf 1056863))) (node (node (lf 4362346513) (lf 79171280273424) (lf 9003056051943247773766) (lf 4362346513)) (node (lf 1630403) (lf 927847082797678656) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 114354578292744) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 107756703318052) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033517067) (lf 3228003) (lf 936842186350526506) (lf 5033517067)) (node (lf 26941189349391) (lf 117654187327512) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 134148203733000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429734148749317144652) (lf 1044956066809085960) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14161191059) (lf 783715955829489692) (lf 8560136024794692288562) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1134992876326813724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933397) (lf 134148203995172) (lf 5704933397) (lf 5704933397)) (node (lf 7986896951) (lf 8560280119092047478796) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386186381) (lf 6715317483540607893520) (lf 7305793462074738245692) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 963865984212058158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 990907373118521426) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 9002857866071852417044) (lf 1958111) (lf 1958111))) (node (node (lf 30239724216359) (lf 1134986279256850448) (lf 1044956067077619804) (lf 30239724216359)) (node (lf 56630151012359) (lf 1135012667536113728) (lf 56630151012359) (lf 56630151012359)) (node (lf 1876131) (lf 882798990016725000) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 1044932977064558628) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 909834881834975268) (lf 1138821)) (node (lf 31338833174565) (lf 92367030124568) (lf 31338833174565) (lf 31338833174565)) (node (lf 663621) (lf 981897974907617358) (lf 663621) (lf 663621)) (node (lf 16443580645) (lf 936846584397053960) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731940485) (lf 3424633) (lf 1044936275599491120) (lf 9731940485)) (node (lf 62126769446929) (lf 9297915703657241051164) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510223439) (lf 1044940126306500620) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695761) (lf 846753699786424332) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116558702747780) (lf 1080963977066709046) (lf 8117504239017405317170) (lf 116558702747780)) (node (lf 35737953558569) (lf 864783495485456424) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319301) (lf 909832140035276850) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599019) (lf 6567788569145960087572) (lf 16980599019) (lf 16980599019))) (node (node (lf 270351) (lf 6862972500923845558288) (lf 9003056046445689634876) (lf 270351)) (node (lf 139101174472861) (lf 100063611977782) (lf 139101174472861) (lf 139101174472861)) (node (lf 1810525) (lf 909804095508938760) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 9002956945263654748180) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 114356457701412) (lf 2483134469)) (node (lf 57728186064937) (lf 864793387331960856) (lf 57728186064937) (lf 57728186064937)) (node (lf 99740291233317385788735498) (lf 1135026961187078234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 891816085010481160) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706439) (lf 89619861536784) (lf 990900775847247920) (lf 13892706439)) (node (lf 4094107699) (lf 9297996768450533867548) (lf 4094107699) (lf 4094107699)) (node (lf 132505178595473) (lf 909808494965243924) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 8117369110137863028748) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946378259) (lf 981897979403911246) (lf 8560136028093227171896) (lf 1946378259)) (node (lf 106115288719529) (lf 981877084186689576) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 936856481008582724) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 1044916484390125588) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 837748701971038224) (lf 8117513256112264724548) (lf 1237135)) (node (lf 106115557171361) (lf 981886979791339578) (lf 106115557171361) (lf 106115557171361)) (node (lf 68725718556701) (lf 1044916484389896200) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522833) (lf 1044926379994693668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 1098969576328527910) (lf 13355901063)) (node (lf 12550758539) (lf 117653516156952) (lf 12550758539) (lf 12550758539)) (node (lf 59928551710733) (lf 107758515421192) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255283307) (lf 1044943972181000200) (lf 8255283307) (lf 8255283307))) (node (node (lf 114358941237388) (lf 107212048367632) (lf 134148204101680) (lf 114358941237388)) (node (lf 4093943829) (lf 954848890963263516) (lf 4093943829) (lf 4093943829)) (node (lf 120410819158163) (lf 107758515421220) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389566549) (lf 8560172032700990390284) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537050976269) (lf 864770297587499024) (lf 9002920936257845018680) (lf 33537050976269)) (node (lf 103916399648939) (lf 864786792409727022) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120885273) (lf 1044946177043005514) (lf 8120885273) (lf 8120885273)) (node (lf 974959) (lf 7674674278363839266836) (lf 974959) (lf 974959))) (node (node (lf 12953329821) (lf 927820694518611984) (lf 8560280153176907939914) (lf 12953329821)) (node (lf 5704884293) (lf 954868682172563520) (lf 5704884293) (lf 5704884293)) (node (lf 1827035) (lf 7248052232) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 115454224236580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624254603) (lf 3211625) (lf 9002812842170206535722) (lf 13624254603)) (node (lf 131403384971431) (lf 119853210615832) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 666609717040283660) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1099005860212703240) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 92369916264488) (lf 7674728338052042227762) (lf 14161240211)) (node (lf 101717107957911) (lf 7895990182247599030312) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135158341) (lf 936842187357421610) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 9003056020057410568204) (lf 16577880247) (lf 16577880247))) (node (node (lf 103914654638229) (lf 7895909104260166680592) (lf 8560172059089269456956) (lf 103914654638229)) (node (lf 68723839311931) (lf 1080959575597514798) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626072694859) (lf 1044956072647655516) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658067577) (lf 7748515297854340235284) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811084653856798556166) (lf 756690501989793816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151111) (lf 1135020364117164108) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 97859890708488) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 882806686598234148) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 107759387836452) (lf 1204359)) (node (lf 26940786663433) (lf 864786790262095896) (lf 26940786663433) (lf 26940786663433)) (node (lf 565257) (lf 1080977168320561230) (lf 565257) (lf 565257)) (node (lf 1892455) (lf 97863783038984) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3219847) (lf 1044938474622779440) (lf 1171471)) (node (lf 11216124835161333628944) (lf 783712103512260636) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750412305) (lf 1098983321835044876) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184976) (lf 990868890009763852) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5838921751) (lf 102265520914490) (lf 8560235103986494619698) (lf 5838921751)) (node (lf 66524279136297) (lf 981877083783921704) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510330671253) (lf 105015306715186) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 9002758786880050085908) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 7895990169053459496976) (lf 8560181070686570725444) (lf 778263)) (node (lf 516155) (lf 864793388137316410) (lf 516155) (lf 516155)) (node (lf 68725718605909) (lf 81366276538376) (lf 68725718605909) (lf 68725718605909)) (node (lf 3318163) (lf 1044916484659019796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 120953527566372) (lf 4630814725)) (node (lf 12349415590) (lf 102262634922008) (lf 12349415590) (lf 12349415590)) (node (lf 1053962173398212802) (lf 1135039055815180400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121032745) (lf 1044938474622779400) (lf 8121032745) (lf 8121032745))) (node (node (lf 26939175854093) (lf 819744752043212816) (lf 111057922768944) (lf 26939175854093)) (node (lf 4094058533) (lf 8855301932278463594524) (lf 4094058533) (lf 4094058533)) (node (lf 131955422773392) (lf 990896931314827284) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 6936804511016068513804) (lf 16846332147) (lf 16846332147))) (node (node (lf 6107389979) (lf 117658683703382) (lf 7453367412465659838520) (lf 6107389979)) (node (lf 12416630952) (lf 1134999473396383784) (lf 12416630952) (lf 12416630952)) (node (lf 999917328870719638) (lf 107759388057668) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224522429) (lf 6936777493816350752788) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 864770298393133072) (lf 9003002007648207601732) (lf 1318945)) (node (lf 9445602264933595545760) (lf 1135009369001033786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 121510733455517) (lf 93461307228168) (lf 121510733455517) (lf 121510733455517)) (node (lf 3375389) (lf 828755793682972708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 9002857875967457067046) (lf 22541666230281)) (node (lf 12684976269) (lf 138546787221528) (lf 12684976269) (lf 12684976269)) (node (lf 59929625501773) (lf 111057050353672) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943819) (lf 1044946171204288520) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 105564055535640) (lf 7674674294856513683506) (lf 1204243)) (node (lf 11363464596172407341076) (lf 981870487116922908) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 133605092909203) (lf 114355585286180) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980628) (lf 7674755338759085572108) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85835946946058649289785356) (lf 963849490866044944) (lf 9002947957855609290808) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 927837185985052718) (lf 138001394393259) (lf 138001394393259)) (node (lf 991317) (lf 1098989372571549770) (lf 991317) (lf 991317)) (node (lf 2105591) (lf 828743702544842772) (lf 2105591) (lf 2105591))) (node (node (lf 319523) (lf 954842293893496848) (lf 1098989367538319434) (lf 319523)) (node (lf 116561454579844) (lf 981890278326222912) (lf 116561454579844) (lf 116561454579844)) (node (lf 106390194929471084095471648) (lf 846767993437601800) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162407) (lf 134148203610148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13624369291) (lf 3309933) (lf 828760191729549360) (lf 13624369291)) (node (lf 1071961176664260750) (lf 8053850136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 113813078204559) (lf 860285394758287372) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946329107) (lf 837765199141748782) (lf 882803390747803698) (lf 1946329107)) (node (lf 100617327796375) (lf 9297942731852075089960) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852499029) (lf 105015306240048) (lf 7852499029) (lf 7852499029)) (node (lf 1112522164304265398) (lf 81367081975828) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 103914386137229) (lf 9297861653864642740240) (lf 7674755365147364638780) (lf 103914386137229)) (node (lf 4362575901) (lf 9298239972726016966702) (lf 4362575901) (lf 4362575901)) (node (lf 121510733439131) (lf 127550597431391) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 9002893894868871446548) (lf 8658034801) (lf 8658034801))) (node (node (lf 127005338443943) (lf 981870486713761816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 117654187327564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 108856349163528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 990893079265738788) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335443) (lf 3227973) (lf 108858899480612) (lf 1335443)) (node (lf 57727112241161) (lf 963865983540641816) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047094281) (lf 1135023662652194900) (lf 7047094281) (lf 7047094281)) (node (lf 16040927463) (lf 891813885987192840) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301985295) (lf 3441021) (lf 909834881834975280) (lf 5301985295)) (node (lf 102816619585683) (lf 819740900531290140) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448785) (lf 105013292957716) (lf 5436448785) (lf 5436448785)) (node (lf 141303419314385) (lf 9002758782482003574796) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429642887) (lf 105564055797824) (lf 9003001997752602951730) (lf 14429642887)) (node (lf 8120705081) (lf 1134999473396219944) (lf 8120705081) (lf 8120705081)) (node (lf 990909030104334484) (lf 1044940129259290680) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 9297942718657935556624) (lf 8117477227315245695044) (lf 1319063)) (node (lf 1564859) (lf 102261024456762) (lf 1564859) (lf 1564859)) (node (lf 53332555767885) (lf 801722100888010760) (lf 53332555767885) (lf 53332555767885)) (node (lf 3211529) (lf 91262686642212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 107762072780933) (lf 3227987) (lf 134148204101668) (lf 107762072780933)) (node (lf 15570763945) (lf 963875879145439256) (lf 15570763945) (lf 15570763945)) (node (lf 44535388921925) (lf 81370235961352) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957033582820) (lf 909834881834975240) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44533509398541) (lf 927831143100301328) (lf 114356457701424) (lf 44533509398541)) (node (lf 7852154917) (lf 981870486714155036) (lf 7852154917) (lf 7852154917)) (node (lf 102158438020456222141603906) (lf 105013293449236) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 8117396131735627300876) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698127515) (lf 10939727968) (lf 8560172056890246201400) (lf 14698127515)) (node (lf 33539064487979) (lf 7084369475098456277038) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510272597) (lf 990900776048754758) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513900345000124) (lf 7674647256766074994708) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509830173) (lf 8855301925681393827856) (lf 8117504250012521594950) (lf 6509830173)) (node (lf 581699) (lf 105559559340096) (lf 581699) (lf 581699)) (node (lf 121510666338460) (lf 103358119837704) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490077) (lf 1098971775351734308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3490145) (lf 8560226090190170095654) (lf 79790579942186610048679940)) (node (lf 12617859212) (lf 116554675683352) (lf 12617859212) (lf 12617859212)) (node (lf 51132458639373) (lf 127556167467016) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 1044949469739221000) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 131952334995480) (lf 9002839868166017318962) (lf 5570453523)) (node (lf 1499191) (lf 85769960816668) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 127550328922148) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 9002920912068589207564) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 85837127663780156267462668) (lf 79172890460176) (lf 9003002001051137835064) (lf 85837127663780156267462668)) (node (lf 7010609527555859234970) (lf 927837187193028654) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794649) (lf 990906273606893648) (lf 794649) (lf 794649)) (node (lf 2056431) (lf 7453331363877431509012) (lf 2056431) (lf 2056431))) (node (node (lf 1400995) (lf 981863890047156240) (lf 9003056057440805912656) (lf 1400995)) (node (lf 1630279) (lf 105561170116672) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1044926379994693640) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 891810587452260388) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42333143965709) (lf 3457393) (lf 945853783786012720) (lf 42333143965709)) (node (lf 26941189333009) (lf 138546787581976) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 882782499154460684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 7748299120674179547148) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980732527781374738436) (lf 981880387217866798) (lf 8560181060790966075442) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 9297978760649094119464) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852433429) (lf 134153237332016) (lf 7852433429) (lf 7852433429)) (node (lf 8658034793) (lf 882786895388770324) (lf 8658034793) (lf 8658034793))) (node (node (lf 6936696433977169445004) (lf 756683907336044560) (lf 8117504244514963456060) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 100062001201206) (lf 12953559227) (lf 12953559227)) (node (lf 138003407855819) (lf 134148204101727) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969217) (lf 8560199058696801173524) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005875364007) (lf 1134992876326060056) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047012421) (lf 1135026961187029068) (lf 7047012421) (lf 7047012421)) (node (lf 7047258181) (lf 120952453464072) (lf 7047258181) (lf 7047258181)) (node (lf 3506487) (lf 882808885621522468) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 103361341259812) (lf 155659)) (node (lf 8486322024707295297670) (lf 92364077334552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860231) (lf 138546787582028) (lf 860231) (lf 860231)) (node (lf 7852564549) (lf 882803388063301640) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731940491) (lf 3252619) (lf 882806686598234160) (lf 9731940491)) (node (lf 35737416572945) (lf 756690505747988508) (lf 35737416572945) (lf 35737416572945)) (node (lf 5436465229) (lf 945832893937762316) (lf 5436465229) (lf 5436465229)) (node (lf 8855513644349823500462) (lf 765688905285795852) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116558702747794) (lf 864791194952532022) (lf 8560199075189475590194) (lf 116558702747794)) (node (lf 3825655849) (lf 7896071247040891846696) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785989) (lf 882803389875388466) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 81371108507668) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615890572) (lf 756683910288834576) (lf 990895279363031100) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 963870382258569270) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956933029675162) (lf 828739301008310280) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304157569216) (lf 9002947938064399990804) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 945870276460675108) (lf 2483101701)) (node (lf 57728185999397) (lf 864791188308672536) (lf 57728185999397) (lf 57728185999397)) (node (lf 99739700883462732043010058) (lf 1080981566367072342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911015) (lf 101162317971464) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3408255) (lf 107759387836464) (lf 11745222795)) (node (lf 1089971177395601554) (lf 837755299040804892) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223377) (lf 882786897200971796) (lf 6510223377) (lf 6510223377)) (node (lf 140753663492304) (lf 76973062094860) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 3825410057) (lf 116553870311459) (lf 7453331383668640809016) (lf 3825410057)) (node (lf 66524816023593) (lf 963862685677174824) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761367) (lf 891820491177246788) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 891794094777827348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 7084387473004291375120) (lf 8560226106682844512324) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 954865383637680186) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725987057693) (lf 909808493555515400) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326221) (lf 909818389160312868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 936839987327270950) (lf 11208351879)) (node (lf 12550791339) (lf 1135012667535654936) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 105015306240008) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033566376) (lf 107759387836424) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 114908697059469) (lf 79171280199696) (lf 1098999263142838320) (lf 114908697059469)) (node (lf 3825508373) (lf 8855364982673246896156) (lf 3825508373) (lf 3825508373)) (node (lf 133605092925651) (lf 105015708942372) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 7453367388276404027404) (lf 2007157) (lf 2007157))) (node (node (lf 14698373275) (lf 783705503086870544) (lf 7674755362948341383224) (lf 14698373275)) (node (lf 94905178124558541550665770) (lf 864786791067549742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510272537) (lf 945866978798223434) (lf 6510272537) (lf 6510272537)) (node (lf 1007735) (lf 7231952420594004721684) (lf 1007735) (lf 1007735))) (node (node (lf 6509830161) (lf 1080943082922934288) (lf 8117504252211544850506) (lf 6509830161)) (node (lf 1663171) (lf 927847084408291392) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 115454224138248) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 108856349163556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 990885382684278826) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1080981565829988376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929432590) (lf 134153237331976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408012) (lf 120953527566344) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 9002857882564526833714) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 6862972514117985091624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 860288695038050342) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 990868891083964428) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506572230797) (lf 6862891436130552741904) (lf 7453367414664683094076) (lf 121506572230797)) (node (lf 1548349) (lf 8855401021365870575662) (lf 1548349) (lf 1548349)) (node (lf 51133398278219) (lf 1044950569250971730) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 7305793440084505690132) (lf 1958079) (lf 1958079))) (node (node (lf 56628003282983) (lf 1080943083460100112) (lf 9003056064037875679324) (lf 56628003282983)) (node (lf 56630687883271) (lf 113256140750924) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925351) (lf 909820588183601160) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 97863783039012) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 936856480001851428) (lf 1204357)) (node (lf 22542605918217) (lf 1134999473395925016) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094341) (lf 1080977167783559246) (lf 7047094341) (lf 7047094341)) (node (lf 15638241477) (lf 945853783786012680) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537279629) (lf 3449251) (lf 101162317971504) (lf 10537279629)) (node (lf 11215908654132681310224) (lf 6715398554930970476572) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7583965263) (lf 1044912086343999500) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695729) (lf 882782497342259212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1237015) (lf 100066497855542) (lf 8560226096787239862322) (lf 1237015)) (node (lf 35737953558553) (lf 9298023796645367906344) (lf 35737953558553) (lf 35737953558553)) (node (lf 117112149942421) (lf 936846585403932722) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599003) (lf 6789149498030877360148) (lf 16980599003) (lf 16980599003))) (node (node (lf 778273) (lf 7084333429808762830864) (lf 1098981670956924988) (lf 778273)) (node (lf 16980091037) (lf 1135007169977778230) (lf 16980091037) (lf 16980091037)) (node (lf 53332555817037) (lf 1044912086343319560) (lf 53332555817037) (lf 53332555817037)) (node (lf 3219847) (lf 8560280123490093989908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 1098992666072973348) (lf 4630618117)) (node (lf 57727649128457) (lf 102259682131992) (lf 57727649128457) (lf 57727649128457)) (node (lf 129207314800843) (lf 131949449314400) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 909830483788398600) (lf 1908841) (lf 1908841))) (node (node (lf 13892968591) (lf 107212047581200) (lf 1044943972181000240) (lf 13892968591)) (node (lf 3825623077) (lf 864776895462899740) (lf 3825623077) (lf 3825623077)) (node (lf 16107839694) (lf 936830092729516052) (lf 16107839694) (lf 16107839694)) (node (lf 7986896979) (lf 8560090967907697573900) (lf 7986896979) (lf 7986896979))) (node (node (lf 3959660571) (lf 113260637192270) (lf 846777892263657528) (lf 3959660571)) (node (lf 105565532897448) (lf 9298140890235679752232) (lf 105565532897448) (lf 105565532897448)) (node (lf 118211661586583) (lf 945863680263340100) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067049149) (lf 81371108605972) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564823) (lf 8855274904083629555728) (lf 9002956971651933814852) (lf 1564823)) (node (lf 141300197728441) (lf 981886981401952314) (lf 141300197728441) (lf 141300197728441)) (node (lf 68725718491165) (lf 81371108376584) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293461) (lf 91266713174052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 7231925408891845099558) (lf 13356032135)) (node (lf 15772115115) (lf 6443073560) (lf 15772115115) (lf 15772115115)) (node (lf 51132727140421) (lf 108864469516296) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742795) (lf 108858899480584) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233932) (lf 1134996725959720976) (lf 6936804531906789441586) (lf 936836693155233932)) (node (lf 7852236837) (lf 9298113862040845713436) (lf 7852236837) (lf 7852236837)) (node (lf 133604958691475) (lf 108864469516324) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 882782500026875916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51129237020685) (lf 79169937670160) (lf 8117504242315940200504) (lf 51129237020685)) (node (lf 103916399648923) (lf 8855301942174068244526) (lf 103916399648923) (lf 103916399648923)) (node (lf 794709) (lf 1044946171204460618) (lf 794709) (lf 794709)) (node (lf 909407) (lf 7748461254658811691028) (lf 909407) (lf 909407))) (node (node (lf 12953329809) (lf 927820696129224720) (lf 990902975944425546) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 963875879816708160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827031) (lf 134148203511816) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 120952453464100) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476787339) (lf 3178861) (lf 8560172049193664806954) (lf 11476787339)) (node (lf 131403384938639) (lf 119854821228568) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 105012755988492) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 134148204101640) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 1080956280485314600) (lf 7748515314347014651954) (lf 14161436819)) (node (lf 135802102669491) (lf 783718700582027304) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 990896932791222314) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1098955282677858316) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638221) (lf 702640713149677584) (lf 882808888305942588) (lf 103914654638221)) (node (lf 4094124061) (lf 95665565466670) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 1044956066809110620) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 8117450179329202356244) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811120682653817520134) (lf 783712100156669976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575865442498) (lf 116554675683404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990891) (lf 101158828245000) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 891813885987192868) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1098986069003108388) (lf 1335431)) (node (lf 57727649128487) (lf 95662612267032) (lf 57727649128487) (lf 57727649128487)) (node (lf 7046995977) (lf 1135020364117508174) (lf 7046995977) (lf 7046995977)) (node (lf 7047274567) (lf 1098976173398310920) (lf 7047274567) (lf 7047274567))) (node (node (lf 3154255887) (lf 3375485) (lf 103361341259824) (lf 3154255887)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 1098955282677751820) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991998988336) (lf 1044912086343516172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282159251) (lf 1080966176089964602) (lf 9002956961756329164850) (lf 12282159251)) (node (lf 66524279136281) (lf 92365419806760) (lf 66524279136281) (lf 66524279136281)) (node (lf 134705007206549) (lf 1098983324385181746) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 6567806583544469602324) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 783705506442493968) (lf 891820485607211076) (lf 778255)) (node (lf 516151) (lf 864793389479493690) (lf 516151) (lf 516151)) (node (lf 68725718605901) (lf 747678904554258440) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 1098999263142838308) (lf 10000375941)) (node (lf 127555698237606) (lf 105558217064472) (lf 127555698237606) (lf 127555698237606)) (node (lf 981897982089117834) (lf 105012755791880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751488355205487820840) (lf 103361341259784) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 26939175854089) (lf 837759150552727568) (lf 945870276460675120) (lf 26939175854089)) (node (lf 4094058517) (lf 864776898415689756) (lf 4094058517) (lf 4094058517)) (node (lf 131955422773392) (lf 990873288258060308) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 7231952416195958210572) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537361555) (lf 1080981569252753494) (lf 7674728341350577111096) (lf 10537361555)) (node (lf 105565532897448) (lf 1080956277599633448) (lf 105565532897448) (lf 105565532897448)) (node (lf 1108007568553951382) (lf 1098986074036666436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664395965) (lf 7231925398996240449556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 7822284257551779889168) (lf 1044942872938086468) (lf 2214830105)) (node (lf 1153027620231151776) (lf 1080966173204283450) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 139103053766813) (lf 3221520392) (lf 139103053766813) (lf 139103053766813)) (node (lf 3391773) (lf 891806189405683748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677860873) (lf 3408225) (lf 7674728331454972461094) (lf 1677860873)) (node (lf 12617859212) (lf 113256140750872) (lf 12617859212) (lf 12617859212)) (node (lf 51132727140365) (lf 114355585286152) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 111057922768904) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 117658683621400) (lf 8117396152626348228658) (lf 1543675923)) (node (lf 11363716799950966112292) (lf 981870488727535644) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 8929188018558074372242) (lf 115461539381284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138554908754148) (lf 8117477196528920117260) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85837127537679366701088780) (lf 981863889643962384) (lf 9002956965054864048184) (lf 85837127537679366701088780)) (node (lf 102816351084699) (lf 95663954690094) (lf 102816351084699) (lf 102816351084699)) (node (lf 696345) (lf 1098989367538212938) (lf 696345) (lf 696345)) (node (lf 2105583) (lf 9002839851673342902292) (lf 2105583) (lf 2105583))) (node (node (lf 352291) (lf 963849491537641488) (lf 8560280156475442823248) (lf 352291)) (node (lf 125357547602052) (lf 8855419045659984740416) (lf 125357547602052) (lf 125357547602052)) (node (lf 876645) (lf 882796790993436680) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 828760191729549348) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624500363) (lf 3342701) (lf 846774590507466800) (lf 13624500363)) (node (lf 1071961176664227982) (lf 138546787385368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 860288693293219852) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 6936642381429482881036) (lf 16175194343) (lf 16175194343))) (node (node (lf 1946361877) (lf 864786796906020910) (lf 9002893911361545863218) (lf 1946361877)) (node (lf 135801968418983) (lf 7084369471799921393704) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820693) (lf 105015708942384) (lf 6241820693) (lf 6241820693)) (node (lf 8121147497) (lf 801722100888141844) (lf 8121147497) (lf 8121147497))) (node (node (lf 121506572181645) (lf 6420223621556246741008) (lf 8117477222917199183932) (lf 121506572181645)) (node (lf 8389140541) (lf 1135002771931463726) (lf 8389140541) (lf 8389140541)) (node (lf 138003542139083) (lf 1099005865245966440) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034785) (lf 8560181044298291658772) (lf 8658034785) (lf 8658034785))) (node (node (lf 100616656707719) (lf 85768349646872) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 117655797940300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 111055640854536) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1044936275599491108) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 1098987168514752548) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 95663954444312) (lf 31339370061861) (lf 31339370061861)) (node (lf 860169) (lf 1135023662652391508) (lf 860169) (lf 860169)) (node (lf 16577798375) (lf 909828284765110280) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3506557) (lf 936856480001851440) (lf 9731956875)) (node (lf 133603213631667) (lf 8855256896282189807644) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192781) (lf 860285395295158292) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804368) (lf 882782497342357516) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429905047) (lf 1080969474624847936) (lf 1044932977333436466) (lf 14429905047)) (node (lf 3825541145) (lf 927833888658145320) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269653364884) (lf 1098983324787834936) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 801722100888240148) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 7084369458605781860368) (lf 8560199085085080240196) (lf 1319055)) (node (lf 1564855) (lf 1080966172667117626) (lf 1564855) (lf 1564855)) (node (lf 68725987057749) (lf 828743699054886920) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227913) (lf 828753594659684388) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 801731996492890150) (lf 1543577607)) (node (lf 1400875) (lf 981890277923356696) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 12818087944) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080992019110461608) (lf 936856480001851400) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44533509398537) (lf 954852740864573456) (lf 1098992666072973360) (lf 44533509398537)) (node (lf 7852154901) (lf 85768350040092) (lf 7852154901) (lf 7852154901)) (node (lf 102157552558725185994768402) (lf 81371108990996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 828739304498331660) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627475) (lf 13087211616) (lf 882806689282687032) (lf 12550627475)) (node (lf 32439015923739) (lf 9297978763947629002798) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120885333) (lf 1044943978019749958) (lf 8120885333) (lf 8120885333)) (node (lf 1153060609606779068) (lf 8560090972305744085012) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214797329) (lf 864770301345923088) (lf 8560226107782356140102) (lf 2214797329)) (node (lf 614467) (lf 1080969471202000960) (lf 614467) (lf 614467)) (node (lf 138553297944732) (lf 107756703219720) (lf 138553297944732) (lf 138553297944732)) (node (lf 3522845) (lf 97859890708516) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3514795) (lf 1044926380263669798) (lf 1138699)) (node (lf 1540236) (lf 1080980466318344216) (lf 1540236) (lf 1540236)) (node (lf 59928551661581) (lf 127550328922120) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126030764498567338) (lf 114356457701384) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10134659219) (lf 10939727896) (lf 7231970451485188653106) (lf 10134659219)) (node (lf 30239992635415) (lf 1134992876326617116) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820755) (lf 12818677796) (lf 6241820755) (lf 6241820755)) (node (lf 138554908639444) (lf 8117504218126684389388) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 85837127663781805736230924) (lf 1134986279256260624) (lf 1044936275868319800) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 927837188803641390) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120967193) (lf 1044949469739343952) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 7674692292762348781588) (lf 2056383) (lf 2056383))) (node (node (lf 1466531) (lf 981863891657768976) (lf 1098992666073202768) (lf 1466531)) (node (lf 5839118407) (lf 1135012667535917120) (lf 5839118407) (lf 5839118407)) (node (lf 1925349) (lf 91266713174024) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 909824986230177828) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9887580933094851559428) (lf 3482023) (lf 990889780730806320) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 6420223628153316507676) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125297806) (lf 891789698409218060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943791) (lf 8559955859918876213260) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 95668451147822) (lf 9002902918560800620594) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 7084387486198430908456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 134148203995184) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121032761) (lf 891794094777729044) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117288054694580748428) (lf 7600815242275805528080) (lf 8560226102284798001212) (lf 8117288054694580748428)) (node (lf 106115557187741) (lf 1080963973643862070) (lf 106115557187741) (lf 106115557187741)) (node (lf 120410684874907) (lf 666609712007053320) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657838145) (lf 909808495837659156) (lf 8657838145) (lf 8657838145))) (node (node (lf 6715398561535624495238) (lf 783718697226534936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4765294601) (lf 131948912312396) (lf 4765294601) (lf 4765294601)) (node (lf 7047258149) (lf 127550328537096) (lf 7047258149) (lf 7047258149)) (node (lf 3522871) (lf 891816085010481188) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p30762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a61cf8828a5eb00e4913466783b6199a1ecc03b07b14bce30686d68f67223c3d9427583fe08143138274a5e3039408547c38f860662977c5e90dad1fee44787faa5db011c0d952eb8cf61a82974c24706b94b9e09d817ca5cb07341db52e3808e4b7c10152e18ed209bc0d952df8156029c00f52038286480a96ec4e309fa13e47b652db8742028c91752d983760dac96bc12f02b113c627891ac8f7f20643df435f8e220d7a513c6230c8514fe2ac85510a7e2992500c6770cea17d2446c88f11190c5618a8a27140a0c445004a2786520c5c57b431586560c541938a26a5ab188c31f4edd888a117c76e52d39eea13948d751e19f2646d427791e086271d543ad8738861b0c4c18652d187920f0c29052cf8f021cea860d0a91e6213bc86052cd94a601f44ae4b7b878e19742fa4361873a0d8257dc65100c2176c121886b0fc7202c3f1431386260c941878afa86272c341898b7a861b28ac506830d14894b2e07284d8a59318ac3138768a58f091c1af52c5850a2d4226bc3c901ca135a961c71106c1497e3c0925ea5831e0c1da52bf83b6188c10052bd8bb607bc3cc886a86c70e741b152bb873a1c441b152b98eda1b2439252b78396023c0674277874209da95ac39b039a0ec2959c2730d071a0c33f85f4a563075c03082449daf3b5c9588ecb088a3b9a958ced72562110c76752b188923b5e76d8ed708b63b1a78ccde302463c62957c76f0e494ab61ce86b50d720d92955c44b088e46ca954c02f25454a9e0eb806504894a9636c86b70a394a8e30183ce9043214c41047af90a61eba3d8c80b0f614a862f385e90e393b8e3168ee2a53f03ec0ac529d8f061cfa43dc899113621ea94dc38d25331e0c1db52978ee60e9a94ac5c50ef612ac2ea5293839e0eda3a1c08f01121d0c023801ea523000c3e4528f824e048c7a347ed80ca090a069c8930fd90336069819f0199263e13f8289131d4a3694686090c0a46ea946d0150c02405a945c221042a3e8a944cfc5041e41128efd2892352181c8ef52898c02180c8d542e7872e0b9a943c2eb1dc54a160368436a507173c911801f026e06ca3f2c8a50fc93c2e77a820f1e15055e2e285d502ae4a0642b927f91361eda385c70d0e1617d293ec1cf0146034293dcfcb208e083c6fc420383b6080a90ec06d08713b8e0ed921c9dab42f422290b09d933b548d48ec923353b5676a8447088a3b8a76ad1cb08be3b521dcc39b077149e6306863ea4ef1c3c2db873e9d9311342228ec888ff1744057847ea4eb01b421d52738e26132c2c352718b6e0e3c3a0526fa4de46a422e8ee2a4df116c2308ec89dbf3b7c8ec845f234949b605180cca4d7205442ec85f10b949a60e780d0a4cf0e2c39d5265806e48b400f52638e1204d41a45261873a1c6492fc6750ed149762e6839d0e361da21ebc03b07ad496e36180ef054d49660518187839e032a0c2c1850336061a3cec7cb112a1e7292bc67b0d49495601b8102a4a7038c01b8175020549463c08738a49f175c926c8710f99492e11481e0a4931c8423086688177008c22c80bb0101491e11181e0a48b193c33252438ca21992920c81d10e3221c43848298de6047c17e481b9052224c40d523f8d1212ca91ec607006614141e7523b8d821c6c15452398de6047c29b5237810620a444987a0a46b00e41eb52338cf21a92918c19f033a09dc3b082fea45f19ec13b410d8e1e161a083c10d001e041a335c3c7245d199e311823305e2012c10245d78cd6175c33346a7a45a040a351c6a30eae1a9a917c65d00ee10e2916c0e101be06ca23fc68508fd48461e1846907ae177c21c51f7874209d27dcc5d10d0a120a3a1c16102d602240d980df1f711d063a087530e853ee60ed8093003e05840b591f690db077c90847d98ba211fa3ccc7990fb1209e4298826904b224c414478b8f1620921ecc3c307b11f6e328864f1f71000e44987da8003000c0008651048520fe22490a28f231e4441f478f8f1e21b2915c6691052224c43747d7912a1f5a914c60d0c1e405a1ecc61107b1489e1e1860f07ad0f6628c83d884e30e8413852258052009c0118021244a3a3c416c3c307ad1e563ca882ca44b3a3c3078e968fab224c3ea47df910e1f7a3d4c87f0f51488e08c811d003d488608d8117003d0ede1cd83b6a43f025c14080c4a43b013c102521b86fe07341db43a987260ea236fc0e3054d1b6636f85e10db1486690b921906460c2c5135219a42e2dec1848a44a42f0c74182831b145514f62a985510a7a29a290ac6930d22457a909c45b1cb5484607186b9054d483e0ce81a503052fde5298c010a8e2fda906d20d2296117c89a520d889a111c89f520b833e069c0c1520785d60cca0f0c1d303c147fe0ed85e9053e081a156c2ad23fe481c80482af21cd480e3ac8753049a0d8a156d203058a0ab41608fe8a403480416282c11fa948263ac875302760d82903c2b305923f62902cfc3057a41da8ffd1ff2407480c15c82cf1fad480e7fd82b521b948067e082cf212147fe7f590cf057a44c28fed1fd091f126c252848f17cd47f68fd8bff094e271a8fdc499093a121c4e651f9808e47de02581b2a3eb0a0c146899aa3e700e41ed51f1806e042a8f7c4e109e63e228f6d1ed23de008c0138e70a3df47b46ca802d1afd47b6012802b006236028f5c1c9074d) (ReplayFast.packedGroup 6 0x4e3612491f6a7170e5440087970692043c14b82fca70f07c413982710ec24e1a9c4c1f104ee4e1e0d682fea70b131491c533b86fa4cea951c0af25454e0e3d38822a6a70e749a95381834e03429bfc62907e94df693f815aa58f0724963537b81c6042276aced5213d4de62ef85ef0db54dae126936aa6ef39746e282111bb121264248856a6eb056c9b9c7bd1029030e04c80c2a6e31e0492b533ba67e091c1db819b033e4cea9b7c75d260d4db60fd936b853a007a9b4c78525254ce604780caa577091c95d4139825e4ce209bc1370272007a99cc37326714d9e0e79298a6cb04f40c1536385ea0a9a3d6c63300b21eb29b0c13701fe06029afc7550eb61cfa9aec0af0961226e09d889b267a060407192dea6b7111c85353598dd61da29abc42326ab19cc23253538e2a0d849a8c6bd0ed14d3e0e6934d8f0a0eda133c67304cd4cf609d933ca697196c12953498e320d8a9a3c247260e069c95d534586f21dcc1d45343a4b6162a9a0c5a70ee210a299fc2470ea61d5c1b181a7260d4cf6123933ba60e1d741b153398e0e0d2a99bc58b24b60d8299ac61107b54cce442880ea6630c0c92b8755243207c417f81ad245d4cbe047932d8146032a95bc0a5256d4cae01c83d4a603173c98053298fa6208a993c709084615ba992c24b0cbd4c8e04680cca643488417f531f813a119a98ec71b0b154c6e0468087003d4c662c58589098a170a98ad31504e54c5e255828d258d4c560f89218a6270264233840b0d314c462f082a6a61b0a0404b930ca61f00dc049530d87524bdc061530b81420342984c0a3260f091c8fb530591021a5a450c7270f7f1efc450530381464ada980c6f30ed14bfe3118202a5fb18b41fa52e1837a4b8297dc7610a714be63be83a8a5ef1eac40a52e9814647da971c77f07514b8694a928102b54b4e05192a8a58f1dfc1d4926ba4d610a2960c4511d3d220640b8880a56701f40af52ab8146091c954c67b23ed4a8e34291f6a52f188432150c1a5ba4302945c60f07a51eb606287ad0d314a263c8881ea4df221442b525f843a3f423e3c7e30f8d49263c987c490d3066443447ad8f5a2202923c679090148c633d8272a43f202443051ef81de1b0c15451eb8e4a18043934743806e1d0a76fc3a125c12bee0eb8afa84eb076c13a498f87424aca0abc1bd02ad22ae0ed92e291534b7496948a7a5164a22452c6012491228e9378ede91370e749744899889a4aaa44ac45f2551224e386925e862b0e84963430d862a0c32447c28b131d221e1c9929690ff0eec95147ed8ca61fb242fc7850d49214e0d09230906f17fc92343ab87260eaa133c39904cd09160eb82448487075c121442d877e10b22eac1c5243d10a62e285d485d30e5c17441ef83aa07ba0f6c1d503d907ae0ea81ea868f0efc21442e5872e0b92171c39705c50a6e1ca834684d30e64134424183ae09020ecc1d9053520661c991ea874f0e4c1d343a587260e921e7c3bb079d13061e084c087d30ef41f444bd878212f225fc3c1097d15be2e3856e88cb172c23248179032205a404c81910111ffe40c87fe8fcf20643f347ad90321eb20ccc85f03311ef642f87bc9017217c41b47ab90be1eaa004c80b00111f4e40587d28f4f202c3d3479390a61e4a3d2c8530f492106429884090fb21fc43e483590fe20d23f9c88f0fe5221644d88989093226c42448039136200a3f8c89b0fe1219e45288668f2f22943cb4847914a211a418c8a51061200645288008fef22943fb487990f22212428c87910a1213e443884e9057221c41547eb910e1faa3d1c8870f45211644a88448fd322543f448639126218a3c4c8930f1120e644988388ea322ac3a8486b914e1d42434c8a90ea1219e45187508bb7219c2ed486590ca176a431c8630bb51f1e43585da8f8b21a42ed41998f8e06623e0c7c503311e5e3e0819880131e5c00447938f2600223c6c78d00111e263c480088f6f06f42e285d510ae226c3db812f02b22264383872510aa229440082bf06910d161ca834486930e541a4434b872a0d2a233c5cb08cd109e1df842688570efc2154425877e1092261c3c10985173627d91ee86bf0e741af410d8b9a04328f9c39b25810f0e1e191f296f707745bd52c3873a4b0a965c3c925954a1e3169286a52b071c94a52a78ca64a9a942c3c7250949d61e39274a47b0eec91e523b83be48ea931c39524c548761e3921c87af0f0c1eb5235878648d2939c5cd24e548be1d0922e84e70e841394279874209e2241c5d10905160e2e6858287ab0f0c1ea43db87860f6a1e9c3c307a510de1e38436886b0f1c21a46df83be1b7a23ec5d108f911ee2e8847a8903174424042fb873e0bea17fc39f05fd0c061cf830086cb0e741b2435d873a0d72102c1db040908060ed8200840f076c10342a383be0a8a153c1df054d136e1e484da83ff076c0ff43f5878a0fd229dc5cf0a7514e62e785388a6f173c29b42f9873e0be217ec39f05f9486e1ce921a8557077c15542a583be0a92154c1df0551094e0ee825287ef0f141fb43f3878a0fca1f7c3c507dd0fc61e283f088730f1c21c443b878e10ea26cc3c909b114ce2e785328a6b173c29a43b387360eca1dac39b07690ec61cd83b08b1717342c545878b9a161a2c2c5cd0b0916262e68588a537073494d52398b9e48e292dc1df24b5)) (q (ReplayFast.packedGroup 6 0x20e441083cf08b632d40bd87370b8215942b88cb101ba335a650c60b006a0e7c1cd81e1055e08241988ca09a2348f4680c2bb0c1600d41cf839b1a22116c1e788230fa6078416382090662340291ec39d073605ec671c7370721335e35884c29993520461d8cc91a06328e15d8ca29997111432786689993520461d82cd056a327a661cc990a0a338a61dcc3b290631bca258cd719960e741cf83a107360a8c9d282a501aa006464c85e90d5217bc2f086b904a6338c6618cc9290e0e440bd923d19b21c8466f548799c6335c6658c990e3e48f666f8651247a0eec3e081d510ea1f1433186190d1218f466d523d89de210441084c3247a1594222927519a133266718c9905a23322a42c7d503d9520e61d94830c0e332aa41cc3b073a0e7ca208ce29a6f003c00c809298cf0f3c9208664987734dc6938c3b05a6518420a8c669877105461d545f80320a8a69bcd27052e32941698d369a4f0e741cf93a499cf1f040f18234989f17bc15248a58ca22292625d24d0cc92fde142828d14291f066738bf70f82517c693840918951f06a2f841507f6313a329c6530f8e4a9a03dc07b0f111e3e3fd87c08c6f1e3c31b4b49851a0a145a45481873e0e6ca3dd21928f551fe2f482009a330e7c1cd921906663462a3ec5ef0dad51ee1998cc6a8f308241985477873a0e7c1d09475854a0a8c2f49473802a081a69bc39d073e34dca208d04a8e3094c12c546f80d6094aa36c17b04b151ae0308080a7d311149224d3f8bce081a62ec39d0742311e32e807704a52fde6738c470c1e517c5fb8409083e34fa5fbcc4f080e3172526cbf717ea4fa45265469851a0a145a35467801e0f6aa32c9b513220a0c4e34bf78a4e2fdc2a2854d149d518e2f38438988f339c623882ca8c30e741cf94409a17036c35584c0999f15342af89d69953276c4ae854713c51e763ce81e086232524188894c988f517c1ce839f0742002c007803b040e17a431182ab188e32a466782bb1a15311e6238cb9081630ea91fc463016648fa623c39d073e0aac2048c3f0576311aa2fc39f07425176316804f040d347e68f86ff0df635da68fcd1d0df2347aa2dc435086e179c0098206a8b3183c1eb54578026024aa2ac7c90fa21f3441287a510e20d1c04084970cc9514e03187d10f4a020aa28c4690cd5513e0328653085551360318082878718441e146d58d6e1b521e1c5130785512e1ce839f289303bc36182aaa88f183c1e1544590e2198aa21c5f90d1e1992a20c6b9054950fe0308082a87b0064084543b8ca24ac23d1c7a30f9950e630686daa86f05dc8f854358f961e3c3e688710bfe1a3c33285d90c6d50ce1cd9431873e0ccaa17c62107e950b635880dd098150ae1cf839b243150a6288942781ca0422673c39f07360ccc90c8ce6a84b1c7c0a58390a8471adc9655421873e0e6c1975247895a491aa0fc377110d50761ca870710cd4ca699481e0a83707740ed8272a6a31b049a847278e0e1c9aa0ccf4d22aa0b4c7f9538d803e4b7c9c6541780fa06e40ad54158c2248d2a09c6d10da61a0a0fad1f704ee092c0fa85f4a82319c425482850d31503e0d2858aa6ab02749aa540d8eaa1d8435053a18b221c143b881bd26820dec9d0540b828e1c6c2c35409813e028400f5407825e1c1c1a454058de20c02a01c389076d030e0e38495018550062d3815aa7ff16bc45053fda19239ac1109038a7f708947e8526fa4de1ca2450c37311414fe629c8c26a7ef4fdc9fc8ff7044242329fcc22f04523f029fbcdef1c4a088c6dd53f5a44614e23ddc87d0f75499603581dd24c90d2e0de834a85d31b8c17453f3a7de29d49f8c54914c94fbe2a5856118454fb62ad854f14c14fae2ae855b13f529a62ae8a68a39f047c29d49fd8b2227f2534c55b0a8629a28ceced71132467422f91cea7d3157c5fb40e981da03a40d94ad98b4616942c78ad8a7cf131429953e5a7ca168c2d389f2a7cb29542d289fca7c7120c25753e1898a1482567c5a30b4a167456753df83820ddc3b993dd86360e9a9edd3db13c612244e753db8942122c60853d9873a04ec0d953d782760d8a9eac7530d494f4e4df8495178d4f464f58495182d4d8e8ff9362a78b4f1461753cf8d0a02bc2405395822a4e529e6c16d24594f2e9d282aca793200c40752e383924b8a9e3c499094e27229e2cc05091230529e0d3c113c6279c24f89c8a78704ec96153c1a78212842558c04a78330bc2518c00a5771ae436d434b825e1c242c9834b271e056a322c6450bba191a3dac13b2575066608a86e903321ff41734797815607ec13b4129898a14da05ac12f072a06e43cb8155016a02e43e087b302511e5e3dc87b50f661e5c05b8128a75b4eb40a082a2a77f01040f753978d0a4e5a9dec271035a0c029d6d25b275a0a929ddc159032204a29dcc0f7036e05629dbc1bd093e4d029dac7050e4d4ece9c78158a7630af470153afa75e2b742d78c00a75f169c2d18ac0a75b1b042c353ab88ca4ea641a885aa4c70a6493153a785320d229cfc115273d4e9607182a2a747047c29c53a1a4de1c929cfc5c9072a1ba414c82e70ffe1d429cec099012e2d7a9cdd26f08514e6696f8276a72f02bc13b53958dd20b9a9c9c01502054e2619683b90eaa1d5c9c453918f7e056a9c7c7bd100d228609787071142056a3dbc5a70f6d) (ReplayFast.packedGroup 6 0x130429383e71fdd15b67da842b057e0b4c2b68dcc8c8f13740058647098115b62b682d10bde003c1698db51b721e346de456d80c2075c01086010bde192435584dd001e002c1698db90d5215b23d0c86b0d5f200c1a446418016003c010803b0176137432046478a4e14a432346a98bce19241e087e10fbe21043c988650982149c1f386468c831904332c665057a0afc6ca46659b3a0b4c6dc46418cba17bc2f386ab07820aa4153833b0c8236546e68db501b60b2c0eb8061287636ec3f082eb10821e4c6d984c1008a149c323c3f51b81190632e85e70c92074c1698609059236bc6cc8d9f28760bac00187df1b2e1f2443281e10c3208243218dac885702ec01d8021001e002c6d88dcf1cde181421587c903c23e947368209144e37841058e02885700ec6d880db1b9e3ed426e8e6f059a38e42158e59001e003400188390576385c320843b0aca130c354923c8c8317bc32e82a91bd60ceca1d456da5620cec154442b9cde00ec6d88dcf01760084007800b0c0a0b34215856d089a1f243e69249104a21c46828e608adb018c226860501b6193c0e983c11f4a078473682090c8e1a24332886f0f12190c31186211bc20114728442b889a193c302806303a6319463483c10f421e9c3d2882510ee1f4430b842b0cca19a47d281e10ace15b4344876f0cde4abc73682090c82225c30a88670d5e1f12924c0630c9e515291ec2a906760d3491e523f8c420fca91ed43b1bd5473e1f98dc0a03b0d3480cc2bf1b713fbe1fa8da49fcf0d3417582a29f6f14a46d24fb581760f4a7d2c5ff03c20aec16382090422385c7148de105d6512c7cdc5e904093e0e525855f17dd3a1e32e843a817700e401d8021001a18441e8860f03de139405d4d11871e097a682c64f089a185c493923f0cc9249e031844d010102ee05d8d04868f088479640bb8176138c6d840bb8bbe17dc1a380bb09c63e0421c840b1ef211a420e8f868f8f16ec09e85c28b2b16ec2e1813d0b1502ee05d84e31f3102ee05d84e31e1102ee226864f00c608a40f087c90fa21f3441287a510e2185c21580bb0102020c332866908c615942ca80b302961a2438f84b30b823e0a1a3c4e31d0507be0078d1103de107c1a347998f9207823c6c34d0551185e031864f24790d1e1e08daf1b2a36c46bf86ab068d0f8e154833b069a50ec6cc434783a617842fb82bd059e0b246ce8da11b3e0a9c15482eb06760d346cb8d990c3219443e3943a83df17842ef85f70bba0084007800d0016036c0f786ab068e0b4c6e68d8105a236f41f188430fc60afc6dc82a906760d34a1d8db487c70f0426084c30a4e15941fa843b1b82370c30b80630c9e113449383e324910d1e2f085f70f1a1e6416986ab01b6329415f841d0bbe17747f08f9b107a20ac1a3844d1fbe10e42348e86868f10747f085dd08163f741f98d0108c63f7c031864f068d3e6e260852707ea3a1e2058fdc994b0afc7f3479985a61e6435580db0bc2177c2fb85dd05a24c44154821d0462102c1e08ca50fc2210426084c30a4e15941fa843b1d0d329665282eb27ed1e662ee85f705a61aac06d85e10bbe0f0416882cb054e0aa43cc88430982130c293856507ea10ec2058e8786763fbc7ff901d20320bac1a6844d1f4a3edc49386190ca51e6619d82dd0fc61e647438ca505d63fe47f5943b069a3ed2652c33b1f5e50ec7d0834d1f351e3635583c1194a1e3274ec2eb04093a36388873a9d0f18649df4ca585a60b4416582a705523a647468e8b05ba0bac1a68e851d0e075430c821d0082194495e478d857e0b4c74441ef8bc217dc010800f0f1a3a6c6c981ef05763aca0f7ce9b058e3b0411482a705ba0bac74e8619008207bc65281e08f1b036c2f08021001e0f048e7903d1cde074c11482c722c60aec89182cd054e0aa48c782dd05d60d3483190730c32010403081ef0fae1e328e7c5e10bee0084007841f1b9e0aec1668e171c72512c1548de106760d3410891cf1bd5512e16382a705d638a291ec44d068d345e17582a69a2317842ee800f001634447cb8f051b5a345c1fa922b88123dda8e7c65103c24a449584d17897648e415e82a71e7d344625d8d1107ea48e468b903b05760a9c8904d17857e0b4c1538fe49a23344480d82d3238934462048e6d1a1b0b4c6e54d0589ca138c7cb4d038de6473a680c5df0bba11a41f98ce3802610e2664c0630c9e11349158346996300b40138d8a98f309340a1835c98ef182c01a8c75056a0abc63c8c77194632242798cc91962335e305803503c133261cf839b28f132d610581e099631f4441083cf08b63242652c7d70f95328e1ce839b02f2338a64fc5712595208ea408c3b1046327c15a8ca2993f327c1668d029943158456e4823994a32c4a408c3b1942137465a923d104532d663a82bb18d5328666b8d109047512c3058035196a0f3c41187d31a02328464f4cb59a0232d422d8cbc994b3294a404cb1a90232c4652cc3b1a0a0aec6524cb19992520461d8cb118d630ec15d8c74998311146484cb1996213cc65884fb196a48f427c8cc0996334346588d11993e0b4c68b4d0d9962335e15e82bb198132c630580351962335c64f923d196a110c1e788230fa6328266bcd1119ad32c66588d0d057632aa658ccb1289732f466bc2bb1a2932c630580351a22327c65087c90fa2))) (q (q (ReplayFast.packedGroup 6 0x40b681c8693205952f62228dc2a97752ec6df83fb1b8152ee2048415201552e6237804f07e552de347902aa96b00946df54b382f2041aa58c0030fd922463b3876502ea1a9a43ec87d112152be0d680caa95b073c1dc54ab81d2136aa54c46b0cd5249e3d28926a04310546e1500da0424044224900ca043111422d9020a94f028c138487d90fa1a52a52d4a5063a0c6c53c54a597c20c8c52154a384da1a1a748ce91201a11347474e9188be111474854a18336069c06551d5a37647542238eeea93f039c153549da4b614daa4dc1cb019550d62f085dd05d63a7400a82aa8e87076c3a1479d804e1e72062c4a901894e36a0d938c83eb1a0c0fa41998b9206629eac75d27a94db60ef936c98ef30ec63b4fef8c023fba23bc44508ed50061119434a6c7012c9b153bf837a5002986c1c526191ede1b887b68a7f03ac9df453d8a7e14f2958c5932561526601681e090cb00bc4324ccb8c06332a9abc09d26ad4cf61c1933ca64f04d49935317838e4c5aa4bc78507714fee08d93fa9953009c6544cb1806a32c2a03c373280d1ed61c287b4a68b06ec9a25341837a4d0244ac3bb11291fb60eb87ec90331dfc40c54238a22508a923c0a5248d2e6e2458099038a221c97b80c0935326a45ce8495173552569fb821f045a372a588cb11092a2c5aa49c06129231944121548f8ae210ea9d1c6f32745523630e861f0ed1500e0e69402a76f16d49db548b8dc60b9aa44c2470985521e035806723ed4ea621493a908cd4ede2629482a4df1dec330926f276d520e09e8586a8f30b1c1658dce8bd71d843ae86c51401178e2f585e30c792f9e02683f0938718941f944a7809206ca248d1fb094e27142488be6894f129c24689c2a8cf519c25384a50932271aa33d46713c2126c4e25467895212745ff53fb83ee0bfa68ed3f7080b08ac11893fa8807072c05081b287f3519c1fc8d1d081610121fcd46707f238fc2018e44a8cf51e468e9467080951e61fc8e3aa8cf347420e9192880b10148d34d1d882234720f6c61903d95156a2a82bb05a6444aa2acf87057a3cf2a25d44b057a0aec7bc544b9e720b4c87f53f1a7e244841698f3ea7e30af415d8f96a7df466415e90e89a3b105c1ff91be880b1074202919487f30fe472e83fd1c950fe620783f91c9931ee3e08211041a34723cec20f0f3a017263bcc7718f531163e0820f041631129dfc1ab03524e0e9a882a88ba3174405281b2a2ef06ec0e281c1128545ae9f793f0a2cf213c41e4ab18392070453a4a3b9476116c2229176947745ac22491668a83150407d80f7147515064f880f9156114f629e8a750a7a1504611531385320b62409c65d00ee16dc21d40c58cde026440a88130f56202c43e931301894ca61c59366a62319f42fa52fd80ea15e421d52bd8eae1d7439c52b182624a9e0de815aa5231adc26d524b8d72345a924c6110a260f6a91ed291254d473e0eb82630fd9407617582a48d9f1be43674fef8e421b3a7dbc01902153e9600c81029b6b038c0814837805a20da041c3cf2706020a667c8250c2d32a62ff924a98cf17fc0f04c659582164c600456b901611922b4c56b0ad221a2621c6b913fb038c15445678c9e11242b3842493eb1784a334865888e0f3a3efc6b905511e4601a9329079d1e3618083328d5329dc3648a7487c30f843548a6d0b4e29c2354c5930b3629da329c6b90dad099e04e82668c8f48d406546158efa0e922edd3330e49130e38d814706c511de327860318cd10ae0ed823687cb013c97e43e193ea27f44fb41e987c200ec6ca842b1f6a07a41658dbb05a236f433280db187e310c35584dd001e003400584bb0a3e0f946e18439087615942bc85b50aee16cc26188430fc611dc19d834d1b6a01841208db72546098c6d9856d85d647fc153447785460e4417782ed075a0ebc0d984770ed10f9601d8d95059636ec1688dbd0cca036c3558021001e002c1e080630ada210c41e879110563734300864f0c2e0f940ea81d71b6636d4175901d05450f96231800907ca176a2b6c03b1b2a0b446de866501b61aac26e800f078213042b686470a5236cc2f486151b820754154862106760d346e58db50bf6194a1f2c61507ca473a320cccf195115b601d8d9501b6137426086470a5218b46e043e188560b4c1f043e7808a07b21f0c42b00761994215803b07c20b246cf43e180760f8421586090d563ed426e8021001e002c1f381e10f92000c41c84c10a4e14a46d283f50bd215b46d743e78412190474e83e68c8317a415382eb07cf0f9c6cb43e1885600ec010800b01ba036c6ce83e10f9218241648d9f03c208246cd8837041636b46cb83e38c463a721f0c00d007607a406d80dd1b3a10ac30481d30d563ed4007800b0782000c4128839059e36846d783e30bd2190421d8da70c9e185c431846307e60f846d246418d56137401d800b0aca12f429383f51f6d15b616783e31b4107a6215803b0042003c32485ef03d2037406d8d9d1b2a15b43e48003059e0aa46d0833b069a4ac46cc456d8c1217bc16482a71b3e0bac6cb81e107cf082c6cd41e99f6a10ac32085ef0c921aac26e803b0042003c00583c10ada36546d381d30c12018c1f387c90cca0b3c16482a9054e36846cf833b069a0bac6cc8d972562078432987e103d21e4a1f3c5e70c920f0441c88630f12) (ReplayFast.packedGroup 6 0x52baae3c0a102360142ae1d5c314f157169f984ae802f005c009800b03ee488402850dd856e4372867d1311e8a0afc86755c3948a0a0c51155bf8472184c0ed8680ab73013c4e1553f94e629041418a1ea7e71d8433c867727e6023404395bf2a7e49a4ab995b8aa7f19dc3b0869b047254fcade55bf8cf219d433b95bf0d4655cc31d95c2aa87550c52755c394d257063b095630a724e244e1804f0f1a08d2adfd3f30cee1a6c11c953f0ec2023404395bd83b656ee53493f587924fd2150c1df0bea0a8498d4aad86d20dd41bb8aacaae70674ab953f38ec24fcc06581ad0cf219dcadcd59922d556de12d825f0706094aadaca41036e2aca9f9c0cd0d3619dc3b0819d2a7e45ae29c8a6994d24fca29ec53d27da45aaac5c6b92b1556ce0ee825aab632da41418bd2ab3b56745b2415f86ea55fc9b9815eab5f09741b08252ab5756ac56d55ad8ece1d743b28757291a4c442ef8686ab570a0c54a4baf826204bc5d755a98b5e166c5fc55a783760dd49ba957e8be31d743b085f10d8a133c00f55978ece1d743b287572b2d56961b28390ab47195421c55a1814a12baacfcc2f17ba0a0c5b7559d98420a0c5e74b1180d2019c0d9497f962225fc244897cab3703ac1a782a2ab3301241f94b299666150c5945597a592081a940c1bd2501565630e86270475564e07d89f6a703066c9c055918caa4872ac7c51d0a4a1adc36b558d81ca040aac5d3890a412eeeac58499091a2eeaac5cbc5090e2ef2ac4c1a706c9561e07b8704aae30674ab85575898e2802382c7050b3604c4aba55858ab22f22ac1c2bb223d299e2a28a66a90716d4a4153bd83ba076c0ef93bcab031d849fd8829023e270c9c4853a9bb337641108fa8a9731894a5c557f83760dd41d3557d83b608d2268c4d10d8955ee0889313053254cc3f755798bd217bc34355778b1619ac1b2557582b21efe3df92b8a5b30de4383812f02724b6439181550b5e1814a355573835a0342ab8c1ad019d55be1b780b4aadb131c29b556b840e08d243ec7750d92198443e8700821b0694086529f825e0dbc94f556983b6077c17d5567a3de48e29d9d40706e604bc9d953118c3a18f2340c6812621520e2659482aacb131cab1c5370a6604741f943c987920f14299538983be0f2436185f490a70cb49c481f110a5512ea2594ceaac3406c1ff9012aabf07740ed94a6aabb3bf478084451e0d556e39b86d8aab3131c2995557898e48e2a4ad49504564fdaaaac0b10365554e2d1837724d6221aa88c1c906ea5442365c6cb0d922c92aa8c55514e9553e2b08c32aa9b162c0d2853a9837155c2ae85611835552e2ae856116dd292624c848d149155262b08b329637157c58d5547a76e2f52aa2c55b14a5550e2b08c00aa8310842c54ddd8446082c6ee553fa97208e27d6c22f042a08847d6553d8efe07042d1926b27bd54ee9ed89c896ab2d545ab848b16b92d5624a84a116a954e625886a2aa6f03dc94055338fee54caa9ac019002a02c29cdc5a327364ae2a99c80105c6098c14d5531837e03dc03e9280aa5f047c180552d84423c12940c37b250154ae2af8944962312845885529aa4e3bfc20594cea89708bc110944a959b2b742a98accaa4f4fc4a25d44b2a4640eaa2ad455205e3c0ca92c2bf1fc1533e33294ceaa470afc1698fe4aa43372c15e8e12aa3f15742b08c2eaa3b29042b08bdcaa370f749d15519a02608847225515aa2a08bc1118dc4aa2f0444a455515a056088472e55118b4a5442a89c77f2a2349ac40c488b910a222aa25d3f11e093bfea258efeaa1f08e40f8950d866608f2805c4170816402aa85cdc5201e105c8155509823a081aa83ca730ab629e2a82c55b1489540e01a83ce912300dc448550181d606caa7fd20d1d7e3adc2228eb8a9fb08e40f88332a9f739ac72a844d1b1d53e61fd8e4aa9ef111443f54f58812470aa42c11f05fd5116a4287c890ef51143e6400190de21dc00187d300020782a58d4b10f910f9e30d83e6a37f10248df4f15a3a23bac22391b69e1b3c3415e8f14a99b03aca6654f38fd21f2c0f054f183760de4443546b805a51ac3d1c7a303c153be6d782bb1c294ed688f82bb1f29465e09893912769393e8cb8e4f07f6391a8cbc4150812465a332c6651b620aec70b53bba77636b20aec15d0312057aa73c6c90ede1ee43de888d113e4ae4394874729cd53b601881e0a7770aec70947b38372169c9a0928110b2215c05c87b324fe4eeaa75c29705b13ac615e8eb0a9d303bc28e52818b4e4d04940815ea9cf1a3c38054e58ee21edaa71c3f3015609c2a70d4d3009e1a144e154df985e29e4613c547184d5376a6e832306162522a6ec9a50612257290ad21522a61a3c8a85051809608126d9cdb31c4a085c6e94db3845e085482842138456084c6d9501f857e3bca77fd01f1dfe0afc7ee54dba3de0c02812d0151d32111c81254d9a9b2106c2068dbea9b3403c20a8dc4a9af2cc42ae8a0a979b154c5e654d5828e0d92806d00d204a40542219034a9a7013c10154d19b66085c6e552298c1a48a42088dcea99f19946e754cd869e0aa29f6c55d27d9532e2af895aa73f1c1c9cf54c98d1e46a2a63ca150abe2d32a62c55f137545ae8b58c1aa987199c0d94e939d2602e46e254c1880e3702a5fd02f05663f82a5bd24110fd40b68168691296d)) (q (ReplayFast.packedGroup 6 0x17143ae87570ec203dca9b8b93022255bc5dc959d06fa0edc0cd819d293a0d823dcc77f2a2111e65e0828116b50fb655b828115310f265bb828117c906d61e4875708f2500c30e842b2ad606d423c83ec836b4f1c3ab847907920ee40ce81b507660e2c1be8367280601e421587612bda571493383232bfe2db45d88adb186204bc07b86c90e0e0554abd87b917161fcca7582fcabff0c8c1428a9516862dc407b812f02aa539c2d78b56abdb4f1c3ab847907920ecc1c5837d06ce500c03c95ed0abe1ddcaff89f9146629ec09785a70e0e1efc9df55ff850a12ac4f78a130f6e2892af6c42b0aba57f29e3c75708f20f241dc81b507660e2ca01807908564f1caf695fb8ac22562af6c42b00f21d5c1e4940308f20ecc1c583b9036a57b49e3c95d13c625cc4f593c72a6d57b62af9602abbb57f4aff89e6ab8334dc92a4b678506258a4ecc54d13b1233607784d887db0fb453445558aaa26fc191894c8aab0c6c18e895c879318742158b670c760f2433c8761119a15842aa48cd8cf21d844ae88cd1196152c2ab8a0113b655944ea5581850a2a42abacbe3050a2d4aab5d4572ad50fb630e863b0cea19e4ac043c98cf218ec30e87612c0e306c53485610792558c1f69574862357041888329062e267aae0c9bf12ba0c3c4d255ad86ee0dd44ba52fb85020714ad889ef06f228921f6c9210502240a028c3ed00a1499e5b78285185d254e3ae875724cd11e630e87570ec211e404880892806254c31d86750cf256b4b03856114d257741e492faab5b1d5ca0183ef07e60474ae054cb96b20a045df49538eae11e4a018b66915f267414189e88aab22bc4568a010aaa15244a9956512a92f4636495ec96cf10ac8fa49d996ce27644ca49e1a99627825b3cb67050a0a045e844798c3a10ac3b084792c0e0cb4ad6863b0cf229a4ab183c92bf60df41c596090ab623642aa8a01098e2972b04c9fb14ea28d453e93c729c9580eb04895cab5b11e421595c50ab657f2a65d4cb051a580a5b3cb4b051a2d9a4f0d5ad13c127664dc828313b1581e21596072c1258362ad960b94820a0450f56098ab62562b03d4c712b958165b7828117b9531e5228281144547d644891f5298e156ca65cbdb05022db2a63c28d050a531a8fad1f5258b532c4f051f58ab656b2448c89123ea2f841408b72a3eb47d496248919122279aafeca7914460a144ae4bf7abfa2fdc4a68283128d580e1428b4cabfb290c4ad82811441571650f8a73050a256223cc61d0ec229a41e484790c7619e4ab185611836131caee8a00ab5b265c14189ba912347d44df447994d210acad695cd2b8a178c1968c1b2bf60e2c1d6867d0ec212e4afe8479112258062908525098a16faafdc75704b20edc03595faabff15842ae8b6f050a278aafec53927ce06b493a847cabf71d840cd819d075a14dc12c925b27e557e6afb8b6f0a8e2da2afbc55f0a9a2d92afac0e50a35006e008801b0125515e0059456abe7278c4f585a712e555363ae87612a9929265248a57090e293aac3c63b0d452e2614c93b2953b2a745c79587171157c63b68bdea5f7488c97d55ef860652b490c55ed81ee1c1cabd55018ece1d940739500abd73e3c81982bb2231561e0db9586abd344bc347912cabcf1df41d355e580e6573aaf1c53714d15786aee85612bbf156c46c55dd927a157446f55c3823e29a2ad8c779074d567e88982b5205d537e80090e1057a460a533d4df2b3e299c539559f8abe1534610559d8a8e2b4ca9b8c28984f56c4613959d14ce54fa613d5b12b3e309cae155b1ab625674a9f8545147a0a0c50e559d8abe1534ace55b1ab3e570c2a395b0abb70bac11c55d9888e3dcaae5c28316e11336266858a994b329478355bfab7e1a4c3478e5eab7f39743488e6aab731ae41535597857a3d02266c589099a170a9f9c75d04aa0d84ae753118096565a215d3f30ec210ac98880cd264655cc53483c90a7214dcaec95cb0472076cadc804f2b7e4c6aaecd5ad014a49a42f155bf89aa132436c95beab970f1441683d50bca08e402783e52636132429b55bd839206f40e189f0a6234fcc3b095bd262256b42f2846f2b96023404395baabaf5754209841f1c5557568b684151c69573e32b82528f1b174425745e3aba215742ad95c288571d5c9f9842b019a55cc99487670eba1d943b095d5291a4c442f195ad2b8a4af439d838522d617942f095cf07ea0f9400a823505521e32ae7c08f0a6e0fb498d84c92b9d575621595730ec245ac9f9842b019a08e4994823d066607dc0ed95730ec20f141f2931b0a6e574e26493ed2ba3567c2b0953eab5756ac55955cf89a616f2215d3f30eae1d7421587392b7a57163069310ab7b571423787612b96023404395bd047157363079310885757140529339085611bc3b095cb011a021c91a85e52b754ce60e59338a95748642f8d3a314d110aeae2846f26524fcc3b085f10b7a10ac98885e30bca29a429984d30a72047498d94ae885729a41e4853309a614e49d1811d295e0ccc215931a8be3571423780a526524fcc3b3875d0eca1d5c3b085b32b96023404380c90be24c4430685e10bca1cec9fa8891295614822f8c75d0eae1d842f8873b0a124b462998a688be31cdc44892d1047208f4adf81db0666481c0fb85f0ab971d84a57916aab9318941f754af833a) (q (ReplayFast.packedGroup 6 0x130cae285d30f660b6419183ed158a122c55f43ed96c20b642429587098602f416d81c30ba606d433c95c50f6610ac1f6848b01ee1b241bd854d0ab20df45fa8705065a3b0432988288e0b26a43a58b7c8ab31d5c3b083b712a23b0c0ce86d72ada293216cc1c3194206d45b082db0386130c33c95c50ba61ecc1918b6105b6070c26185d3036a19e4ae287b30eae19b43b083ed01ee1b241bd854d0ab20cb41d983b906fa067417e829723de0b643fa87ef10162004233940707ba340c5d4455996c20b6c0e184c30ba606d433c95c50f660fb407b854d06f6172c3b087b706fa1c1454e8b8716f255bc0878537098a15645c24705837e03dc1bd87050a9a1d743b085590e9620c45d28ba9175a0694262858710ba16344198b9d24fe4aca3dbcb6105b6070c26185d3036a19e4ae287b307da03dc364854d06f61d5c3ae8761076e066c0ce87b706c220c454e8b870252254608386d91ec920c60df80f706f61c142a685590e962e945d4812917591ede3368761052e496c16c87f50fde202c3fb84672a2e0f7429d8b8687db06fc3ab875d01ee0dec2a68705181630343db8b81065a0ecc1dc882906fa066c14b91ef07da2e8a3dbc1bf01ee0dec3828c0d0a9a302c3ab87610ab21d2c6048ba302520df4aa947b3837e19e456e8c110f6e1ecc2458c008f6f03dc3ae87570ec20c0c18483b307722e341be819b033a2ecc17e829723de4ecc2c6859b0b0e30aa3d9c6791822172c3ab837b01ee06fc3b087b3065a0ecc1dc837d033a2ecc17e812f0e0e55bc14b91ef0692044c9d988071846166c405885d18551ece33c8c110b9603dc5c681112ade2ecc1be825e8ba719e46198adf18260c8c2e585d301ee0c8c3ae87570ec22e3c088956f176a0df41db819b033a0d8492d854d0a6e30922e9cc130b962b7c3ab80f70ec20cb41d983b906fa06745da82fd2ade47bc08992391849130e0e182db16c219e4215875d13c627944b7832301ee0dec0db87050a9a27744eb85d313422f441be8147098619ac98c45d3836e03dc3ab875d065a0ecc1dc882906fa066c14b91ef24ce0fb69d9858d0b0d070e16d81c30ba60fb42ad8b610cf210ac5c589fb144629649668bd887db174c0e38b610cf229f451283ed012e1ddc33c8a5b0cda1d842a2855114d6298c9f28a55275210a41ee885527ce20c49ab8a708ba72d8433c842b1286251c4ae895f12a21b243bb809d26221d5c3ae866d26821edc9d088551296255c418837d028e11941d9836108420cb49a141c38abe070a1f6c4a1092a2fb20e1c3ed05b62d8433c939d0ba62e2c3d98a990cf22b243b881c30cda1d842a38acd15a64ebc5608429275221541ee883127ce4d5c56b47b381ee0dec2d3877103861d5c3b087b726821ecc42b830324fe0ecc1dc85470aa605641be819d17562e9c0948bae8ba719e49ce8757036a10ac3b093d10ba60c0c18483b307722e4c1be819d05fa47bc2a392391851174e57289d10a8e154c2e98c29183e301c03e8ab7065a4e142df8ebc93a32b9433c8c17038619b4603807d0b4a2adc9d4951b2b390fb62af83ec939347bc68143ed96c210ac4b9899b13d657cc33c89cf013a1dc40e1866d0ec2154c4ea8641139254ec9a093a910aa0f7441893e726ae277a16dcb610cf210ac3ae82db07da582c2158b610cf21d7416d83ed0ac2581242ec66d08ce11941ee84212a990fb63ae842b16c219e416d866d07da1ddc4e88a4710ba28e44f88099092a1b243db9341274228b442a8a3f1062051c23284210a8a4c6451e485d863a0a0497d89ef1432205424a885d26812746336842b16c219e43ae82db0abe0fb6ade94c707da0f249ce80f706f61dc42d389d1178e4f4c9d487b307ba48642a393a317a527462d3877106f603dc18d815f017a1eca16dc2090aaa2fac4dd89e312b257b44f2896f22ee56b4ad886c90a9a03dc2ac8811102a203440789d70e0a27443f987bd100222144ee82d905b6131414b92d9135a051cabb4beb8aaa56f45f5894d1286257c4a8941f102a2174988934097d7157c5f5553997be0a045b85337988e096a933c55f13591d2e07b8111062e0a64097956f2a2e1d2c357c6af0ff144be330872697a327944d6896f17a2265a5b0c42b16c2156c21595fd2bba15749334a518abe2942893c36f06e22ae2523ca250502291a5e5d125225e111489349c59376265c4e689e5138a4f7c2ac881513a2202c9ab933713b906d62158bcb0cf206d4a9c55ed8ef257c2ae2c099012e2d72abdd60513c555ae1bd8704aaa706741db553d865a08f20afc0f702bd54de11e82f104714f1e035825897cb0b347c34bcb97ca10ac5b0d3c70ac257125a4cb4916c22f2aa88d57505022dd25b0c28116c153ae0db949d81ee2e224dbc5af1389264e4c989b693a7454437c91549327274c1418992a78f499c4f15337827a16d42c453118912253a457c8af13812f962ad8be4a5db26fc4f589c92a7607243bf9552a563168c9354beb937e27acaf981c90efe507c40a885d2a7610a25f2c1b508561574afe86792a712f663ab940313f61d743b8837b0f6e4d0451a885510ae0df4418927f07660edc9aa92b1065a066c210933714dd2f363b3876526224bb41034bb183861dc4a9e85a316a22f1c214885510624d5c5ec813d0b1216d45e64b8b894212545f54ab78386) (ReplayFast.packedGroup 6 0x2ba4146828312ed2ba6574828512f52ef61f282770d0a5722591cb230d9a2cea5ddcb0d130e0a3459b427983b609e25dcc525252214721d4c1c5075103160e2877d018a0ea2445c88b0e452ed611a8bb18c4618f2060c1c501824bdc1d34ac98bd256622edcac92146431c2828f2a87db0fd402487d8877300ec1ea418b86ee1dcc2ed93de8313062c0c483ec85cf204440687fb10020ee41734baf8b721d025d6c75d0ea61a825d5d56710512ea608f93a32472226ca6d4ba7a10e422c22d908e974b18e431d870a874b1df498283a4974708845c34a8994fe2a241418a8281b3036c06c90ee93bb1dec3b88be293ab27744ea4b9d81ce4d8a55bc657156d17f630585fc945b05dc5164b938dd655b218bc3172a2d2e3e3759558971719cc98f4b878c0a52625c2c71329052e063799484913718b4a694387870e4f0a2b4c5c70ad11eb61c1889a895312a43d64b7d8c4e53825bcc46f13852d8622c843f1d7129465288c04891b3b24246845108b210fc7634b5f96be2d8422884591d6d2d8675d845f226d2d7e8a9913f08a63afa5aec43f226929465288bfe968731945fd4a398df61bfc8654655947213e427d8f30891f195421a448d891a110422991a0891b3b3c21e8eda890f2d0c2478487091a2fa25abc07306ae03ac0a448a991524b7427d84e11f192d56863907f057e3caa5a1c48f090e2ffa594c49b1661121e2478499090e303a569c1a50b0d2076427881c959b01d42bf814895932b2479884ff1e492b262818501215108768468def208208744d44ac58d360332193c32714e92996313820093bb277413d828916d9285e5328a168f1b0334a5094af0f1927564ea8b088d2f282c502828313fd0eae34b83aa956f189ca514aab9bde423410e9040953b38041148fd294c7298c82f9039041e39aa531ca631b9a08446ef4a638452298a312c62508de1a1a538d2f90d2f220434b4a6b83ba0962532cfad1bba5342531cfaf043a40e252dc2251ba1180e30490cc8bfb180c2fe9038949317fc302860b236d291e3138202947f1aac3568e0e947342a427e8f24945b00dc28592f0942f28b46ff8a171b6d28b6516925f1f3928b6114820f209528666ff82271b6d285e11482111ba1284e5098e351b7a08446ea4a139426401410e8fa09427083c114905293e327c420d840d1be527c66fc8415213d277e13f8a1493bb2f6c13f8b4c93ab2cc41418aee93a327446fc90bb082e427a4e8c9d1081e10746f949d19bfe104485249cfaae64e0406885d12b311e76020879c939b2ca42a4855b164d23364669376938b44dc710841722a126a64a889578ab615745064951aa9228224a7cf71082236b2466c8cd043a08a47d448cda056083c82e489989c213e4731486b8d86233242ec0311b4520ce304946a9063180c94648098ffe37fc20a90a48fff107c2098df28f6f10fc228909c8e0b1c143db47f59d7e11048a547b7ab7a56d23d9c7610c4a558cae447a19f1213b47b74765a7da306caa88a5c87571df41d546978efa1a5a382d5bd038206ec4fb46af81de14821b1c24702760e0c1b146a9848e0e1412c45d380f2095a2b5c4af260515669a0921f0271133609485be82830504266436b86d60db41bc8aaa86d72b941b58bb88997132c2e144c3871e49da23cc5a3085110ae4068801077254ca1f6c6af29150f863b387650cae094caf2806f03650e561ca86e306160a643a887ff10120f26a4583b983220d2216cd511051a55d20e1c5b30e7106d640380bd0f7a4a9a0ccced7233a2264230845d234102760cc81b51a2206643ab940316c219e421583ed013a070c52394c707720dc43838a490eda0b645208a37038e4e6a16cc76d063a0a040e295b1143e4ac450b41c392be15544a6894f12b22574248876d06ee168c0e4926b2b6102763ab819928062d8433c809d07c2066404e81c30eae500c16c95390d9257b45b083ed0cf21d7433683c9172e2d345de83710e0e15345e784791066221439285a90b2e551c5e444798cf21d5ca018bc50eba4d5c5ea93b72b090f2636495c505024f7c1bb8b4316ae2d7440a880f0e0e202c44292b90e46112423242d9813a157c0e1c1bf0eae0664a018b610cf210ac3ae866d2af62e2c0e182d9273a11e41e487710b4610849d58428813b06643ab940316c219e4215855509861244a62875d0cda157c4f28997139a27149ef809d084215ac40a44c3a5da55ea1f6c199036a0e0c12f43e196aa0a045dd43c9aaf62e2c0e18bb108f106660cc83c9071606d412f43c987c20f24b0694c687c310acb0183c9885615842ae957a877328b41408a1285b7077412b42d9939e2d7c1408bc683870f244f5419996c219e40da842b0eba1d5c16d81c305b229d44ac89f714ae29dc3548a1f2b8a06e41bd85cb07320ee41be83b3076e066c1b083e1060606621f0c485017a561c3298ec2877329dc4fb837b0eba1d5c3368761146204bc38383ed14520cb41dc938b0336067444b82fd257247bc2c6858707c10fb6383876d0dc60a644358803280d06661cc85cb06f61db43ae87570cda0ecc1db832d0336067451486e3033229941f6925b06c228c4097870705321e821f6c7610a6d0666514875d0cda06641b0939f14610666514875d0cda0a5c92d939503321ff4098880b14da550423242d983860b6c5b08679036a))))) (q (q (q (ReplayFast.packedGroup 6 0x4cec51a895328264a7c53042fb8b4a294a14bc2fb14fa4af414b42fb8cf629e43428a5909260bec4fd86e512ba0a34522933b0dcd1b9617d89fb0cf629e43428a5909261b9450692b30dcf539451a46e58cf629e43428a5909260bec4fd856b294e4d04430881710ae221493f8855037a1dec2e5866d04c223840f88a2b0dca28d499d884714891b9640085a70e0e04bc09c8373283a1c9c8f593bf0dca1b9c57d456b847e091c2ac8a3485f719ec53c868514b2124c3bd875d0eae500c1b18a45146a2ac414492bd06da1c1c2148a0d1d86215442b8861060620044428817255e211c1599387047e0a6a14bc67b14f21a1453a829713f64a6c522828d0ad6257214bc68514b219ec53c84930ef606f4214885510c2200440b829712ba0a34522933b146a04bc1b792cd25c10a5e33d8a790ec24ca4522828906ea579c90c8a0d060607c49c382fb047e091c14b8a35025e0d1298fca750d0a296433d8a79092619b455892c714e229d4529867b14f219845ea8a7ca57b29d495e83a714f94af653a8bd58eba1d5c2c688e311be4af439f9413071e29842d089fa85cb29d40f181f105ca28aa1d3c5a314a50b9614c836915621dfc90b8bd5074e1d1c40887fb05c94ace99d8a4505120a1c53c92ab12b941060e692b2908f0e8c90c941e8f5b294c52c8a750b461dc4214885510ae211c44287ad148a07341c4934d14f20a14511933b146a0dc482047ad8b460a1c1468281141a29e451187ad263e28d49938a6f266316d43b2531fa7aa0d8a3d6c67b11c6237c98f8a35260e0e0c0cf920b01221eb298fc3a306da4cc4761531d8a4a523c2905317823e1bcc4148301262307c419c53058f8230fc10a8cc490930ce417f456f885221242b7483f888a20fa1d9c78507654a76388929ca6070e2c76b512f857e3f52820c76f225d37be3c294ac82670dc4099420d841a083c6f74a5b94b6410297dcbc10ac228da767c31d0636294a22bc45708aa3b3a63bcc7718dd4bde3ad853aa52f17b42f2863c879311441e44ee7985243dc15d8f749897179c2ef863e97e717741fa4abb8bce177c31e427983ba09e2493d3a311362e02444c60f252d1fbe05c80808f5f18146258b868d17249c3e8466988d210e21e4c3cb1146114c2278ee68617194433442d795762fcc2d38bee832b00e40494189a88a0782099c30b05321b8c383876d0d920f243f78889112e4c4c16b87010e4a1c8c27b85f903122014a038349026618d40ca42e7871206020cac03103c21f443d7856101f9062636487070eda0a6418583c9112e1c8c37188890e0218bc1738189110e1fec18b948b032a0e54336868b0ab6290453987f78f0a1a820c4c30b053206221e4c7f710020f22976c89b015e37720c1c1cb011e060a96ecd851b260af46c052d98c420fba965c513196d4ace1c4934ca5634e443925289905221ac91c43b1839e0ec2847c7130bea10bc2c4505f833e525a805c1470e360d820afc31b02bd3e964c184a3166132de30883d2971f13f465d447589ea32da239c00d1f4910ce2628b8f27ce14d43ad86ef034a488c2fa84330b150f161e28401083631421e2c3c50832188482f43c5878a423c23983f2878b29a41e29291098a1d921e2c3c514d111ce005882d20150f16948848525620f143b0875d08e6503c29b43c5878a423c2e28485201648d4ab89543093a57ec4f143c5890a4ac41f583c52522423c29b875b0dd611d43ec842f0bea00444169289090a4ac48478537252210bc1e285c523f224f42e2856111b111d60d384750b154ac629a8533035a1d8424052918b8e1714536cc2b0ac229b2944c419081a34ca935c1a70b15499e2518928a4bf051c98e47138e261c5c2fa521f80760f6a082c011003a04127dbc00d1f6d47e630f86eb0be946863c086a4a33b00e40368092a2ef13d4698516787ae147a8a8c1a50a6d431e27e8c3c996f13f465b508fa016183c20c905f8836317a426c425109a407a82ec4752b3133261678d208d9b1b3466444278b96171c21350538a164b2a64fc50b193d407e2e385c5203d412e2e385c90d5612f22d8c5c70b921aac27485b122ce12f22d8c5c70b8a1c8427485b0a017103420d8c4c89db171c2e484ed0d56402c43f501f8e4216c2805d28909793eb6033806d0fb110962e585c70c9e1092213c063084d3e262e385c901b612fa426c82510993b6e28a83b89daf1e0c1d94cb58c1632d2764c7c919513b1e2d38379262d3b0e0e495129d0f01dc7434ddd809e3772756d1f9040d30a661482d3057a3cda74ac2bd1d55377e74a82bd1d5937566ea900b2ac1377631683f29bab372c6df83fd1b8137461fd8e4c98cb1bbc29c4c17982e533a614cefd057e3f6a611c5e70bbe190a60fd3510549306e1fd8df4982f102477f4c13825e04e49c79416982338241fd8e06981f530c9174c0d9f223dcc2218f7e97ff19ac05384388d7f1afc35d876897f71bac3b486bf0a75029e05391f697db48fc3109599009e48ba5f5d4f305212fa631182048d671ad4359876897c708cc5134bdba15210547014bd981fe040496f4bd5860a0a6440c93c905352f463798ba8979306b42404bc78862120a5a4ce71057e3a22578d01f1f6525de4bb8af1130a0a0458549939692264a5e2c3ef2b9218a43b44b23a91a18f2574cbb50c891b2e3658b2292ef) (ReplayFast.packedGroup 6 0x43ca2b7c07108da10da2b5c4091c0d07be0f787648acb117c22c800921da1134875866b095e12c48348689016641e413181a30fba1fa4149820b1fb512f62f485e10c79108ea54825a83df117c0048e0708be002423090f10a1643bc28b90f70d56137422c90ed089a43ac20490e928a211a43109069247e37741f78013209e149c21b8565097a210c83c87e3034502ee20490e8801311842268009084602ec20481ee817702ec6ce83d70a2a183c88c4423880e07be0048459089a11840f784230086443476d8f3c88473ce476d90fa83df441476d8f3a80873404234882d00160034a3183f28013113422c8009001a010c079882d0c2215bc77f8d0128a9010e0f782d3008507be2048db8808707bc02185130812385a1d5c6111059010e23084091c2100260f78459089a11841d585e7084600242839105221a19a42b540098756179c22680430012440c37290f90cd319a490846e58812108a004c4230756177c2f381ef089a1184004882d0016102437283f308d2441428991088dcb43ec28990fe8013108c06d83ab03de1374015844d0d560b4c3728fdf1fba19747d981d700c20022372c5df0bce20b47ef86698016174e23483f2808707bc22c8461221a144c88982d31fc100261e080430a52002442184c0884707bc23083ab0bbe384428385131c1e07a441643ab83de11841d584231c22141c7074423875607bc2e9850708c2113422c8423220610e4234840921f1174e230844d08b20eac2119105087211a42b543ab88b2113423083ab220a443421c84691c2215ae20490fa875707bc28980f308b251540f78513075620b40f48409089a15ac16991090cd243fa2b5cfdf0cd23f721d5c459089a184430783ab2212444c8908d010ad50eae3078459089a0b4c7ef8fe11a020eaa2b7cfdf05a644222b5c40721fd0eae7f284071fb907be0f7800f07a907be2b7856b075603cc03c928b07a632dc1ea81ef083e44522b5c5d30ad60eac22683a72516107c88345d38756118420f928b223115be2b5844d08c213f4272856f0ba60e9c65b91088ba732dc88e456f996e445a2b5c5e107a5108e8869101291e442a1d5c44d08c202ea1d3c57109b102ee1e983d50bbe3844705800d0176523c7074363857a0b3c1698f3486970d2c15d82cd21cd0d2e7b282b51e850bee0f88276822304443c7831685cb0dec364872885c70c3c14183aa8537166c8cb4297939220a20e4d2a50dad06d6289955a8347098ca494159955a449c55140cf87160eda061c1b5034606d4061815914f2033c9b38a45261228d405191f704ee0a24506823f05c906d60ac8a79019e25741468a4525364cec4fd8a3514a64b34097836f14ea169497041a3819e4ca406180a304ee033c0ac8a79034628340f88a2b06ce47dc11f8a450efa4c241c78a35243227ec14c957f025e4f241a241a385120e2c52241918b9e4d620acc0cf02b20e2c0c881a3269905660ac8a0d019e4dc4242878125d6030c5228339050e0c644ae92db25a612b453a86230496294c5ff86430f72183c4fd808f29fd06460ac8a0d256628d4067878101860e8494d838b260629d44fd934d066a0dbc0cf827723ee0bcc11f87690e1e29bc12f8079069506362f485e10c850566067878125d6030c0ac827723ee4c1c119823f146a4c0c1728a4482b3033c9b880a326b9033e0618a7d14ea033c522815912ba0a1c506818d13f6169c1bc8191015e296424a856b262a3b0a0c8c5a7018647dc983823f146a304c529418d819e29140ac895d050e28340c6815912ba29d40578a59092a033c5228ab114fa12c43d6418d818609dc8fb9307047e0b9451a415994ea294c24c8a7d14ea0e9c0678a4502b22ac43b884291d86215442b8801110a030c05191f7047e4c2451a870705360acc392415981860db49848a34827312b433540cf82b225740c68a7d14ea030c05191f7047e073c9848a3506e24ce44fd85a7268204e40978485100e033c3de8079254d06360ac895d0146063499c89fa831b215440080c302b2257405191f7047e29f409c933b1469056653e8a750ee2071c99d8a350e0e064442a8857100249fc442818d13f6169c1b9812f280e056415f8724831b4cec51a8707018641041c492b514f20c0c1458371141a214c51582990319064653a80c3036a27ec8208a79051606445068853145506d653e85a726824a54242885f14f1064653e8a75267628d41b88299032227ec8208a79074e4a520c8c5a7268204bc0da9406831b216442a87fb10020d2414d8191047e0b8c0f18272826b4d4415540c394ea04d453e818d074e030a0c6c13514fa0a5c33d8a790d0a2964249875706ce4c7c522837d280628d4a7289fa818719ec53c868514b2124c3bd8757031a10a442d88610f52205c0e480c31489072609a8a7d052e19ec53c875d25f24d141b689fb06c628d2061c13514fa0a5c33d8a790d0a2964249875728064a4c4fd895d0ad6174c061418d837a07244fd92e5148904d617d89fb17aa1b9433d8a790d0a2964249877b0eae19b493b8a6f14a604d43da8a34826b108c3848135264e15bc425818d106a1192372c2fb13f60a5c1b3838d263e291217dc1bd052e19ec53c868514b2124c3bd82fb0852218440b86e5148a0dd497c46e58cf629e43428a59092606f43bd82fb0852215c93f88e311be)) (q (ReplayFast.packedGroup 6 0x23d42f981df0bca1c7c38391c711ca07341c4934d12021dbc8ea8723113a225c3f9880105324c4c93190e7069203cc47e86dd025616d40c051d58cc223e2184c8fb11e60c2446851c791a206dc47d88f3035623d48e3949c91f723440ef81db08c623ec2a6890286c70d8c1b8c1ab11ea0dbc1b891d512090d8e1b1911712090d8e1b191d5a53623921b1c8d1222e24140a5801d002203dc081836307163bea1b1c1df07160d8a8e3c5a711fd445e36489028357077c0ee911711ca06ac07b88d08697077c1a590088357077c0ee911706fa0d7c1ae819b034e06ac8f58905238e23941bd91d4a3d70e6c00886a6a0ab4154804820f1c7147562f985e50dae3d928e3c8e506f6077c00e801111a2040c07b83631df525de0a38976a35b05dc8bdc06d261d42fe85f8f2905a63f2a57dd17b15f61034a7c519786ee2b0a8c7d205213128fe51f8e170d62398a8bdcafb1c76100471f4afb8812106c20a919292ef077c0ee871b06c91c9639289769493162c2c2870f0b85271e750909d08be42d23c7c78f138e2bea4adca4912b545be02d8dac94b7083452d51578e220e1496750b3a18a20fc8594edda3aa3b748d1844d1da128ee51d917b22de110c8c351398cf21a8278ec78329593c5e0e5932e9de73bcc78b82bd1e39445e1bf90f885f7028c17d44a9851612a21b9c37325ad033e3c180ce89cb17347b784e52359445626f8f6c9097212c27c84e122ad442e25784b9220b029424143df87be2e2a49fc25f04b60df412946998efa0a0c34c48db91b615742b0893ea2070de49dc937327bd238e92f85be91b7238c2ad88daa203083c1058deca1f706ac3b450f982760d723c8c60b0f2143be91e81e0a1d7148439b851ca1d31d6c39d4fdd86fe3f72834c3630695416681b82bb2239413e0e6838d23e5409622291c69dd340dc7f182b31fe9377e6ef8ee8a00f0e2c12f4fe5834a06740c04fdf8cf211ea7dcc0af1f713f7690492e49f6f4cac1dc817e9f6b1e1419c4e919d2240927d9d2ed23ed3e8e1d783389e8716b455f4f39a2aa40bc16091829dcf405c8a082c71ee92bee57d8b189d1b401c169918e9c17549c20983e89a133424167834a9a13342478482b91ded342615b82d11fd1270e9cb89c304ed2d1e0948764936b14943b244cd899a170a3c5c78b168e09f44da4aeb88ee33424becaeb12f930a61c192e6960b2c145984c13895a1a8a5eacaf30ac227fa5dfd3190b7d2eee477825a964b117c2238d5091df196c1aa825291d7104c68c459d8b46167459243e998520fa2474c8ef11d20a0c4754b0593060a145774aeb960a0a045754b998b3e2c725a7cb112aa92c7e4ff828512892c6e59d8b350abe283a394c729076d2bee344878f051a25f2524ca4905160a244a6495b92b6282a52cd3972b4629624e3c289050e271a3c7c9b50f1e2c12558c5df28f92a8e4b88281152d2a2e2318a6f81de48e2530c445228d2966335827292b7256c1438a4294932514502828d141527ee1c8825e8bfb29242fe90150bf2404a4ecc38925691a4e4ec8693299127668d38691236d272625594e4937b22444ec8bf693332eec4cc828b051226fa4ccc9e7050e2f824c8d3970cd5254e1bd8b9891c32a2c2af89ec911f1324290485b95e60a144c34855962e2c6c50348538f063a32425d13909c64502423cf7509ea3dba0f6d4cb138d0016131865103da0014121483588a210fc8cf48279ee213f48dc48078ae216fa3f1c5c30b7e1f5e2b88520828305042df47ad8a2e52ca3d4c06301011e4e78282b71fc91c9e3938fa3042e404a393c2230416416206cc5ef01b11c9644787270e491e3e1458bbe8f170a1c13d89908e53067c13b472784fa09ec4de472593320a1c5a7470989162c7a373c0a5013e10e2372d52b130519a67fb86f91ff5186e0448fb68adf19ec04e456ba78e097a2b2c0a304ed0f567da83d48a53029433c84ad0fb1118e379952e8847420c15d8f3087d33b9c80b43e78ae221aa0f7c24f0e320d9206cc24b131d00ae41482068013002422f907901b2413c01581ef106e3f6a0f7c02b08be116400490ed089a43ac3e48003034641a4a28804481b300ac226845f001243ac22c90ed078e011620390e88057002422f844d21d61164876802b209e118487890f303de01143118f3700f20f9c06c801300ee080c21191f681b3117c00490f303de3cdc015904f089a43ac22c90ed07ce0fa406c44358cb215dc21d43e998461914256843887cf08cc7ed82c721a10f1e2348ddc877b3a1c951843681b3117c004844d21d6116487684b108d215ac874404583b60f1c03c81a7035a011c038856f0ae203c401e801e8057117c004856521d2011421a802b20d21134875846121e2197403b948f21de118c30d90791fb6082c5c387c90f1614a41f4402b88be116400490ed089a43ac21a846b08c6159487480450c360ef40ea81ef1e6e00ac8798d191a121184878806107ce1a7483c81a30fc2209c3c983e901aa036429385710cd10f9e22f80090aca43a487990790346098c3ee87d707ce082432246698d7e136a21ac45f00121594874800908be1134875866b20d2018402283bd03aa07bc79b802b21e6118487890790346098c3f087dd0f261f5c06c83e70ae2082461184348acb002422f845921da113487584690ac907be22f800903de) (ReplayFast.packedGroup 6 0x52c5358367012a4b8c963930d102a20342d185910f56202c3f285d5124a008c04a935504ce019491b944e875329ac1b3809503be076c48e892f12161dcc23183a9126a205440583de861329ac1b380950612247449787730b9619cc1d4880d10320e0c48a4819a83a1b8c49e4309812a29ac1b3830925c64b1c40a85a30f56202c2ea8925085710245c5430994d610ac1c18910860b29ac04a8cc7060a0a0448e8383071e24444918309120e10ae09989208613077c0ed846306110c1653581df03b6231445c8383071e22dc4678707060a22d423188c10a8a232a182ca6b06ce0254182829908562062663c38914d532d61ff94ce894f013425346158ede1b2418e872326661852657d17908924612642c43b0cb21cfa62bd009057e3f62622c0ad003d1ee624f87b897b3024404485f4821b131409485b302191a2e05c80270d162e8a5e6c53327461bac15345ed8bda17943214ba581c205840814b498e1e1cea500d21d24bd27761de88930c7906161c78184931f00ec072850f021124e632d83bc899f133c35c80f091b7236c9cc40d991b6036249bc8db211d1c4e46d87128867236c219493191b647e2496c8db17b104de46d8136923f236c5d2491b91b64c8248bc8db26d5005e46d80168543236c150468191b61a022f5c8db0bd5244e46d9412921b236c9c6490991b650220fac8db03e9241646d92648d07236c341490391b64db2480c8db263522ae46d88aa91ff236c50048fd91b6263a3a1c8db0e8523ee46d92828e17236c38548f991b648822fac8db2445007e46d801e877b236c2fa40a78cd60ef424780a691ef2d2474d48f58e42175a479c26d04b523a68978fbe91cf077c0ed8f0d1de123961c1810284371f0466d821b198d23660d490fa872b17841ca46998ce21a62187c30f11d123461c2934691670d9c68443c9890a0f22106c20b0419070e38781c2912f00d465a486980d64fca407cc45260920063c292568fb31dfc4ee43c5878a32ba3bec3c51a591d2e1e28c568dd30f146af46dd878a3572337c3c51a1d189e1e28cec8b370f1466a4569878a3212295c3c51ac1125e1e28d4489270f146ac4465878a358a1eec8db04c2025496f421d847608721cbc36f0e950e562f4958a82bf07040af436d894254c2000c60500010d8e2d1926e86870da489343418c4e2f3210cca5b1f3a3f0410c8db6867f43d40048eaa867b02943ec430f812a09ec13f891e85c3166c9dc42df878a348a13cc4491c85095e017943e837f07349b241ab9f86410c1078df0812b06ac0ed81dd294e0252088c52b1181025604a81ab04ae0d8c25a40958356044404a955f04f20cfc24a83631191025608881ab012a557c062c8ad0abe232a04ac1ab0222025406281158aba2352062d41b03ba076c138819f0eae0edc3ab85f303be00742f2801128060e2c08186d728a9025608885c50356095c0ed81dd05c204540df80c5283609c43b0866d012a4ef416f8908837f06ac08882e1022a0a340ef81dd20f60cf4832411583ba0cfc1b181bf0132071c0ed81dd283609c43b0866d0eba069c0d693bd121a045418788dc822b1dfc1c988191d8620542c6880b08ce11941ee84210a72162449b89390dd204542b442e18356044417081df03b60774a0d923104e21d74ac48916867f095c0ed81dd246224c2170c25703be0a3417092c7018a244c4bb892d0b26164447383871265031614680c485c307740dfc36704b104460d58257125e0d8c49d866f0b96077c0ed81dd2abe506c13888c504f21d843ab875d012a069c0cf93bd06ca242c48a839705be24741db836711b224f40df8775072a0a64835834302210b7e1cb81df03b60774146877d038a41ec8329047067e0d0416f82e110d10d8e0ed81dd24610d7e48e830991aa151c48d42798356095c184827911890c260d582570956125c49742db9fc23fcc1588f0284f3124c45e4257815e1a1413c41ab94d623e447f835f04ae23940d588f70efe0d8c48282db11ea56cc09780790612569a1b1c2570e3e241447281ab07220db44bb88fc86bf095c47285a511fd006e00d95b284af23fc1af858d04ae0d8c47c85a30b1e241447e87810e1e1cfa1b1c35f071e23ec482435f912e23d45358367071e241438388f3101e221495c890284af24041b182568697462480182bd21c50b6e0ef81dd070a0d7a12bc6dd035623dc482825711ca0de44798815101a1ef4400836d11fa25dc47a8391280e0b6c07982bf06950db60d588f70262166c88188d085b706ac47b8379037604bc0aa807905b5095e1848905112e23d438381ab11ee0db4480877d04ae43e440788852b6605d404788f91166198414687231fa60b4c79750f9920a06ac47b941f038a22cc04795b284af06ac47b81dd21f2095ca0f50f9a3aa225c47a8707035623dc1b6877d101e221488b87228dbb1b7487c4257838a22cc0478256a1f317cc2f286d691f7168c47c48f3835623dc9ef88d0912f077c0ee838321f11b76480836386e2239444b838511ea04bc0d588f706c61df446886dd113b01e4ad9489786e223940ef81dd06be23d4097890106c606ac47b877d04ae01e446886dd835623dc0dd80f702aa49fc40793dc86e30e3c5354363835623dc0ef81dd06ce0d7c1b488f4835706ac4828349871629aa0d5c30911f623cc1b883630356))) (q (q (ReplayFast.packedGroup 6 0x6bc29c51f38cbe24c28f5d1eb1c8e103472f51eb882a106c8d451d58e2a0d928c4c75b2311471e4988a68947b150c51e51898cbe1bb28c2d51f2a0d460e53980f715b544c65c08a68a25f1c6ca6a51278f021a82090c0130241449607b956aa22f06840d880caa20754f410350fb883e549a87cc4a707e9438e35986db0bba1bd2847d06511e2052283dc8c511cd41aea3982a69d031cbc74050658192031c0d94a07940e03dc5424fd79ff63f5c15f8ef89fb33fe47ec8f54a08f4c743b2504385e61da21a4d25b0691140628084e6a02b139c28291e0a0131c541de50038a3614f20c8c1910dde0ef27b9d0f505763dca38cc71907793ae675f8eb908923af2268c71309a13a0639a87689cf757647bf4e799cf23a042228e7a8fcb13ec27e84f723691bc63788f711b5a0ffc7bb46f18de2105c1fe8da48de3368c2058f668ddb1bc437683bc8c8319043f24fd98576436a7d9c19116f53e3628f932a824300640904f6d923e1cfa298c04d0a613c3670c841522493b7e3ac87670d413b56335848c9d9f1be49e24a49949216f2756c1e30f8206cc47c88e69ac7358c6e64137840a04dc47c81b29ac7105480a4181834e067c0c04d618a461d926afd50b1abe36fc20e90129abf103c2088dca9abb05c40b381b29ab3303c7814d45a2620b4c7a24d2d81c62e2a5e0cbc12305348e11182211c69343e80284171b793426175945c99db0b2c8044cd5918a081a474c0e3003d108e21188e8998f0b1c1658fd4994b1d543b086a498f705240d94c5781ce048260fc5e704a5303e16382cb205d26ee4cb827b13752ff612d835304bd108e16984228c1318143048f988f4702f401687a30f512fee2fa85348f5300b43d44bcd8c9e1eba5e2c28904fe2d4a576c28115d92f061698f5e9717235c1534b4f8e261622591c35b04a52c4613e828716952b661cd878511bd2af616682cf1e6128de3b48739073a0e4250cca19058e0abc79e4a199e9a0aec86a49dd828604fc00f45318a624dfa4a0c50d196d24f635192f501991ede76a87b7216a10f4853493b895a48ca49ac11701e1051600c81452476162a499d06918ae3bea38bc42f0e2e49ac241492f869a47ba495c60b2a0524a60258047036503be07786c31a2d24961ab81b292472df47d9889a8f43145ca1b44e98a6e046408444e78f42139c7c684ff1ed9139e27384e91ee91e863d08f92924301cc0d94659887210dc32c8586919f032446745cf84da573a215c5cf0855129e2e784a6923b173c4ee49158b9e307a488c5cf169d04d62e78134921f173c5fd490b8b9e4e0a483c5cf164524162e78c0e91e3173c58846bf8b9e1afa359c5cf0d6523b62e78bc491cf173c75644038b9e100a46fc5cf2919235e2e7935091ab173c9e648d38b9e4f62467c5cf120903a62e780e89197173c9a948c98b9e3b7a449c5cf112523162e792c88e87173c3a148c38b9e4982353c5cf0d4d23062e7922c8ed3173c3b441b38b9e06ca202c303080a525450c48bf825e1c1c95848bd84f609f44dc48bb8b9e058435348b98b9e129c1f945ed95b217b245bc3791d8522d69269244916317a42f0863e915b17a436d489d87120ce240cc5152965173e2e78a6887c708cc1f147e592b225542a2895c8f57002c9c9477984be096c12783908ce73b3c5e08323146d164658e8591162917b62ea8ac30b222af22eac5930b4e2ff22abc227044a53ea2a9d5870aa323fc352421b98f6086a2a7c54f0aae293a24acca505a6565a244c4891436157c5b144898aa2154c511442b87361e1435f43a9860637bc186438d85020a1c577437f91364e8a1afc0db09de13021a4cbcd023214d208ac60d0ca5044692d925e8037076c00d85ed142e23c42ad88ec818b1184853401b822a0314abe833306920d7caef80572afa006c04a81df003a0774008811106fe040c45880f71de6098c473437f94d60dfc1c683a886bf006c0ef801d002210aa1a4c0110036077c00e88df0912232a08ac49503b6077c231801b0692045402b88df0a92235a08ac095022a0a041af4495865a55f2062c01b03be007400888b5018a234c244c0570857533c6638102818b0254487890705020ccc06244219d163b0415e8ea887bf0b4c79942e182620b82088ca6b065a22d4088838b119d044600d81df003a004409986c9116e3f547ee81108753233c09988b68693232c456855f11890316062831d0646235208ac1df061103160ef8065a1223f0415e9074803729ac1b380950be6179400d86d7018a231449e8349123a1de403240c58be6179436b801b018a0d2408a40c58efe29ac1b3809500ca031200dc48500360ea41ef88c91276128449543df87be12ac93343df918a127c45d43a98cf217cc2f291a10dad0c266db93b11bd9006e184801b0752249424a89288753122c250892e86e3118c1fb4309917a006c45d848911890c16262853484cf3cc478f82bd1de90446081842280cb2274986401b803629ac1c4830514d60d9c04a8065117a231445c85cb0ce61dfc97192c7102a20342c6880b26aa2e2c2108371119e167c2c888bf118604f44bb8585116e1314088941c80cb29ac032826706120e3c4a0430994d60c241c7893286130254535836725c620543d585d5101610aa133ca6b071e248a032c3090752019448381db03be118c1af40658ee2) (ReplayFast.packedGroup 6 0x37bc90c813904b52d861a0823505552d262049132827304e4555d5430aba5512518c7810d42503411d8931a97245aa2acd153226e116c8a744d586820aacabe8559010e023453485f5146218ec31c823503c61f0426a8755194a1bac49d80c703ea37741038015121f243c1828764921f021c04685f520ca03244988761011e01d4847824f23e51356046808717424fd4027945d1202028c26a81f48ab303342568a3104b619ac11f82ab068208d46ee869d090a52bc88b94a1158a55f431d8a690eca45ac182890f0eb63b7c1278cd50016100c41685bf0332550c2ae855894ab29a43b28b932bc2154a518c2ab068208f2468ca7514624abc53b43a9849a0d921b5ca4515be16a456542ab868237bc186836b07520aac52a808f0f020e84969937125564b6c12a80c917d2188c8288a27002a18345a4908e85570ea40c68ac506d61e0449d8a5511a24b6c78b8bed17d2289c00a860d0c1e0aac3d58cb494cb0e1412943a986d61e0497586a114ca0d04555436b9b660ea496d8be9002a188c1b592d304aa4aac33d83a106822d8434e8643026a18341564b6186d60ea496d8ee32abe02340438b6087530ea452a5149888a4522824d15b227611448a74bff81d606ca1b5cdb3019a445c34e836b0c1e20b412f825b144e190c00692db11de237a1b5c3411bde36cc066830d184612b42428ac52942295496992ab1e2e2ffc09c836b2a8529566d98341257e28be6e989a88ab3293c5178a550ab227ca76fc24b25a53246ab883e10d493226644845b08ba3242644cd7108be322209ccb5f027253fa09fc13f20c92aae55589a89b670d0460ed32f13512bde5868af715fe04cc5874b979c36117c7134aab9b662aaa553caa706ea0dbc5cb4aa795660da45534a458b5616bc60e49cf95f22cd4599813316010d0676f83350682291497a808d011e18e4199839b0f0a4a4c0e7837d139e1a6c063922d122a1a9c9374a4586820cd40668a450c7218ec11992db222e2b14256869d209248b412d866b04be528419981cf06fa4d640c388b9122a027c129924d263216fcaa1819907ae305a824d04106650d0619a904906814d8e3a08b490b791c063b686c90e014cce59a837b150d4b26520854b179d4ace36988fe948b291476fd3290665254e03c8edf25ea208a1a1c34312a549362f7865b25921da291ed45d04712e862fa8536948b2e84959436b94d21d941b5858d0bda13142c2436b8aba156c1b58a4497430cd45d0904906660e6c3c281cf12764bd4046808f14d21d9491e80c70d361a9c9169600a47b55cc6528f9f0a71478647f924ca09302340438c13281a08e40ed8ddd2b752e8619a8341019a12b412d866b0d3a2b14a50911704664b6c31c8333245a0e240e7837d030e4d6445c8915013e1da412985ef0dea4c642df80cd095a096c33595b3090a1d9491e89091742066401d8c169743156c5d04341866a0ccc0e7925906821fda80ac55d2a0936469998bbf0a490d06a50834104710dae1b58ec297432b0460394e51741363680a8d8d088a364280ac45f088e395a6edc07304a52b3e6ed8dfd2092083c7e744f1a3c2405427884e68b432b3c2d0535d8a3a03a45dc535984b6061c04f88ee95870f8412d45a185ae167c2d08ac2a6af08848195355923e1da29a9c1f125b54c2e6ee862117020fba7cfd30b247d06460c88768884703cc21149cf939e2bea6ead5010545374e1068fc11b7608547cf4a5b9baa1bc416695d6916b111445a420d94b60834110821f1ba53eae1a882a480eb01d421b408b810a022c00f4ddb9f56376c1058dc8a6a30d4448553478d6650e270cc75d0e7d089e70c8227200a089471a4227844e08c46de4e19a25a3fac1148e18a3e71d6c8f953459c6a101c716534383c60804462c7c111890dfe1bf8462a64f168c9934c7798ee208a9a0c39f11f2007c0d980eb060142b685690c29beb107c6fa53338a4a14840b485750b7d4cbe20293f6a64f16bc54350ad9bfa102c856490f921e31941de5321863e0c641908a44a63f1bac804523d823248f298dcfc521520af483c5315873a06ca986c8a71be54c1678284eb20650fde5c082ff12360134036852907ed27164e29305083a104489e53059c36103c7124f83918203a42904bf19f062fc297cc43f1db14b9e2fa88f925912d8665295ba887310e42464327864e29023facb610fe9424e84984151be14b8653492df8be237742314a0d940a0c745064b3b941e0c8c59d5095a12a37c420b9092a5af0d3c83252cd9f8642541148df0a593187c37a52c79e460b4c84c52bd9b6e10447e24fc79b6e3f1c1ff8fc4a5674da419952b198ca081a957c13314514a960198ef48c0718143014d599bba45aa607cd59181e0b247c3529f882a10249f7528387d21054a6752798dda0bf293bc1ad0cce09da937d4cf082a4bd41f4526b8dda0c02933d397096149962f88332a4c70734a4b52618de629a292fc52d0ed1493632f83bca443488411a523d899214d27d5c221042a3eaa265c4cb0b7d48ee46f9278a46f287cafb8b6ea4631ddc3b68c308f1b073c1cd878c9063181c30588312079241e306872d120d1c661b287150e3148b630686b30dad488e3f28f929dff01b42414cb59dfe32d41f452218c46239a908c6b30d7e1482904ca6f105140261ce87691187230c80451f98ec6)) (q (ReplayFast.packedGroup 6 0x3a8e7518fd0941b4c84506831b06462c32846c247072141269638fc28d5f038c35744cb89961482822c93905513a8e7968ea185a6432a211c5b90a35099e211826688833a8c75084411d4d3a8622c843f1d413a8e75190b1089a42f2220c4412169348e691913d07f6450a691c407082644ca5f0c6351a462f82585cd2316153f8e2e193e10b7d3eae8fc8190952f296476f4a9195224d6c7534a91888a3eaa544ca9715220a245444fab889a3a7a2a7c54f17e13b7e743900b188d2a5e54b8ab49bdf1e1c92e4db3961e0a0c57a430f94c20c3a65accb52149216e6d9885a947328e484686f921212dd65ba827f051626725bac9e904fa2dd26d9cdb304fe0a2c4cd4db396e609f44f3485b90b62cda6b0c68304ed35663cb890c9a4718cc3188b0c952f2a2413d8a9695232a2413f8a90996b41141088fc499231d841804c1398260b3415a8f3e9827439415d8f6097533f6c77e82b71ff92d2e7968fd1057642025a3d023220e0aec7be4ad98bfe088c5f54ac3850e09f45a88b4b0a9a2852467c19d02f91e8e22087a285c7031c46741c183820b8a537c605061517562d285d491b7506c46d40d98bbe03621cac5ef072907d653081f491fb298447e47758d823eaa38bc775246119f633e871694c3557c00d44d98ae2141c2ef843b0032178426c48c583c6231252bd5e12b750b8e33882e2920b0e8448242e58eda0b9248bc1df122d29164bf8b168917122c25093db14ae1534605497d8b422914565478b8f1625f2518c2cd059e3d5a21ec43d08a2298221ed14b087a454a423c4f314611f963f2884686570cac8244a558272006c8f04a3189f2488a4fdd0a91f8a0b4c792490f981e5062424c1b722490a8616782b91fc50a7e6918dbd045e401209cc2a102722954424829f26d204e40468087121d0a7e42482a1053e04e412a92d306fe29a2487c2a1053e3294487493d88b642e249dcb4b0a8a2d42487c33911db0bf4ab488f8864b0c941944889873e1da437681dd2b4a29aa424c1390542295406642f9a4f2076c17c45298b16162428385c28a03096c49c8252895b0d5c12c432789d614048d742a1853e04e419384ad248e19e46098ca510be2124476889b25560c9c14f9247027219e460984ad194a14a442f884911da226c95182491dbe013c444862103be243c48082a101c61834823445388a63a9c9608ea288a7114c84f845f2179114e22c8453214d243e19384ad256e19e442f91a113f523b631082ff1702046c1fa484985d60bb442445599c4208847f9432b8ab2113c22a913e864f0c9c09c88ed121d0c9e09c832b010e077c04688f911da503419348ed91da04e4195808703be023447c829f073e24f449d9064927b0a7c19c878525260df48f788ed265204540e7832b011e02346da8139010e077c9ea80d110be2b6405089090cea568c15081410c1e358249dc18d067253349b448ed865604e417582ef010e077c04686a3018e03249a095c7073e2eb496d829f06721e1494988ed06fa2ea249cc25b069a097a195c139065628c489847e38cd6096a195c29f02720e7c17782eb06724b6c3c281cf25260df419587e30d364d643b447e382720bac96d829f06721e140e7929306fa0bb456186a08657324412d432794620bfa192c327064a0cac5ee432996122ccc1948a088a7f0bac1fbca1713510a7e09c83f71272023404387e314d623e429f84ad053e304c652823306010a7e25695870a524d4c609863904b22dec14f8c468a7f04e497083f70fc629ac09c832d073e481c177853f047218e431d891d123e1ae4967453f827224e404680870fc629ac47c839f127a096449d90650d361a741ab853e927724e43f183f7127a09643358139022a18e497a808d011e36d4177832d240e29ac9ea89b5011a021c47c808f099a05041f7893a927b04e4aed83f68aeb170c2df85750a4124eeae389008fc704e41fb8939011e29bc2568529182624ecab9893d194a08cc3c08301022a494c3f189b494df04e49708cb5070a1e045a383f7127204e41cf82ed14de419434d853e996b04e449c83f7168e023c196839125c20e7c17692d6968f0fdc49c8139073e561cab98ca50d4618e41198301168e224c8d0938905421ecc0508016968f24e409c83f72ae6329435182330602077c31c93d52b0e0954046808f065a0e4414f829d11fe0ef448089090cbe005c9428b4725b12d862318a68969f48e45344a55895a4b8249cc93902720fdc1968a55158b481c11c4a6f8272304c3c083850d4247bc3d985f094ab24e460992e1027124e6ad9813907ee0e7c31c863b019a2b1412d84ad0d3a4b8417788d712721da2518cddd0be1246eab4891a87ef295409c83f7011a021cabe88f9073e1a8c11d940d20ca07dc17e80eb12010fde09c8a55011a021cabe88f90c7228c42569247194a0fdc9fd82fd07ca29bc4804a55819a12b4a578a55047650346ac4a55819a12b4518c139121f4c2c2f843418b16141c5a742ab870a47bc875413986820aac09c823489ab4bd411e4139855613543c081392ae6295209cc2ab068208f431d957d09aa247c0f187c102721e0449d869b0ed229a406380c903c61f046ee8087011a17d429a81b301da243a09cc0cd06820aac26a94af14621a6c88b87812afa247c3b4863b16c204e4416800b19aa3b7c8e341398682) (q (ReplayFast.packedGroup 6 0x15650f805515dd23f69518ddd11fa2b241384c7998f23a72955c1f104714a4e2dc8184a4f32ac4935833282fb067c0be525f84720ce2928c4710969491e0d2834f060148c6a8a8fcb217608a46fc50c39f9e430c1148dfc884747bc62184231b6902ee20a80baa40344e490084132447107c71f5201a272469c20a8e5c842308441678e6d041e4182108c2cf045208446f04aad9c9210748dc4343856e3c0a0acc159155a0d0a361c6c30a35128e4f284a3186147e62d389ea8e2f1c5c3b8877b18691a1e3438768988b02a46224b95955e0dbc5ca51e1a3ba46ac20b8e60a2974bf48a543a58ce20e928e3c8a30a6d40de81b94dea273106c20684191c89414e16682cf1ee92a16006943c8d0f23143434573a0a615cc92f8a84a267403c82b820f1c7d062630c818882af01f40ab50df9ffa437c15e91708d834e9436f86c127ad3a7647c8300963b005474e4a858d7e135a2d5ca850b5a16ac58e4a85951a16a4542434b8eaa0d2a4bed2390a790b5e4be82d686971d6c3b0819085430a841a54acd81da2b3288ecdcf057236e2854cf0505a240ea81bd0a92b3d0a861509037056a4472451c75b0ec21d8c0c840eb81d60a9a22bc457114640bc1688f02a1cf111c22f91d09223078c3e0817102ce24a4488432396a20c8c50a491182e2059c48850e182722e6687086a28b171c4c2c54b13962e2e6458950e1a27212c27a1c5a11e86300a376c42f0dd93cd687082cb05663cd2870cf650562439a465c8cb226643828dec70b0e7546ee25381b3117202a400f51b58f023db28d9c30d19ed46be8de83ff23492486a5b85d680df01bc49050e191964382671c0e312150fbe1f783f10bce338a8cbd1971b1e104c6c55197882a107c7664f6d8272006c7b65181923e49428bad2751f65452e23681b28e3b2c241bb8b3486b30d6438e4051823a01428a4d16922ea11148c04eff80ce3bfa54bc077152d44fe0bb930e80a302b40285135972e361a75fc5b51d0d127624e84991305315e62b91351481315e191831b17b92c1e5838c5708ba117c8ad4c579d7e116c75e492598ae2492799c2b905a23cca89ac31d14e93ece7d9913508b6452282fc0ff02c2129c00f4fb3a27e456c221914a948b04e400d8c47263e2dea517cc5d1f651c263848a44860f28bc11a8306945f08d45174a7d8ab629f251ed2c90aba28f2183ca6920be0c1a8c4c6d10da60ef286dc5210a5e436a89dc0910112246a89ad13b089244d28aac8f101252c1e89f913b08c23ada4ffc9ff12892bb65768b06924f249c10651479c520b4c6cf5141a2820b241598db8a283385c1578dcea1a304e4a2b83f484a309440494feda1a23fb415e9140a287475412a8360a267093c1de4c6588da02c25a4cc651692386a4ffca05050227fa586cb0d05022bca128c06d04a2197a898c21f04563712894d12f0b7d435607f890c92ff19ec46d43ed87da4b62384c97f0e12260a85ac4611d752d761288bfa90ef21dc0f0443d887a44fc5ae9136a11311348a34dfb9d220b2476e41e99b0607a46fd5017888642d238ec65b0e393bbe09c864497cf37745f34e3ba02e43526e9c41f1c752fa609c84b08643188487c4225a4020c84777909884332fa410642139f9637e41129088841b08646e9820d0425445646f83bca1eb183c96a4be797020fbc5f3862905fd43869a483bca1b71484292852d0999122e2458a4ca0bf2e04917905f061941b6007882ca0a30b3c8944ff9a2c63fe416982bd1eaa1b7c86d5017a2aa0af47f9501587ca3fae91c8ee30a6614d4315905098cb10541fd8e1c924f249c0ff889b040204746324ef385663efa6a2cd451fd53bbe1648fc295e3039c1544321a402421218fd0152a390c1e53489a9124e0c7c1908306908f0aec86f45cd9de62bc415d82d320d913962e684e509ee44523f2c8470fc93b2e88782bb20552f9673f82bb1d5d2f0687082bb1ebd228e1678be488af2f0480043c991460f2422b448b8916190222bc457236611647654ed19d560af47684eb1a3760af487a4e999dde3ac474c5011a02e4042892d1ab21e30af48765017a36a0af4878500581f603e44f94fdb85da0d3c0d9493392660b3c15a90f69267405c15c8fda916722cc4994bc3a00a2f0c1bd8aaea00b0dd48cb48cf982640120b9c1a5119d05a60b9816903652ca624c8b28860b0c14534510782e2515a082ca6b02ea041286cc7130b0d42c60b78165036541de3b0918897ff177497749df855255e44854697a1623bd2281c69713be288413d8a4289e3007c073c0e717fd139e4608108864f13c42738503064d277e14489de97c32f845044fbda72e12ba578caf11f792f8675289ec96172f845854ff78be20cd2753cf531fee0aec86c4ea5940653945074e7b80123dca73cce791cf6113422f8f689d3f096c846825e874f523c2f783a6998f56e435c80eb81d6039c98a82a49773331c7e08f2105a64242515c5bf17710c1e1838a2a95230b345484c7b87360eb41be8c7a818b3a9474f80c521453a96752845b08ba3a9a752d0c508be3a92548c2bb20ed271e54889c6a1cb13cc27d8f2a963f0af48874a0b963e282a83acfc11e420aec83a47d78fae149285cc37d188d2c6658c84a5162d3e967d284a1093e2612663ccc71dea0b2479850b185a23f52614c1cb185142a615c82cf1fc1) (ReplayFast.packedGroup 6 0x239a852c7570eba1cea6ecd3591bb1390604f893e9b1b10542098dca9777027c5dd4d8b89c6390260fc4bd2871304e535900b183e162a594d4bb253e304a591cd8d1b152c6671e90a491b32ca458c407380e6236432d8b22a51b0baca3f8d1696872d0c34795eaa443488411e43e987d251542288495892a448c81e82bb1f3120c6418928ca68b076c027801e915b17744564ab7956e1da2993c35701cd4c3679684171b35447688e82b5059e385a980d20125df50bc57d5011967250bc4044847908e3ff2605d0012022105c605519f88b61e428b9d1731c26103c7035173883a10448794dfb9cc2371415e8e0c9b833e7c57d4c13a976417c1fd8dc0943352f46e642db94320b6a467cdfb29fd1e4e6098793119d01d62bc8074a1cf439c226919e9f5f36fc20f90128d9f04e47d780cc8bf717ec367510da5de443288cce151b9a0af473750af9bfe10248574dc1a232370288dd11b25ca10248b9511fa3d20af488f52e5aa4239b28b9d01b238a0af487e511b880e107c74291199c120af47285001a066479c15e91189fc304e43c64c4f9272313c2804fafab42032a7d3c901295d3a1620f94c097833e9c7d7844d1d090d0e5e08fe10686400281ad345083e3e462049172968740d47c882bb22352b5e56b8b42a5b32cc458b8661166903c60d680f1188947e68fc89e2a55b093c12c4ce3a012338a926c1772b8147de0ba95c0a3e74974177900a83cb26940f2899aa2fb113c8534acf8b7e2b3a0f2c1e5130d229e98688a71b7e082c6eb4e3da5b2546213cce4704f238f27bdc45b088a3dea6c5ce471c7a11346c550df803213245d04349a7460d2278fc2b51e3d41660f893969f87366c82c8e02926724cc86f4b8b8df24db2548cf2315223f0a32cd36b1715161632c8584a287058c08140b180ce02c2898ca191e060ac47f05129a2520e42708c281246d302e6e48e69057a38422acc5c50b92172c6054213842644c42ac4c0784fa2d42572d3af15ca301a895d2ad072144369ab8e649397169c2d289ca986725bc4b585a312e92b5646282068bdb4c9c8868a8c8b3316642f68abf15be165c56a44cb8996170a4cac8bd13292b969d78ae50b4a30ca886c5a5166903fe07f8742a1c7088c1178d94a11f44348be82b5205141469f289f691770a749bf4217914627f415641a9835222ea002c217000917569e588a28b3317542cc47158e2a450a6b0ca611ac135163a98d449853023c61448538702214a06cca6101b123a60ef88e891bb006c09c88dc826f076c09b4ff38eaa438a7b2c0c9211d3d163b091f286831c4c1a04eb58cae4932483c733120d3ab60ed8eac9177066c45d4c8580da321230ac3770c2935163ae935082a7228c36f82ac82a3053c0a981511ce933b63aa92e49463040407f801e92370e7c980414f9e8a44ac0a78eb491931bd446442b985723efa341c68323ed07ee3cb81fb0ec2246a3a1c1e30f821d0a451c8a31eca28c46768efa94630b141618f08914735145188ffb05a23be2339c7551145155662b8555094219ca79ccff31e720b1416490008b5716ac16b49d3a6d2274a7f9cf3920a23fca9b4c6fb0dfe477256bc5a50b1e2b5a867cba10bea4da284cd099271d3d9616382c105923d9279acf35219d15ce2858572a1334e4479882c321314e4616282cb1e454e3e842909105a23c82073c0e705451666ad48598a71b106420d8e34a0b30b4c6db4d939b0235fc1698d929f2741647c948e391c60e429c5c28d2b01476e8ed86f923ad4e1e3ba959b20f511ee23f889b08f54e0ea939455083a533a793cd9b1e5a102c793537fa406007a356c6ab0d5a41f29bbcb4f06654c2e0f9930aa6e707cc48653719bba11fc618536d9fa245c615e908087c30f8424144a399b2053c64c449f8946127c25089e88903311424050b79eb20b4c8b84f29988a12d2277d36d1e5242dc277909ea24b4494807536da13e1e447e5536b873a0a8a98ac24926294da63aa91c6a6cb436c2e1535ba46e19041428a66a3c30df4152509b9ee20aec879413f873a04fa60dc3af0f0d2ef647e945c96eb10548cf4b399672105460d4b399be6102484d43fd87fa3822556cb7515ea2ce41428988915f4784556840f082239b216cc2d9115d23f695188fc81572ef405580af07e14c7e7b58f85082e36a247ec8fd1bba1774a7146d58a121b5282fce49057a381a826cfd5209a083c7014c2d82d6417a601c389030516666018599185926864d0931f13c548de91b95f90ab6288a088c11105494d6610a820b1b894d4e06393e2a693188430f916a9e7b57d429249919322311a5e0cbc1059a0ad479e4dd5942e0bac99043718f5627f41b8426fa8ea24541378dd4a6830e6c19688e791ce08e2990d44b04cd4c7e4b989eb29ca26c24d0d2db0abe26826efc0b91bbd4c561ee8270a61709b448652ef845e088c6e4523d865a48f24d0c9e5134204cc4d652db929225744a5813312bd2db6145827d16d915ce35f8572a5b308bc1118dbea5af00a40198d94a5a71eac10350d5a9fa0ce2852cfc5214a08a46f944f1820243520eec1e30f82077413581f3049213c2964c0890122007a963c2eb28e94b0615b8a911f7d4ade92a92afab82037c070906498630f9491c945c95030da45404a47ab9630c223ec2f3066511ee23e847b015a291a564c0b91d35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c72081850b724a2c33c8781071e01e44118321268e4b3a190ce41030a16e49458079104605c40b380890cf20e3c53587110e1a10d464281b309062f641904c85815e51c2473d05311cd061633c878109860e3c53587410e7e0614306870b190a18840c084829c8338640bb8d109c330e3c3c08f6d0e821834513904106720c1a706c5b90ec921de30288769bb70ccc83a4c0d981a3dec7b784491ed1376679d84451e6d2076199801706710f3e40e83ce9ba3445c0424cd5805a514ca4c4cc18f0a4baa334c6690dfe1bec81d4c818736032c3534b1d8bc2177458e8d1698f3496ca0593ac98974e5c5f64c299f7e440481f4be99bb249ea5ddce4f1646102420a9191089a3b124efcbe9095d15960bb92b686e348e419a41a9818e06a483240cb98f230a41cd80372942073ca5785d101964964007800d02724ca412f825b127e2eec5588335075e0df42f385ef189615944ef8371223531e61cd803724b200340429007156224fa614c037022122061cd839f0619091632882448d330a0c34c888125c52c965928cc11901306e12d856b181709341c84bdf9a321e44a404b61a10e1e447e04ad7a10e3f04845909109fe1e4255bd1a9233611248d24aaf88b640924c3c7571c311b9609c898702721b922e9c6210ba52a4e34e864492d71da4177891492631afc0c884da90d32a4c4b58281155d1e361f585388dcf104c20a8dd08c573ee424181a7033e06b497b907a8b9f42046f682291f7d0d561aa8407083e39422c4ce85215e372a2b2c2f3156d100e9cb868520850d6e09c89cd246e09fc5334355a38a102473641ef82ea4ada0a0c93f066504461c4825e810b021408894a1295e05040e781b3013e496409c8abb127d050608880850282526c04f81cb265a04e412f825b070642da0a0c14108e60ccc0888085046607bc09c8abb0a022d820f7c0cd02723ef2088c085019a021412f81410222041c1c48333010a5284a5781cb0ba24ce411c82f303f24da2088c0852b6652bca5081410222100c99c809f14610446042825b047252840a0813908e6044499483850666481c2e792ab05e62f7c47782531d0216242ef83d70332550c2ad8ad718150446042825b0272306c11c8085295e1e34199839105e60d54498876881bf1da41798cd4810b0504047925501ca037c0f780371b6a08cc12c8087010a55cc9c08139097a2aec97a835b16c20ccc0e7927d0ba204442438f9f0dcd07be0a0808501be00dc0478db5270209642b281cf076e49f40f787530bce0d84a374565a7020ccc95588691dbe0cf4970408581be29ac0a08037018e032495b81a9036602142fa8a6886b74294961856528dd037e0a0817524aa4adc07280e101be0d6c0e785d10c5605d492a80e5003a1eac2398037247e2fce5fd8a688dcf16142cc91af1cb518ae93e823903de48f4315853b14d10d6e0ba925501ca4dda1abd1731c1a443c20b90ec82832fcc12f8bf3028208cc09c84bd1576376c1ab81cf065a4d9c1db87570aca044604782590b7e51bc80581110dce03aa1abcddb028204e455d84bd25ea2fcc119808f011a09641998357270230a49cb946f06b6245c0288a689853050497a8139097a2aec6ed835717e6121c22b435ba586402c2df4357810e2fcc535808d066623e40a082590466031c064935920ca30a41ad83570e761d5463c4ddb82822fcc97a8741011e2d52614cddb15e232442b24bf398524ca4614838502822fcc06694af046604e412d8991095e4e5c12d8139097a2aec1998253002600648228463060250bc3b09104985305045f981391852073c92c80cb15763902614c14117e604e412d8ecf29363c5c614809f216f2aec1294ecf82822fcc09c94af04660e4449c8333280a18f43078b5497e72fcc0478ecf26522d52767cbf3011e3b3c1c28b549d9f021c046813902824a5c19988f9157612f45f98233011e0e4476790b70eca4c741558c91067942de3b282ab25c13b3e06380c915e22d825f9d2f502812d563b2960114d107767c291dd05a640aa0a0c1dd0282033249acbf310590506047814091cf42dc7fe41efa702073c93e9340828308e40a09329240e050499481dd0472076c9c0833303ee07c448089350272099cae98c268283239c0f781df03ba4c8c11c93812ae603bc5aa81cf076e49a42e887531212096433581410a3e1d925aacac503dd2d0e2ee85e120d5239e0f781dd0472481c17581cf24fa4c9a0f7c8b303ba04e4991938104aa021c473832d072207bc897836524ea1d7419e91290b322d5480094551f262d0c76748e783ba08e419981cf24fa239c91e862b14ad4db66e581231e094da6acc85390a79249617580ea83bb08e49b481cf124a48f49b683b70eae4ba40e7932d011a0774459536d924a08e49b481cf247a4cb4196936b84aa2ef2993c3af270d24969b4832d039e08e449294a124b2032c12f892917760ebc66a4925a6d20cb411c80c7264e09640e7892511654c9e0639369065a073c1be80e72a5142be204901a9beb42bc2038df4924b4c9c0738349125224929b4cac521f743eca674bdf988e3a1c1c28dee948f291c5ef5359810e023c19988f90aea41921acc8d706b21da2986d30d1e494d5e3eb8e86a6a32c8c0918e78a53f36140048e14a0ef072c36746ed8dda41da37ac52d0c521aec37a48e7a702) (ReplayFast.packedGroup 6 0x32ba3d8c32308921134772844523621ec4a0a91e68f630c8c2248f8f02170b4c06dc0db0646112481940db864611148098323087e40ac6e58323089a3a5c01c80db01fb14540358177255e042a06dc3231e0a113474b83c3106a178481d936d2a460f0c81d932b0a0e40c435580db09fa009453485272472130442187b101fa052c15382a5293e04fc69b4835889a48d474b432386463b6423091cd21ce20d428a83d92966474c61d9022906b0c8c76c90e708c247347be9023259620d2191ce5516ea0c8c8e48bc71efa408c995851923a635340f78c3b859e45e25e3d023282a20d616991d2864720d42428323178e4caa616c50726552f1e21f883508aa47341e191d30a2a3df4169902286470c8c22c92f886470c8c7704abd8ec22af2557cd271a59159603585648f5f114455745f3801e437a150c5f305410b8e03582e28f1b1d843d7438187024a721d4c6ef0f1902a60548bc68287050c1d446838ebe3512102c2050bd2076c2ee868303fd307e329927897bf0e2463d4b95a47a08f258bc0371859254e0358952957b1d8c7f947278e4e32d2137d47704dd2a9603592b695430d9c96042a18bd20a821f6c62107d92a3653591bc919718ec31c88ca94cb18ec1ce838522ae3db4956848e94a31e048704a478076143c9784491827212421bbc74107b228ea0a8c085065d053e1bb8b0f06ea2a320a6c151029e3af40a68f5093c34cbc11e89a8926f028c6b048f5814607d21f9c5370a6a18a41f948ed88e623a2207cdad081e368a472c2d323711cf612f8a6504b5167e2cb859f1ee91c361758ede8cff49cc49b45979b62165c2048f788b2f3cc47cc85971d0636c4784868b1f02010c20d8f868b2f167c7ba80391b62489c2cb459f882a36c22cbc41f1f2d13461308c30889f0abc2ec43378c4218f2191c44d2391012e0f187c128ae011c0258d5c85431bac2684275a55209d43868206846f5174958421b88b6405a0f6c08908e5079633f832283832ad49c58968835f5194a3481ec80d701e40f28c3b066e520410d81c100d606bc3b183a10736309c5168536838301e40f28c3b066e52040e0821b99fa0af467a41c1838205d419b875f0ece1d643b1839b146d070619b81c103ca01e461d82a083831d6419b875f0e7a0794a40880f1a3201ac1d0839b046e165c0e08a47011e16bcad541c183ca34642cb845b089e0e6c1d0806b101e52043ac83370ebe1cf411b839f04361694047905115422a6c55c81c115c5165e0f28d19101e13cc5ef423793c20b6410dc59f0b461e420f2c3b9035e1d8c28795e280d70e6c03581e528621f040f1823683cb01ac19b9421043604e43e0839f07420e6c68f81e5161a46ca035c80f02720cdc97a8d19290220c466b87c90f9a000c43888e50b2e04e434487c111da4fa46b88cfb227e01ac8e78cf091db1f046a88d4919f244fc02f806b19d6098ca4848e5a2f631740ba82588b2f01e4a408d1919ae1f344388337106230ec34485971af60af468a4597a7d2116c47a92431aaa317467943378b2e0e7c1cd83370b2e0f6468c8415110231222cbc39f07360ccc67345919a7e094a180ce9d06020234a574083805e020a2c7c58f166a165c58b458f8b1e164245dc13b0d820d72055c0ab279d038607091428f07021419c43b58f060ed245ace29057a3812409c085047906468e381af03210ed60e783b48feb038c47293a48f971fd48a990891d751ebe3aa82ef0cb10c569b7831486d32e541ba836915491cfe8b3851a8b17525c0cd858a86970d2c299470d8c7208f2385d32f0c46083234fc11f17791a5e41b86f92801162e2c585be8c6f181445a88968bb3385c2ec841f2241176670b85d9081243fa2ecce170bb2106c88945d98bb243dc84186371d66385c7f4804322121a2c89146378bb24bd487b45d9882a385a2dbc3e510522ef22a7c5711d0d134e5c387af0f96176431b4423884639b42098e488847105420f91b886ef0dec1bb8a82843b412455e86968203108c0808a57071e34440478091011229a410e8e0d14d64d7c9fa8ba10b6e134c264854f26f245d22dbd345060e12e210ec18514d2344404480910846040452b838f14d616dc9af898706564fd45d0869f0a9e13245289345242a08722dbc5b90b6e153c9bc92750879108e0808a57071e2ebc3a09271096214f42a78423102629ac048808902ee2e8492d8f351e6643747ab42979702226c14b4423a51214f2080d04f02024862191c70d264904068278a57071e29ac3b285b9175e1b4c9af8a0d27f6307c0fc870b0e7e0404048808901fe23b4a74801e86370c8c18e831b144504061c785b926be295c5359293241e040417e88bb0845307e89d920f05fd204ea7f881304b905ce29b8a6b17b205ca52bcd11282a13ba435cf4b21a60aec7f844ef871e13ba34fc7810d3d154e8529126830b0e3c0c284ef8e8234440b880cf02ee49c45d788b3114621ac261c97d0665061630681850c7a188430f838f098613bc907916a89df16e460f44c3830a0224048860d0c7a188430f8a568397072c04786ce89631d54874448f8e621cac3599114830b1e042618139071e29ac72081850962124464282091eda247c31d8553234216e496783d30d6e123c2b787b709dd321664285b91c3132160c69439030a0e3c09c84b106434f549674185871e)) (q (ReplayFast.packedGroup 6 0x1c3c46f47a382521314569478b8592167a3b3c06300de094a3b1c00d2b4512465e28db2862f1d6c46142998922121a0aac0f70532055418b475f801a006431b4739871e2eba323c00d0c8d06262ff818888bb0e0c1a2c24704b10b56031867b14c21e0422e891f0e7218ec359875f13bd055614c836f025e1ff43fc87bd0fe2200c0aa931305aa20cc1a2475f815e07d23acc4430721191e00c93148c6f4dcc46d460b8b4e22da2d6c08f022112ee56089f30abe2afa251c14b01ee4014525445da81a110e031878126aa1a821a3c0630c7204e400d878111260d1a11dc06311be231411d43ef88d20fba1fad52d1b590c8e1918f2c87db1a8c8fe43e1988e0f821d0c4f909f6167a1cfca9f073b04cc570439b80c605ac623899104d623043a143778f5e472c22191d88687423c1a18377201a0ad4876845b22210c5618a840907f638aa18ad165082a38b212bc2571ec20c547ac92f51cee368477d8f6307362e8c791439b8736106c7af439b862a3d643e688710fa21e943e488251ec63bec016860508123d6c0218d051eb90d7600187d500090c5620a8da08617333c3e44257883e36820d8c0a3048e09c4481808d294106be33c83ed1fbd068e123835d034e0c520d0c0fd207103ee031803922a9020e0e6832e80d74fac65089f680c71f040f18063286608d2031c06b01061f040f1839b036212ec1d0872512a6203c4ff8063073a1d9c3ac86a104b6516462380fb186e314c2268c6081f7020c0918c9918d632f43458caa80d70e841cd808300c60e740d881a10272445c323850300d6021c2ef8253101e020c3e083a1284215844408af304c63c62041d42b286633da031c8eb00c6097c03c85ac80c7261403180830346208c03c911707420e6c0d783a1104601e488b839b0f161a241d0839d104601e412d8c471a3200bc10480fb0616137436c825686171e445758cde84af1f04661894f0c6e32ac2828d5481f708243b387590d4a1a241d0839d104601e412d8c47222e346401787c107361c7c0c282570e6e21a425188970c161e443e487d10f9a03ec41287a510e232f46828caa84af095c66f8cd1198611da12bc7c1112e493c4a741a380c6208c03c8d19073a0e8499b8b248107018c64e808328c233f41698cc4810733d415d8cc480c7018c67d8d1900c63314305880f00d631cc01781e10f9a21c4079839d07420e6c22f808319d2311c67c8cd5284a332a041c60b005e07843e88821112a117c3e688710f4a1f24001946b0616095a031c06b1a4e34643af839d0ece1d643b183a10736203c0d1839f0b1a32244188a370296096c62383f509e61e44041806319a10e7e0d1806b1a4e34641fa839f08be11746bd82bd19bd11766938d1487eb31d463782bd19290e7e68c81a3101e01ac1ce83a1073620c41cf81790722096c38f8c4708ba337c6688ccb00c621d43d283f5187d11763c884dd29650e7e3af839d0ece1d643b183a1073628dc66c814b19aa096c6238d488347203c68c87c1073a0e843d687bb005e0e7c66c88970c161f243e887cd000620943d288711ae2068c6778c471a921e8c6828d5a873f34643dd880f073e0e6c22e89c10f2251ea4e0c4f31a31261668c898513822a346518d6d08ba336c40784f30f212a3666d8d771382349c15e8d129383336c65c89c11aee518415d8d129383336c1698cb8930b16b464647bb98ee16b60358822861706e422f9243292650ec12b830b0b5a1dbc1b987bb2821253e6bd82d3197920d639587311189204e16982bd1cea1b7c75447ef8ade1fda3d8ce67083e47923d0d04106711e761c583388f1f1a7434d922c8e4f1cdc08a46e58dca26122cbc44d248913665a98b0f04fa270225dc78b245e1e3a207d31f129e4c7c20e840e87eb008c3f743a7873e1bcc4494347a36a18ec2478a8c8647107c6cd420f82161184107832325964702191c0db02161164107846100864b2c8eb420f8216036c2308459068e0c8c10783a71db647021d3c0431db6475a1a3d1dd00864712191c45901b60b4c81580432035083e7c280431eed042e0858e96828b136428383db001a003c1d3410b828a3b8422a8ee50216083c1698e7e841f051477084551db63b920a2c0db00863b4c2048d8e81b70c8c222844d01fa3b343d880db028a3b6c73f414585a6042e9658eec81fb0c8c222843f01fa469c68c87b101b6181408591b9028a3dc401882cd05760b1c8b690f3227a095435c906f041e03240638af11fb603aa107c6b902f634dc3ef8d1706761c9c877414582ee4abc3d0410b8646111407e80db02160b4c7b8410b8646111421f80fd234e036c68c82cf03de45b207ec323087e1ec41e180fd23ba036c995851505a63e1207ec7b101b6181407e83c31db64cac2cb850723c60f0c7368123058e458491a85e101e60f0c736810b01660324063879d27e22494830410b8bc212ec07983c300720b349f8918d02f634dc04982a9028a0e142df40fd8216036c30287b101fa20d491a932b0bc213742838f8b1b5a083c2939239068e1aac3e48839285a130479f80d5054d083e6d692350bba32e401c83c307ca0fd47898013009201341078d5d0126204c4e648358f6203f46d687b101fa48aa1a3c027068e078207ec03901f91ec6191844901b610fc8eb8445236211347728d6d0f620f648f381ef059e) (ReplayFast.packedGroup 6 0x2e1c3d484a924890f6e21983da879f118455543c587b234a2185c3d9000d0b7e00382df18da0f141ec8c7c85bf0f9c18584dd000e172c289850d1916321c7c4883d10560b7c641856719250b7e16f856886170f9c65b800685bf010c63f84091871001e16f830b079e31b400382d318e10f3e16f830b19260f3c0038425190e1aac24b84dd0a2a412c64588390e42220c2fd9459191d125e1dc83ce86170c2c1e792f5000e125c20f8cbb05a6337224bc007061630f41698c4086170c2c1e792f5000e125c66e82cf03de349224bc3cf25ea125c20f80070d560f3c62f8c6309c61be4825883911063b6c7f78c5a892f0f3c4c7849689db28b469e449786160f3c97a800718b235a46b3840b1a76010c76d83b91a8e359426e84f4884b263c1e7c007084a125c1e79176892f125c1e7c415079d125e0038d35084a34c427a8d2b05be31f4276849722f605d42b24497800e125c65343cf879e313227ac44910990f3e00384f9084a316c6318007079e00d462044ed884a13b427a8c4c89db13b418582df082a31f465380c9018e00dc99c86a68acb332466643cf8c0e0f3a2b1c45b155513d623a8aaa879f116c1e7901e88eb316c22d8c62884b109423a84ed194e159418544ed88ea001c24bc2d3199901d620a83fb18be3144234862100ea21a223ac30b08ea105462a83fb18a2124e23489de88eb10546318427888a2aaa212c2df07cf0f1463e43d5884a206ca7b43c5882a30e2185c30b05be15a400383c50efa16c499543c5882a1d2a185c0070a561b74579830b0efa116c80f8851103e24ac2cd430b85be15a491a860f0dd2107c3a542df8616001c29583c50dba166c1ea849309ea21944288873059e229415e82df0c4e24bc33743c58616001c295859b08ea01e4213849707aa124c16983c5057a142c1f3447587aa124c0a284970b36172c30b882f0f4e11341ea8493005a0b4ca26847507890f561ea877d09da1b742b185b18a2a0f14169859a8ac713b436e859b05a60b3c1e294b305bd13b623085b087ab00bc276430b95d60c2c1e8c45f15550c2e00387990ac60f442e4898f07aa0c2c0218d3d0812316a185c30b15d6171423086cc8b930514283928b1a9e107c62a43d18ac61e641858aeb000e0f446a3904b107a213c4328d4b1db60f5665682d319a50f462b18aeb0b921714021929107aa277c21883d117ea118433e8d3d0a3e5164421467d8b9217142da85b310750f464ef867d07aa57841a583d117f50f5694583d51ace2c9462c4843880e35ba41dcc2515a2198403e8c210272275a366c6cd17dd15662e585c50ab213146044563800e3334575830b0f3234ac55585631a5e118469880790a9e096a2b1d04b05a6210c41d8ca70fa6211415e82cf05922e1c6838d211a36082407186830f1a158c37c8d331526191434d87688ac717242e2856300b631323cccaeb089a2aaa366c5c70b9217145fa84c517f111d60a58a468617001c26e8af3061613e423a83b91a610c2e26e8aeb000e1e6427c830b1db61b346958c9f0bde2a14a4746cd8b961804366430b89ba13e427e85cb194e4a2c0a28c9b171e32b4863830b19511e6658b84f90f3113b622f84ec962f137476d84fd162d2d36226845f1a552c962058d3a962f0f546594af389ea001a575cc6315d634d420f8d750c1e001c1eb8ce105a632fa578c50f243d2bae20a8c6290cb118480f44278ad21df430384f9088e109c40d88648f33138c69743e787ce19ba25fc0ef142d0e361c68b0904fa2d32003cd7d19ca001c69c841518d11096222842488cb08840f0400798d2009c3028aeb192e4bd46bc82290f32119497a8d790b96171c2e488251072102c6a180431aae4cac3278425085a137422480071ae612fc2838d6a95d731a457584091a852bae63484650086355c3458cfe8c57340c315470d84664aac3864ad39c4e388422c8d8693eb0a8c4fa82a495973ee41f04ac1a8da096a373c6e7158210242038e449583374c8ca4abf8ade1a92546c4a7247d297e08c890094bb297407b8aca9497297c2ae8c18946f06645554a1b96c6158450d49f78ede4ffa4f9c139010a19124e0c2090c8a285a483c781120d261620f8f9487bf3f5c1ef859f057617621efc2bd07bd204e76088131d151dd6175877482a303dc12b406380c605423c7c0630f1d139e03184e684eb018c13a478380c61e0a037c06300dd123e031848e8353018c0d4434b80c60d2a0f7c06303dd021603180849263018c498496b80c64e1a4a9c06312d5100e03184028c57018c31540df80c6037a1acc06306b1253e031922081cf018c073492980c6338a48ec063162d1a1e03186868ae7018c2b9491580c6452a485c0632475241e03193469207018c6ae48fb80c646ea478c06315e123ae0318f8282d3018c0b448df80c642c246bc06326b923560318eb49187018c74048c180c6241a45cc063242122de03190f8912f018c7b2489580c648b2449c06320c92206031907a90eb018c494413780c604da434c0631171129e03184a69067018c48e482380c6245209ac0630269203e031890a9007018c47846bf80c61afa359c0630d65174603185d08ffb018c46f47f980c6235a3f8c06311a903a603180e88f83018c47d46a780c61a9a3ddc06311811da603187688367018c0d947af883e46fa387c0630f02))) (q (q (ReplayFast.packedGroup 6 0x7261998463285e305a0ccc199095213842b7863b08fa09442c881c884a315bc31d8639041204e400d8781123e04dc8da91890da22afca2b825104aa008452a85d31c9e159ca5d41998c7618e42cd83c903321a742b785830ec9166e27089b50b2304e4ae087650b0f04e400d8089123a410493244e1860e00642708c0d201a0b1c7d944e1860e00642c3863b09c22afc3c081c889c30c1c00c83c709c1161e18380191369160e39f86bf07cd12a6254825a89db1d5c34d867909d915a609c801b155e0cf449445678272006c344871f2312192443b4565804e21722acc4f104b5154e048803c8a6f18ec31c813900361c4c48f85ba8a572b247ea44fb8ff2411227ccc3309eb272c4db89e489e32dec32e85010d8904d649c813489df0b1c3c544ed957e1a94ac887b686ef0ddc55b44e1a9762d2427082c707f7368c1fd8da489c3105420482c71ecd137e90c8b48869753fc55540198eca006431d8be304be096c1a59263292e0df4534819d033e11cc3d584df172607d42c8434b8272006c27084ed16922bc401d8a6916ba0d2a276c13900360f946ee804f0cf2137ca2e84f10496091c339875889c352ac1f2921909bf48e4497882881cb117c3c8401981ca04e4987801901ca495226bc139261d039601b863b17c604e400d817502d6058443a8a690e8602245ec825901ca4824867824b046d06461f283c7186207940c844ad97ba0a044f144a98c72183406283c9033215bc34e86b316f5125e95e8fca88fb241c36c4475a7162d9a217cb0d050e301a1f8c221042a3bc20efc3450e49028e0518a8306de2bfa051c375150102861019367014218341f640a18406028435c8711203a24dc154801926960962050c0a104064d9c05183ed0d721d540ce81df269220ca051c20307e2028c12c43f184064d9c1f6d20724bd028e101936702721ae40ef890b28721ff4199833d2312195c3b4405180a2277a050c2030d7202844788cc705da12b40d940a18d72028c10193670272077c05083ed12020964199920706720a7455d8238814724dc051892487db080c12f43eba48229ba14ec019053a094a19ec2ef05ee08d2155d2750679080e10183852881080e1f582030da614f2101c2030d721b6c1c28c4305550fae91c838523dd0f465e7855b17a50f1683682a88737112c2308e5684071ae41c282a9001e0eaa05ac8c50405001e00380b4871f001c3e14387800e1d421a1c00710cd09ce399872d0ed109b611e847d0471072e24283ec830b06149528fc4830b00d40188f2483032a445508f1f1de904de080929b0672061411c8181071e097c0b8809104b215ac277872b0e6216e41e281cb003620d4025827304d609b409b87c10ed207c455e42738406027406f418194ae06141c784ef2536060412f82590672481c139950f070e03fc1e8427395560ce4199870d07a906061f58185071e261c8938a5709de072c3da8273272e09dc90581810736310c55584b523fa0d0a1f5c38f078a06144c3912703964a6c8fa43d5a01a30341668a3a87a70f4c85e917d21890f4e1e9909f08aa428a1e9c45112790f469bc946e878b06140e583c50f022e621e2c1cb0972295c0c289d0868f429425883470aa50c2e135859080e301c443a823880e3543ca9b81b300e2319209bc26b026d07b65da823c832f45747fa82bd21ad063e8a7915b0d1a4562082c4710365022e1f983f080eb0bac9a1404d8c1a1acc1de4007800e0fac0454007832e07b40828c5f0c42001c306874b009a022c27d8033031e18f432181390412318c3c883d508ea31542e9910700e907b6209808a832f065c6288105882a022e0cb818f000e022ca0a8d2881170f4c62683d3199a107c699804d02461884003860d004a1df419b86430d121a7434d8d350412237435983bd0c9221dc38f878e809b063c003804d01165054653408b809a022c0c7816b020a001a045c04d031e07b4003808b020b0f643be8aa5031d022e045818f006e001c2e585c502ea05dc535891d2852139c1858d2f0efa34c423884df1811022e0cb83c5000d013602683d1031e001c28880e5011604140b591f08117063c00385110d6e135c045801b01ca508c01b819700ce311400f8559009213cc2764105831e001c28886b709ae022c01b810500d205840494105831e001c28886b709ae022c00d80370366186c2fa408b81ca00dc978810502c205ac0458909023a06ca026c3d1082a104c1f58497085e013224bc139032e001c62f8c51066f183419b44479862521c9a2404d806a065c0c78c5f0e963144310804d0ba631541ea8c62809b004c00d930f009a005401b816102d623ea217c4e118b10fae20a8c40832f0fec0cb83d3800e184491a818e87a3105461e418f8b8a550c1e8818f13bd0b7e03e8aaa831f0f440c782df088e117c6a9846907f635021e8c2df031e0f44295418f94d2063c0038611105a004400583d30a2625041f5875b0ce64a442c38583034a10bc1f943eb831e001c308882d002200341e985131282171c2e285370a66069453685870b0a0fac3894433a4721b5c1998bff0d6a1e14ab186790ed1063e0c78d34884b183434e87fd0c850f9e5bd825a831f063c4ef877c831f0b7c0c7877d08d234a40cbc4091899063e6958b4d199a172c30b882510de20bc3e987a70e9e063c0cb87450c0a) (ReplayFast.packedGroup 6 0x96c3358bbb2516007c12d866b1776008409c802b0c7618e400d80ad034a0d042df40ad8056008418285be8043007c12d804d04be410409b80f1005618ec9bb87650daa24bc2839282803f18ec91a80f1009a08cc0158139003600840b381710122410404480ad0176007c1998a8b285e52ea05dc4a7297502b60448091158205c40bd81670c7648d42b78139003602ec00a84a70c6e2bec34e88cb269651bc3b485ef25ce240c05689de817702440bd8089208204dc31d9235046604e400d801f066623e45458c1f20d21abc29e4021827202ec2b580930042096469b94570c7648d4078804d046600ac2b7863904121a240cc8785065a217c394934d029219644ef819b033e2a5c24186f5182629242df84dd02fe358c5d48477204105fe0bf8520833303c4026802b0332170c12c856f0c7618e409c801b035e1a743c788b90a420ef4127865b02b21da418a852d285d06be6528afb2602436c36a843283330964078804d046615bc31c82090272006c3c0891f14ca0d1c4a9899108fa05fc5d48415143105fe2b381739ee61054a7740bb8272515c31d923501e200ac2b786390412006c344825502fe066457d94bb1c9e05cc34e860529da1f3443880bb0e3e247c3318649077a3eac12840bb8c7648d40268afb0d3a04e469b856f0c72006c1c890090f1a02ea0ccc02b009a03c431d92350272515c12a817f0ade1e14196837d104602ea0bfc56f285e05fc2e190db0e4e1e3c42f912882ff50bc2b7863b0272006c22191a10ba63d1205dc63b246a03c4a5d8173057602ec608417387f610542048f6681e300ac09c924d0c7218ec026825f0ade00ac11983d70f5a05e4078869d0ad220c410481731d222c8c76e8cb103c21f343f5841502fe4ddc2b98bba82ff1a241d1829500d601f474a417389262ca20a4c1390036110c1a9876881e3096c65293d52342217c2468ed51836153c9cb84f0809b00ac2b7863b009a468407886d501e201342b7885f23424f540cc81490c7648d4015817f02e6201c9ab8ac082e704e431d9235029205fc31c801b02e616fc26584c5077a29540d7824f04aa47ec0ac914882ff170c0b9c17b114503c6026856f234232940cc81490c7648d4015863901e214842e187c702f605c40b988b715f503c6026856f10be46840cc8149005618ec09c80f108fa01b491a86d71562194c21d92fd0b6a1c540ac839102fe3c32078c56f10be468491a813901e106466188afa81e310f4329817e809b066431d802b0ade18e409c801b0d3a09d416a842b0d66013418b80f103ca247ca2b8235032217c4103442b8056066416a8275029218ec91a856f0272006c290842b08860d1c12a8f450a7910ae015819905aa09d40a4863b246a00ac29085370b290f866ec8f40862f00ac0cc82d504ea1a7431d92350ade18e409c801b077a0c5c078c01b02ce05c40bb8ac10122022432d824b0ed24b9c11a894f1206244419e80f085ab1a7431d856f0c7204e400d86bf077a0b540b381711582196c125876924c2253a16ac56f0d3a09d416a8139003618e431d86bf077a48d418bc3170cbe0d4e38985be862f04e4a2b82550cb6093c12583b30ed208d410386f321a2056418a42d58d7e18ec31c81390036247c52a82550e76142423e42758d3a15bc09c806d046a012c4ef846d05aa15c4a47854f0d7e2b0413a8d37100e0e9c26d42d5846a01b421a8769027246b431d92350c720b5412c8b7b0cba1acc82342d58272012c00d817b04aa09d437685bf21d616f20ccc02b0ade18ec31c825b04be0664913928b036a141c00682d516f63a1c21a8b850b660b6c34e8a2f14d10b6e12f825b194a217c846855885ab066411a802b2516141c16a8ca526e24b4216ac199244e003c31d83d7046a00ac945850704be06d42b786390d3a13ec16a82db24c60c7c5348829242e0f7a16dc1390036162c47142d593be1a742b7863b0272006c48f81910c5629a20ccc25f0056066424688cf0e6e1e3a0ccc25b00563a1c9988139003618e431d825b1d0e1c4c5bd81490ade066434e8a2f04a322e429e419984be04e45af91a110be0e4449c817f8aaa0b6a0a4c019060d04d63b4833d026900ae0cc92f504b618ec1eb8251046a489c007800b251604e401581490eaa1d4c3c0869d14d21e8c74387cb0aaa44c43298c0e8293066497a928b244e002c0078251046a00ac12f825b001a15bc09c801b157e13ec4ef84a902fe06940d38353029204f41c8918105aa143461883e08293069c0d2863b0c720524743813715961e3c1f2873f1052131c215417f83324a2c913800b04a208d431d83d725ea096c007802b0ade13ec2548abf13be097c31c8139003619fc0bf8317123e460416a88810a1a2d3a18bc63b0c7204e400d878f07221cfc18b824f126112a655f89df0ade18ec31c81390036066c0cf81d10cfe04dc743878f09061cfc1f286bf105210ae0fa8206805715bc31d86390272006c3c2949710be4c0c27d819b033e277c3c7867f0e7e10ac0fa802b09b509460cc928b25ea15bc31d86390272006c12d8251049649dc1de8b9314d109460cc92f504b6097c913800f001a4a2c31d83d70ade04e41288785065a217c49f900706fa410432c848511aa1e3c39f84c50b32533c6ef89a084a3066497a825f244e096c119800b0c760f5c9bb8941125e)) (q (ReplayFast.packedGroup 6 0x111e97a825f0c1e0f0434e87fd02722f8c416800d25ea096c93388ee8887183c21c860f25ea110c1e0861d0c3e09cc12f44438c1e0f044f984430c1e20b400683c10bce10ec97a89df1f721cf2221c70f0971110630784398c420f02219c60f15d10b6e16984ef05b5022e238808a885718d48b740b5816a285a058c58f162a02c4597442581b647921a8c76906a2203a1fdcb1304c7167459a85a9164106265318e6f207a47a4866907320c6009c020826303110fd616682cf0b3d0f9e175936a87af371c20e903087a30b2422742f785ee03aa08bc1171f4d0f0632183a7803218f21c7c13911624b5449b438d807215ac0494347947a299c146864086830f9411a404d80320132182c82914d10b6e16d9161083e38a216dd1631c524bd47608ffb21221a2c204914d0086451206ac347071a3d1c06a92cb0b3d03567aa8ef91e420e347a38d9f01aa4bd416d8e7481ab3d541a383411e9a0e347a38f53060a39d461680d4871b10546cf43878fce0e1a1a3cf55068e39d41e78f50868f3d441a38f470ac63d521a3cf51068e3d2c7aa835388922aaa1a3c3411e9a010c7a492f5080e3d4a1a0c41b1b3d03563638f551b3e167c2058f491df23b2477c81d300863d2c327932b09ba3d3c35583c1007217e441c88630c323c3ca5c83e50a4e130406a8446862f191c52c43059ea62aac226845f08b23d2c7a38f4d0086101c7a442fd8032109216dc68b08123d2c7a48043155611647a642b988722aaa017c2cf057100a60178029006a360216ac2d509de451a16acdbb28f2365213cc48d1555082e1f88d950416365a13ad2f51271094687183f484973b5455542058606081411e83030032498c5064205a08228320f4c72b0e621da20f2d37d071d075600c86a28393429c41f909c835f0e344dd8982834f038c7f341a5803208e20cfd2f30c1a1e042a84199840a285a0bfc17f13be1a1404e8eee82ff277c237817f16710606479809c82ff04e4ae6411da95e047452f417188d6277a058c5a31659011e02380b082cf439427b8f24826b28ec5554051809e0142078c0f1082a104c73540f1a36e107c72340bb9b1a3eba054c41f1b05017602e8019015202ec33b87f701e217c4a8640f5a432348a078c0190c5a08e205dc05d003250343518765047a08e405683c71862342455580bb232e03c407e91b7082a39aa078c413083e36fc82f850904f102ee4a0850f21f502b653485f12a1245aa054c05d003201ee660950e80bb26a40268a17265e0cd42f88b7d0fee0ce2026c9a9009a08343b28a6906720cd43c285f124724e14231862123de190c90d860d10a61664567404d94d2289c306860f00ba226c5be804c80bb0d24594404d94d21d947f584c50992289c307860d1dc64bb4027852d0a5e23f4983890d049247bc17e931725062f7c01b825e80330064555402b84be096c1c18179188e28da010c4cf0dad007e49c8390803318ec31c801f0056008400c83d708a6271c026805d0d3a4e5c5348a4504b50176015801f13be1f8c220404d8056007c34d867908a611043b19226804318ec31c813900361d94534807b14d21d9402e82330056007c31d8639009a489c00680210eaa1d4c34e844114b2096c12f8b7b0cba3a1c28087a3036a0a82010c76500ba0134913800f001a08cc01586a513be4e5c12d825f11de04d402e823314d2118c00f8021066501763b2863b0c7204e400d8a6900ba01ee3b088ff0cf2559202eca690eca00ac00f863b0c7204e400d804d244e08d4005825b00ba1a7403d83bd0496196c48d820680f71acc5dc405d84b629a465293d508822dec74384c70f46144c0f4841b217d0136015801f0c7618e422989c70d3a22e41f3402b8eca18ec91a802b026e29a400f813900362f645c986d7009a08942c3821c809b05ec0ba958e805718ec91a801f00561a744f8402b827234dcae0802b14d218ec91a84ed003e18e400d86a511720ef40268a65074e203c90c8dda809b1e3c5aa402b8c7648d4276801f0c7204e400d878510be22e41de8021101e0df495640218302099c1c5878e803f013411980a91896007c12f836704b600840788303005616342b7863b0c7204e400d805d0cba3a1c2a780772172514439e871305b606d401e90cf00f6156c24c85431d862f4a03dc07b0a9255ea03dc3d113ae0a045b2405d81764a2c0158513015a03c4a6780a90176489c005942f0a4e00ac945850709ba144c056801f04be0d9c010804d01e247b411983030b1a0824344841b02ce2f040ea804102e2048c47b81390d1202e402e879b0f3e1fac14a8ec312de231c07a807a82e339c4783844d1e01059e8f681490c1207843e487cd10721fac0b380b9052a0e8c0e441679cfa50b4739414985760b4c2ec40bb815a007c0788e791d222c8c20a801f01e202ec15d8e7a81770aec75540ad809a08cc0548c4b003e097c078802b0e4e02b473c8e9105a63b72056d2272516002c006800f285e313caab90448153007c12f80f1009a15bc0548785065a401c1be88951046305a054c01f04be096c078804d046600ac2b78139003602a43c0891f14ca1cdc4a989911776489c00581c88153007c12d8021009a08cc015856f0c7618e409c801b015a4e5c2df8713015202ec32e85790a020ccc444926b0d3a2f2205dcbbb0906069c29440ad803e) (q (ReplayFast.packedGroup 6 0x8d431180110b06019215cc4a904f300ec008880884973f146db84171fa1086661482bd209906f601b800f001a411449c8501116241649d241a7925e146a082c4530b0e271a032c06507a23bcc7ea40af803208f2008c011027202bc1258219034e00ec01b825f037a0bc4175827900560ae400c8181224e07441c882f30dce2ff408292de857300ec005834a84f308640de81a7015e4c420dec011034a02bc19c8218802302bc10c803b006e097c12d801104f23a7c15c9397060a1914460808503790c1686a8218857302bc10c82792622069a13cc219007600dc05781a7001e0034005827905720c141a5d2ff11361b9a182c219034e003401b80af0076004400782790572092c119810705e61b9c91c83c70a1628da179c3e50dcd0ae623189bd295e0ce41b1823884f34114065c5ef0a0102be10c81a7007600dc006832d019609e43229007015e24fc42d8aad15621b2421140af843200dc01d827904be0eb41d781a70196092c007800d0966100c057939705e20ae40d942798432069c196824b007600dc007800d04be096c1be82790d36308c49f82f3189617c2179c37d04f249dc1d6878505e609ac3b4890505732f7c2c0857b146d09e63c286a11982573a125c037019a08640d3803b001a002c12f825b053609e40bc824b075e24fc08392570572142c17882f32bc5092e12d825f049624e4123830524024c041198462860b0dfc980424b84f20a6c1c8825304961cbc39a8402843308640d38b810856525418289cc84330d2c18281a70432226c1f2933b1755086610c842b860a12a21a5c305006e003c215834b031a41121a5c4b706961a8a25bc42b006e0d2c066830500761c9425b83f9138a357c47e82c9048e310c45744b7860a00dc00788b1208910ae1a581a70076002c414930086970c140d3803b006e28342158be708d20d2a215c03b169109e632e8278860b08f40d3823503e200dc00684470a020c1210cc03b0dcd069e01b803b08560ccc088810704b6086425b823904be069c295854f04be0ccc1be838b022244e426e82091342465c05d80f10172039482f454f806e00ec10c84b70472097c3d68a37073e0a6a2a5d45d0dcd12de01b803b0856086400c825b0a5608cc25b9397037912de223842b006e00340a042b981b24e5c25b82b88a57032c199442b843200ec01b800b046a08f431182070856496490c84f6894b0f44252442b843208f400c84b9085512968a080b90a5612661598e888857086411e801928ce086411e82350c46006425e86df0b0600ec01494d88433002c19a89a9043252521e4c5030aba2752008c011001a002c5188764873f0f1c3734363846602142c1833317fe0284a02402987a238ea011c029196236fc0118e8e832f153c0cb432b86562aaa0aac15509710d867718d5911350a6e1e48aaa8533006419c41bd896a092a0d5d05504ae0b4c6de8fa1042a06aa0aac3b101a3055424281cf01a2029414c415586c205542d681bd2652165414d8aab06060d8c318863316650d8e33093fd26660d8c599429b86c2055424c81bd065a16b41818561171a2b740db80f706f60a6c12f837d17661c1c2cd88050fe63744363931285372b743b7932900f202346008ae50cc2228414d8bb318560df48058db504ad0d8624c81bd2652553a0aac49902aa4ca409c8561186905562d681bd027205541bd8ada82ab06f40e7813902aa0df41db825f23061d4c0468257174a36d41b04155893204e42158209065a0e7c0aa85af0ac22e44a758bb686e71c1c3df8372873f0e7c554415582720c0c6028139173e06dc09c80b302aa2dfa215c4a508562aaa252c1bd02722b6a215c595037a073c09c80f7094a02946408b31085630ba252c1390b5e12942b08bb6894b03dc0db833502721c1c1b987bd113e4ae459b89c10a96377417882f327f112660de813914e606f4994830309320cb425243638cc21dbc364859d10fa1a543a383628b3b1b243a6874911161c02252ca4f14ea29dc4688a290c624cec3718a1f0ce221f224cc1bd265204e43228a4f14ea282453b86610c6a4ff21b1c87b0e4506f6994859d06c60dbc0978fe1037a052c09c871700f215749f292a724fe2aac42b849908510d8e2d4855d265229f403c813906f6156c53c8a3514a612941b1837d0cc24a043638e8c8b53097c1be855d0ab628d22cec59d04be0e24035459d811e01aa2cdc12f274d165609c84bd13e64bcc46093668b23116c700458f8576366a2c5c4bd25e5161e335865d1229134e30284d28b0718341e045798ec21bd42414573a16a454a2b8c2030ca510e64f88df9083e42ec3078409087115a610088010661159e02783e2887310e48554559a8b227c2053c0a728b5045610181148aab041c06a45519cf22aaa2a7c30307a23ba2162c2c50586167a29bc9990ac2256a286c3a7001e489c5a483e5111e1d9227dc623078113de12d84f1955653fc5af9451169113b634f83e489c3361c20a8eb6899f183c1e044cb916a36ea1d3c4a90c4618341d344c98c1a289a260c1370db112a60268644891b058c0b681b281fb03f47ca447d806a4b5a019c033006252d21aec35d0f9111de0db81b925b5113e58392851f65111e2f385df0781110e3fe83c088670134219405794f2015c4f344338866183c22183c10bd2111c36b89f30971) (ReplayFast.packedGroup 6 0x1c441c2873a8053013401482330c8900a698181db004610cc0268645005207dc0de83e510522eac9048939120212e20ded3a3184e2ce2014d45d09bd008e31184cf009a12a41198afb037a07c46ee847f1762178447e86a926061c7c0a982a504aa01940c1802924da008c14d8421193e02f418891eb10963fb45af8691124106f657d83e5095208cc026945d037a0e145d541bd84660f94a2e8829009e377412f8259088e51bc48b81bd114505ae153912e80fb01f40b542b384e60e42158d1ff23a90a6688690c282a30dec0a8421d9b8a39841698dfb0dbe36a210dc6f30a7103160d5921d0189082e50b847882cf43940b390a2839307241fe8e1283930ffc20b90fc838347f407f41aba166086c0e4419f838211d455140ff86ee2aaa055c019008e03fc0558bed1fed02ae02380ff01564e5c9e78567100214aa07fc019067200640c681390f0a0eb491980ff06fa23c4a9a82a881ff006419c83350f0a48cc970404781fe006419a84470ad60964177801b033e011c129869d0d3647cc1ac40ff803600640c692f301fd011e2b5825f0356011c26b41ab803600640c692f3033e04e414c862111360f0422b821d06721e149198709041606ac16882cd24510a6600c8ff6833f0ac434e819f0cf6006412c824705321ca45f1943501ff22cc12f856b003204e407f930e8563200414c419f803619ec44a80191f69006e00c818d00360ac44ef401b8272006c0cf8320856304dc12f81390ad60e349878259088e1e04158860d22ae4d8c9ab946f1f724e5c2b388b28563111c2218be30e224e5ca3742ab81622aaa131c1390a0603dc544418f8272290c07b8ab4814b29a4af08761031e098c223848f0149098e0e1818f04c612c40e1818f155629a437586f30556145436f8ff91fda114422f802903de204a155c183070a0a92131c5b900d62aac05387370a2e0ed406a831f01ee0dd43dc8a750c6244b20c7c1c30c520c4c9af86d30b0615c40c78139155612bc2348fb307b248d475c8fd9089a21aa0c7c1c306264d7c3698571014e063c555832b07b248d45698573083a3a9a0e1ca690de61d54af740a782724612052c1390dde1bcc3aa8645088e27cc1e08f1d0c1e070c90c82350de61d8455580a7014a098c14684830af253fc0288bbd05c61482146c4931691098e15580cc814f277c053843c839b042c77541bf9b5a02e473f40299c7600a4a5f418387be0ac416482b2827b16841b582d6812b098404a891304e502c6240813704c6120414681830b1a02c409e81cd05ce06fc00b91f7256906fe1c481be851b1204058828d0e060c92146cb1b0306168c058828d0e3a2c243b983931306071423c8329110e20341a186e30dc22be49c28b26851b1d3458d85a30e3a12040c180b1051a2c244c181c508f20ca44438811111a1c043178bad064b4edc4e6428d9612260c0e28fa525b22cc4146871d14e21d2430a847883072c6c05884810b1a168c192813d03050c9609c88d916624b6409e8c03064a2c241d28f1715dd060e1b38182890312044a8448b8ac211e2240c5a511c10ede2af847886f32ffc30f861d04e50666104819882d716bca78837926e9058654e822f044637320aac085135100deae0801782d6058400b887502ea29ac0aa80371462130a0aac15501fe005c119816b100654dc1994155808e05d49a7817502a9005e0238175002e41040aa40178112023c07f804702ea29ac0b58037002e24740d2925109cd005e00b8037076e0cca00bc089011e03fc023817514d605dc0b5803726c228c41998017034a3ca21dbd42712f903fe04787a10972011e274817514d614f4932804701fe08cc01b817502d605dc2749361076e1d5c46d8137065a4d3c53580d1088e12f42c586df1fba51bc2a7848123fa122a2a7c17514d605840b5891d1f5a2a3229ec089123903fe02384e901fe08e2245c6c1206d011e0ba816b02ee13a49b08a6b006e14f42a78067125a3114484891d008e156424588cd206e0d244e645598ab213a40ba8a6b0a9e00dc0b5817726c22424622934d23f9122e19a93a3091515660ba8a6b006e05ac0bb84e926c2153c484892d00ce247429e903706924d3c9ad85588a9f05ac0b081b32b860cd229ec16b02c205d401b853d036629ac19a808911f114f6274851102ea29ac01b8067123a2fca274c0370987509c261853d02ea00dc67684e88a574c5c19940cb9132032a280c6ff08f1119646980e685ef09640ba825a805f00bc90242e186f60b820fdc6bd05ed002e00581fa804f009c23244b7806a159200ec01d0be50a862f082a089473754997449982724d4a247c60d091d0e9614183a487e30fc478542cb962226520d4c03703510ace15982cb1ded0ac62cf85d905620f7a210c42107a2126474d447992ae2cca229c78106421a9436892b288571dc423c44038f56003c47642798976041c13c437f897210e216bcf4305ad09e625180d4828319844fb410581a20cca065cd8b1c91003e065803704be096c008803b001a09e4223800f0412191419c83ad127e19ec93b81051555003e4d48279088e032c01b80110076003c006800b0466006425e904513e2404459c8463247e11c44e18140820b0414062434b9bfa1054851430584da0ce2065c305057208d401b800f001a24e4151904503e2032a182c2b9047a))))) (q (q (q (ReplayFast.packedGroup 6 0x25600d813901e602543b286d30146187c31f40a3812a03440798a0d0eca04140528d22812b006c0e18a61012a07a44898764812b070c53080f301a22834080801b01460ae413c80951226421498483688147070c53080f301a22834080801b02721d94369809512260e3c984949529ae028caf441c381e6034450681010036070c0f482f304c608ec2aa42f381e603445068aab057304145d3423b81a2283409c8263061e0354288847300222e841ad41c381e60344506832913bd04fe08e853881e703ccabe801b027208f419b916b023a29a2079c01b0eaa1d6c11d85830479006e07980d1141a0c0cabe813f022e041415c81c305fe006c17942b981a203cc5068303027e2e0400d823c827f03cc068921881e71d9439c80d1063e03cc09f83670e82163424280d10e0a1dfc2148861102e55fc035413f81e604142428ec30b1a149479e800f020503ce55580d10f0603ca08bc11b022d03ce07982b9026e034408281391f6653fc046808713be0ca4885834114d62f2c5538a690bea014409f89008683032406385b3020a0e14461853111d6225a194c10502fe11bc691412381a2048c1a140f3868203cc15c81050fae03443c18105074a0ca494243a5820a0a321a0c2b9026e04141a080d508e62a94a7f8b070b660ca421b434181a21e0a15cc13701a21e0c08380d501f303e452e41ef89261b9a0f6cdfd0b2237ca0e7c10505720e92068c0d107620df44ec932903da073c242823d17c207bc5d589cc83df11e42af89ce83db073c068932e839f04e43228765075207b430694ad0eae1d4c78e83b1039e04141da86cf03de14940f783a9020a05ec4038d91068212621dac3a903da18341d881cf020a1b3c0f7852087530b8c04241ed827203440f643a5811a00f21c9c4910b4e2a221bcc13913f229ec3058a42853b0a7482243778a2a1d021bac44d1ca5061e043809f030e306a1b5d15921161a3c8ad410586d603443c1810512822d3a082c10506d505860b093fc86d710cc4f043318c6218cc23c421d883e1024107915e833b122c5024119802a04641f9408381b63c5201bc0cf0186020c4d49459047200dc1dc850f066100de0ce83d9010a00dc12f419d87b23ce20aaca6b1202097a067c0c3010606740aa80cf07b20d8c4e940cf82aa263c40c803b07b20d8c8ed8a6926ee48e41d680cf07121fd42cc82a104390cc67f589cc82ab05541b182ae82ab0d8c23c83d903b600ec0aa86a3131e10e4198953d14d20e2410e86eb08e62e8210ec6df043a107c8158b1f23b90d8e30784fa8663435444842af847a11e20cec0830186516411c89a88107030c0ce808317d2084c4c7923105c6183c10481db0c4643d42b482eb0bd63e8c3524083833a030c5f48209042648c4171803b0c46199c81b80e305d636d4455808308c906760ce80c3087248c41098be905c60cc41578221059236a2198c209100243d2157c2092462084c5f48f0305c640bc1578330833b067421c82212462084c6d482e305930b4c730419d84123c0c0ce902b04262fa417192bf205e0abe1759524833b18bc91840c38872030c71f900f044226a208ac00f11d1030e0ce8115226e08cc06183750c424e5cacc827711fa091c82b8e3f00820984104843905c6477c80780270f921f540f582dd23561ecca2490f08187030c08ad00f033a0b2416082af235645a408a90ec8187067489b82e32356403c06182d31ed5030e0ce8363003244dc17180c308720dac19684bd0dbe44921b5c01923e90d8e1ba889b226626a211bc017261d067691191a681870d8c0618085024f0b8c90040c3819a021c1b18e3f06d606749918439047a08d4311837506824d142c1804f226e46ac90481270df6030c11b43759c7e10248c9436b86c655cc9c085d106d655cc9c085d11c7e0d8c04282e3234e08e42058ddd23250dae6e0823c86c710e48078e3f044204e4a6b8eef0d250d6607b8ab2869313945f84343827254fa195ce8704b50a362708b5f051a4832194c46916910c9600b925486430e3412f43138626167c1678d9486270b341688dce862315c476b865281f303e4ac942ef9dea3cbc795919f1e490b8e177860d07822f8c3108bff05c629a41d4834908c6067494c833285c7111c1778a6b0c1a0f0430e8bff091e0b8c4ef831106262aac12f838d03790c4e4ef860d078222b45ff82ef14d6114a188c13901a21914ab9836285df18341bc83c085cf003c35342e38c1a0f0409b8bfe837707140dd897085af00cc77e42a7950609f44b442179b460aec70341c195560b642d7819e837b47f490e83768097484c72f40299556389c02584331c36116c2228e230052387a025ce211c4e2b4c22a84511c460f0c70d4029886618345558b971b0e01b421a82fd15d1006e311801b0781008e25a81c08037008c119879d0035008e00d860f0bbe012c2548019005207c40de825515564a8c90e8fb3087a008c0bf92e8837b096c30784f10097012c0de81f1005106f600d838b1419012e00d838b2431008e39a872f009612cc9518ad48037008c0de85e1042e097c3a082590bbe06f4a37826b214a076c15382d7003612e216bc25f0c1e032448088eb0ec90a9e3cb804b26ce018a0dec623037a0e1490187410bbe42948ab81db00464cfc12f84b90192031c0468ead25fa2774027910a837b) (ReplayFast.packedGroup 6 0x519c1bf40eb803612e2074cdbd0812107c7ff844101a1035e021903481a3035c06895d51c6a010c7c840d7a316036c55540d1a71a45fa066c3cb2bad03261f5887e818f14741a440c593be0292061c047076500fe01f80d70f1102ce2839446814b013435140a38f5e392c2038e5c814301b411b409f85b6035204acecb1f09023e627825b049a517a046c5c322b90216123838302764cf445d817c80c703dc1b7800680a30e8472484fd1b45012e1d08826806f006c066803700364bd40618415009500de025801b006e006c90040378796505401b841f03b9012e028801b0096030c01b94151b520b246e2404b9556018c00d804b04260b8c918404b8036371466b87cd0fd6012c03183cb027202cc21c8127010a56fc043c60d15d102161e594d705260f3411a8261149614240c840638036033400d8e611b8a018c1698da924a637ea031ce61059e38c2028c01b0199007e7f684150995006e53480d1003e1d8400d875500c622543c180852afa014408286f3023a1bac29a8765046a148428d815328ba06a40bc8e9e810b3bbc031c01f01a209b4068801f060a3072028c01b01a2121409c8051018e032404782e700c6021411e932f141a535c23c8855029e2c6c06a85ed014219841b586c90a12458a042c1390c8a006c00f86bb25e6018c02880c70192023c173823503f6060a031c01f0d76006c068878306724bcc1364051803603440288f171d3d014602880d10f06018c00f926101a2041437a80f480c7034400f862f090a04e4031921918ae0c6ca5286f304be0d9c34c8a3c80c701440688783003e04141468b490a5a2932028c01f0d76006c97980d1003e0c14028823d1419014600d86d90a1204145838aaa803f014483b801f0036034409c806302e216fc2bb87870ed1018e0318085020a01442a8408580c601440828139011a02148c18087003603442428139294a0de2046c0d100a2007ca57801b099a28f2043d35115550216042808d010e018c02894af020a0a0c04a812915562c8c9a881230a86287204ac01b0b7e007a046c0510036034474f4087803e006c2e1408580360144a57801f020a271c2668a4c80c7003c0838103003a29a200fc051010e018c028801f26723c5c04f95b6803f007c04280510036034408281390c26097c12d817f072237bc7434085803e018c028801b01a204e4306825f04b63a7c0c3839111de3a1c04282390f0e023492e408580a2007c12d8e8701a2006c12f83912816183419c801b01a23a7c0828139265e073c50694d728522c1c1b580d50b56098c26e8b60803f007c04285e900361b5a042c0951d0e01dc00f85e900c6006c0688139014623d404282532b2a37ba051c0951d0e01dc00f80d10f0617a4028801b01a2041409c80a318f20c3458380a5126e1c2ca6b8ad713aa0e4c0cb40a581a2006c74f81ff0f56060a051c06300a252bc068813905f20bfc20181fd04a60d3484c8a8904c605341628256812b014412d401f80c60144ad994a1003603441de801f0d6e4364743912b04b9007e03180512b660ef4a50801b01a2041400f92731d0e09741c887192712100c291401f80a2006c068810704be007c3c18182811b11ac3434087820a28da031c0510036034483b877880a3018c12a80d10036023c1c880c701920b9c08280510b7e170c894814712ee224c08b839501d50146031825501a2006c047839100a2051c4bb912f1126045c63c4051818e023c06482e7020a26d400d808f018e032417381050db2563c46b85e5003a04fc028890080e70bb46634063811e034400d808702b2018c2df80a3028e402c19982ed1125018e031801b0db204e40688787012a021c53580c7011e032417381050a3a563c074860d12020234052825921aa20742538339013a01ca052c08f003603445e180c701920b9c08280a324ea3ecc1618c0c811b023c00d80d1178604140d580c508d237d2043caab012a04140438a3b243a11a418a4087811e018c00d8a6b010e02342e18509174229a2031c095018e023c06482e700c6228a051c08f01a2006c0ac81472912402c4498b9d046a08340a7406394d6031c04780c905ce021c046801b01a20414042806311f2224c0518bc302b2051c2df92750356303413181b10345028e0468a6b010e034403188f911260c0c063808f01920b9c00d8105090a095c05080a30b1a16642918147159a04d2051c0c7011e03241738257011a29ac04380d100c623e4449812b010a0c0c38280790036041424281390146063c05287d90852215c93f92a709762ae43308575230d02961ac8a408147031c04780c905ce095c068870500f2006c24281391d862aac8c195e7102a1ef40ad8adf150e19841449096814304f4079409580362ac42f780c7011e03241738259049e23c4459401b81a2041400d809506660ce405280a1020203e413981e905e207dc12f81550352224c05180ed0a3a4de2080c0d1012a498419940a18202034404a833301f2076c00d80a103861b4c34092e08387034404a833906661d8407c81f9014a006c09c93790c4a02b2080c0d1012a0ccc00d86d10d6e25f207cc09501a20ce400d82e30471029604a80d106720ccc00d80a1014903ce07c8ec30a81029653082fb03e2045c64840a3810e023400d8095014209cc53581170602224c0fb89dd28e1)) (q (ReplayFast.packedGroup 6 0x435406383190506505407d82d9033e1b242cf80f7056d03ee07d8005013a0ae4397873501be08e207dd415018e0a0c002809d033e065455580eb2ba23eb42d281cb23b503b63648f92818f0654033800504aa04149548019175a503404e87ef018e184415986530285031e082819500d20b240028019175a14a42df803906320ae4063932b126a147c29781d101f5031e0ca8eff018900961c881430562345a002c00525ea0094002831904e60ce41d7837d15f61914171869b101e4a0a012c00505c6031c18c802480670e2c7f1402585724bd4a178645020a4d92002caab018e0c6400286e7059200e49248355004a3a1420f840705a63692012c0db29ea39aa002caab01da0d6c18c8005004a03f47c2804303dd009618c8005018e0ae420f84131b464cac01c89350a0e0dc2002c255004a03b406388fd11362aac08185fd006602ec90080f103c2124c06d87c9083e104c00187d51bca00146eb410395560b2401c9249246a17dc08182d303421be423c41038312036c20f8deb1b9e37841ae94ec81db0094063831904aa285c12889230b121b9c1108223007249247368a1702c22aac15c82c9032a036c033822f04460664175901881674a8c08b4025804a20240598025018e0c6401c92490646040c20f8ea0804b4bd459c802501660c640c282730572059c17180ed02070b4c70140ed85c6180c0f087c910722f6ca17852705c61054076852d13e20aec5498b7906a241e2076d0a12182342a059c0b325ea0852059cdb7083e3f42012c0c7020600940768fd4804b0c640818ef504aa0ae401280b3032a092a059ca1700ce06641758298804b040c18c8ef504aa3ec406382b9057e02cc97a8024816736dc05981ec804b3f141dd86c71b6e09147ce8fd30c0219440eb8ef51f9a1aac01287e10f8a079c3f68fc9062e148450d40259f8a36dc012884110420d7ca7b85271f8e125c1f78fc8857f0f8c14cc2bf1f7d040e15c8319018e03b4081424587e2229c282904c82cf366c20a8f2481db0b8c1e18808818f0c6412a82b901da059c06382c9032a019c122810305c6285c0cc82f101f60eb419c41039f8608a408142459fa63f3c1a98fc8818f031c10acdb703db10547e240c7818e2c6431782e30205031e20a81ed1b36031c15d8fc31bda0b8c25f410382063a8c1f1826682cf03b418c82150696059c1778481140d085610a84811555085618c80ed032a017c12a82731e563f3c83390c50c0a0aeca76907f0f92000c122833b0fbe47bc7c640ed955603b410a834105920a6497a842508f21be420f8e6885334bd414c4341842a0c644da421581da0b8ca0a813d827a107c20a91b0827b39942098e4281db2aac240813d05c6058422d84491c7a0b2407680da827b2aac2408339075a0e2c1be813d06820c64292851f032a47bc4019321299e199c2198221017e08547d440ed845e088c6e14037806e03b2050c037014106ee01b81ba864300dc19042a7806e0a9a1a3c037068d065601b8194838300dc0e041bd806e06f21c6c03707190e3e01b847686ff00dc29b4057806e015a1bcc03709e9077e01b81de86df578496441af806e06ba1b5c03709590da6af083da80e300dc03841cb806e072a1adc037093903ee01b80fa86b300dc26c4349806e1b920cfc037033d0d0e01b91f8868300dc27c42cb806e0b2a16cc03705b10cde01b8a0a865300dc582431d806e127a18cc0372b810c5601b89fe861f578447d430dabc22fea182c03710b50c06af092e685ff00dc32042fd806e22f217dc03723590be601b930e85e700dc96242db806e2662164c03723390b16af0892c858700dc4c942b9806e515a15bc03717ed0a26af093f4850700dc4484279806e5372139c0371a6d09b601b93c084c7578447c4093806e024a0e8c03703a1097601b898c84a700dc4c0424f806e2582126c03712f508ee01b89ae846f00dc4d84213806e26b2105c037134d07fe01b89b283fb00dc4d541fb806e25e20fbc037129507a601b896283bb00dc4c541db806e26720e7c037132d072601b895e838700dc4f141b1806e275a0d4c03713b5068e01b8944832f00dc4a34191806e266a0c7c03712b1061e01b895482ff00dc4a4417d806e25720bbc037131105c601b89ea82b700dc4cf4155806e259a0a9c0371285053e01b8964829b00dc4b94147806e269209fc03713cd04ee01b89a2827300dc4f44135806e2532094c0371371049e01b89be824700dc4b6411d806e25d208bc0370969011637882bb0089008e01b802281af19e43fb40cd84722ffc8818390814f3fec1149160806f2aac01b849b014d032651c820a803738dc08e80d10bf20324715801b1b12045c6f8868f1b7a20dc3e688710b2e035a064c11d0199006e08e81171c6e2aac00d8e2b088a07bc717401b822e03247198dbd00360e341e181770245032671b811d022e03247158aab0892035e06b8e2e8193158c71b4035806a1c8427f80c8823b045c08e825f25ea38ac2b58e371b7a006c555845b088a38cc7178435227e0bf4091c25705a638e208ec0eb022f045c715840d1c61045e71b8e31022e4bd49c68e30822f362422c8aaa820b01345284103a09a3f0c16983f0816b2eb405a410186320c7423c40f9ab0603f2022c1c9008a43ca079c01901e503d616682b71b7103ce1f680ae81db) (q (ReplayFast.packedGroup 6 0x19c09b838300c5019e53f8a830502093a031c05f062a0ce4036806b0e0e11e43648aab0162062c57b82970a9a01a202fc007208227b41db8a86800f11e41b3805f000e01e4082837d00c6019c50489cf0a9a0a5c593406788f21b2403387770abe169c0d18a031d4a02f445f406388f2283c0bb8b3b16060e5c0318afd02260a5c595407988f206bc2af8314800f001c19c406d961e2bd4140817680d72bfc573828103f501a65768252800f017c19a830306ce04141be8069141e05dc58180f7000e044c5e88b2a80d30df423c80691406157c580406988f21db4364806706ce01a407b81a305560b7c45f406988f2019c1b382ab06e5019e0db81b90345017e010847880a729fc142824e807f0044ac6401585460a9400a8f9a806704d413e8a148063034420f801a804b038c192402388fa12dc16b4021866e157c1944005856a3cda000c001113a0004012800500460314010940d066654dc95581a511be07e423880ac8043000401080048047000400286a30043006444e400584aa009400280310042045c95185e28043000409b86d90112024412a8025000a2aac0b2817b002e008c46f85e315624a8c1ee81bd0c220082018c03100020e0c8f78025000a0ccc91c83468063000412a8025000a2aac09b817b002e12540188aab022e4a8cae882d90506168c0764031a8aa0c74136845501d900961c4800080470e24048800d84c60cca002c00d000a2022006c0370002005c00282e302f6176c2928bf1018a06ac1e984691671001697a800102f6005c01c816502de3edc91a94150a3e17746fa84a7126a14b4297801d061d000612a8005000200340ca92f5047237d45de84ed065a0744401400d8002202418c8001000a0ae41718b39041220c40c2821503c21f44410865513e2174c4fd84151c0253dc6fb40038ada4b1a000c003070a041418c82730002003425e82a8801b0b8c9374001800604140008005063208e407583f91abe103c1f382bb06ad000e000800504aa000c196800d04722ef4373400d80060014000831905c600343b280330a49003604c82b901d64bba001c025000600340008005063209541398391004644bc89485990062382c51586d8806344bc55582e3003200c426d8523064e0b0c05983e8806344bc55585ef0876403460682d31f25008e1c88025000a095413982b9004616fc018834f1a2e03bc2f782b125462802011c391069e000c00680011556001418c825504e60ae402f805304720b8c01f92a314b2008a029cd1705d60ac4951805280bf03cc0024053890e045c0de80ff0bde05ac94240258002001418c825504e60ae41b3807906060e440298233004a2eb42b780f32a1e037c89783650ed61664095831f2b4e01aa012c2330049014e0d2823905c60e44199803f0de6118c92392a3062e1a0c5df8022807f0adc0cf805305b1009618183ed2a1e44bc15b81c1033e0b6414180f70eda21240ae815f29ce2f5a001c001000a0c6412a82730572024c033806900da000c1be803f00be08cc86a8025175a0df45558025056e067c38d868301ee0f84606955d057a17042cf85092472152a02fc271034a08e415b819f05b20b8c029c0f70b3e1b24141403f80060df4049800503a2200c09082f1006306941a34003812600140018391075a0cb4090880280070014049806d00ce000412a82b90062000c17186d917fe033495492a30ebe1d8401185092ac5000e0008319096e0014036806700be2aac104825506ce01e441881e10f921f3400187eb07220e8c1d6832d1006039c0878099007e014c951807d0045026600c87ee80a7014c1c7809880a702741428a9b00a62a640998a8e813b04740a680b70266053a04cc099051e02dc1cc8141013a07242c680f7181902de0ff86610929027609781e504ca173204cc28500a6050459f8b77072e2892029c2410b9900fe41884b703a6017c1048079052a2fac1cc8097013200fc1c78052807f163401f4099953e2b8c1ce8aa880a70794097812d123228cc3c48053299d01f63af807d0ec21d7436282a1098e170203ec64703ea08cc309403f8a4a1f94525403187220004049806d063200c417180ba80632aac019900c8003001418c825505720d9c0ca8039018e00fc1d683af07160df41968803024201f43178001013a08e4a2e820701be17741b492a0800318bc196819500be0b24555820900f20984951875f0c8e19b40f18031000101f6002803f065a0df40ca8067075a039c1648aab06324bd406d80f9034100fe97a80fa806300c401f85ff29da1f24001807d0fda107c72b407d883e37a201fc41f1b9900c6555830300621f6c01f843f00fa090c08b8fba80fb10fc2fc868f0fc21f7400187950fd221bc14882930cc606ec4438815101601f404c8b9b0816119a03ec1bb158e10b4098807c807f107c6e140318bf21a3c181803129da2b643e487cd0376000c3f58293007e524420f8de6807f17e4a7687c900621a3c1df843f0c9e21dc4438773102220543fd880b007e2e6c0608c151706064c174403f8062074c205803f016e119c60a82e9170500061648079060603f4081868f0bf2050c000841f1b31000632880010486198c3f087dd00061e543f487c905220a4c01381c51b4e2e6c60a8ac72ad610b20a1c41f1b29040e6d78f071efe3c6ca588ca881f7) (ReplayFast.packedGroup 6 0xb688e801a804300b40008021008e00b2010c021005a00ce0068338805b0134019802d10120034a068307000e1b9c6608ee307ca013c47e92ed270a20a400e811f06de019a019c02d001a00e401980070cf601346609487281a010c00e828906c225fa021ca3d05fe0a1c4e64033a5ea4cbc97a8039001a11e41d58a38805b003401680330072511c99a8062806700b40268808805b041436c804d001a001c33d9487005a010c0078105080a0fec01c85530b8604f2016c02d00520034082804d1a3a16ac365808c805b0034003845d001a001c33d8aab290e00640ba817b02ca09540c192a323de1614995844e803300cc156400d8eca00b40068013015d00360168019281a003401c84d5047200042b58a69051200749a2400d8032202400c86e703aa00b405780c500022aac00c87ef08d211c402e809101120f54006890280bb03140ea8469005a02bc0008aab07aa00645d6810503aa0314234823907ca50342df9319098a4542021c205012500b600c807b005900d66c0844d1b8500b602e8035005a380201ac043006a01741048689005a37dc2268bcd1b6d00b620f802c80870174054802c806b00d40ea801900ba010c6fa4035806a0176057830300321fbc03a805d03aa121401683332472018403c858d0eca142c18f841f0826108c6d186f905a23b0c03e407980ba006437381d5146e11a44ef81d480c300643f78333247215bc89386e7281a1b642848511003a08e412f825b146e00f49a2806118150176057805d005a107c00c81d50fde1d94555823924ca010c618850700f101f61b58b6e80eb28f470882fe806b0064404402d955601d400c86a3090a503401a80af0606036c021802d0b1a3b6c96581451bea01f4164810b06420d9c12d94a90fee0d54299807f017234340df407f80fe070c2a481b080ff3b0c0938545025101f600c8075006a036c01680af00c2097c12c8ebf26550186000801904b641041c1950f188d00b600c86a300ea00d406d80430d1202bc104802d029601f406880010216118473290ad2066489405c860503c21f443e687a50fd601fc149806104c241c41c18c4680fb0064351807500865034057836700fa028412f407d86ce3f948b5402d803201d401a80db0592042c1078461005901d65558019006a036c351839f047100d655580191cd600d407880190812029402191c2806b006473580af01e201f401a89851db601d40008017071901f6965941500e900d600c903905a647a2016c4091cc900a67138dbb006a38840148e1b08664cbc0148e1b005a361c01c83ab013a389471486f9055d00b604e8e250c0a00d4710802d170e1f243e887cd104a1e94438807d0131027601a8e21005210cc70d407d8052386c01a807d1c4102666828e1e80fb010c2038e1c806b2aac0148e1b1c4e121422a843f15a6388c70f83c305f638a406a82d31b7500a6713807d0132388c6dd8029003600d48cf82cf013a38a201ac09909e6388a014cdbb0132388c12a8de3006a38a401484131c49026603e809905f6109c70f407d879601f204cc3cb0132035204ec029265d02666dd809905a638a204cce1b00522aac22284511c3e07bc710408b85a6035203ed135155501e61cd83750f6101d606d81cd084a112c8e8405f9a1e017a01ac45b006901b620d87ae809306b4024402985c600a2009c0170631002e009800a80d70a7c96640498092022a00fc3d1003d01a6007810880cf07445ab81b280c728e4997847880bf03a47fe40538ad60452019c8a30baa004400588e8800f001c019806300431e148704007800e0c140108053000f017c003804680670c14019802104fe09f417940638672017e019800700be0a1413e94d7076601e202fc00700be11e403183b30041018e03c805f806609ec02f81270ac204d202fc03304fe001c1d982f3060900ce01981cf006601560cb855f032100ce0198bd5000e015450b80c300bd015602a803317aa001c44d8063257e4bfc08d80c3050e086c49d406380662f540038bad00be1e14820934d07661fdc05a819b00ea19d400982b92b5d017e02a855b085d01560198007035e0414820805516e22a541bd801a80672f540198b6d039d00ce0198bd5051628842af830480670c142af8196800f001c031805f208204dc1c1806704f609f41ac820b024e04cc0ad8bd1000e019c13d806300be410413e812705fa1534019406780be0e0c09b80632082001c033806300be41040038383035e04dc0ed825d0322151409982cb17a20772033c339050e10bc1ac8b41006604cc59e854d052e0b2a02fc05f00ce001c13e923706fa2f4419a892680cf001c02f8339124e2b0a02fc06700be0642033c06300ce01a408281c880d3018c0338561020a05c2033c00704f6019c034812706fa05f403581a90a8e070a035c17d036e03dc11b871f06862e245e8814680d3001c13d806706ce01a403580f7036e1534165837d03fa0dcc2d78aaa80d715240c34069800e01a4019837d03ee04cc5e8817e80d3157c034837d035d01a6033871f036e03dc2af836704260de41b9406780c6001c0f4827b054e0df4082811d029a0554099814f02a615345e8812280c7001c029c053060a017c13f82f280bf065c2af81ce80a70c14145827d1442157c5b64007800e017c1e494d70712014a02fc00700be)))) (q (q (ReplayFast.packedGroup 6 0x640068ac50479011e308832d2576194ca208513070100f600682d509de027406a890f05a610748b04027812e026c0404019804e0064023805d05c600f41048a1700d64a1c16682511e4d00f64d48019008e0b8c01e802725560d14a2040478032009c02580e300d1006601e8027008e15ac12c824700a200641124047804e278401e823503e607c4023886d2b7201e4286404780a6228a020c047020200a44d48227059e029a01ec041000e00f4013806f05c6424c1678bda80df010401e80270106038c02e928d00e601ba041c041000e009c84a82cd261901ce10889a880df284c4d44041807a0104071802700d30c9412f4041807a009c02082e300970fd447384150035010601e80270472342452d403d804e012c0208027256a08d401e80e30e86097a020c0270082012e003805104490106013823d0096010430683108097009c11e82350c46012c35c906b067a4fec029803d80f200f420a80288097009c020c8a30ad60be412f402780d2009c02593a5008205d4042406980d2012c000808e80d3009c025959b0dbe21b4037894f02da01a2037c5e90402001c0c680c880d3009c02586df0bd24b4c11a404b804e038c03782ed0096010424682c500d1012e02580d680df012c0138403004e003c9bd817905ee01440d3404b804e01040bc804b00ba038c06686c300d1012e013804102da0cf411a93fb05ea045403782f68083100c013c02700960b8c0208571163a0fda020c02700960b8c35c823901de492c175901d069a15c45a192a307da0464020403d807a023479282c7210d012e013804b00a326a410684c9265d012e01382030d724bcc11e4041875a01cc1d7820317fe1ae4a668239065a1dd4464896a804f009c00082d5082a022a01ed28f005204946d14027804e00f42548209082a014404f80e51b2500f6013803d01e2465c21182d304a2039402884170095009e0418831015e27ec01387c90faa088405a84a90466030c0208091065a02848f0409193f612a4119825b125e1484454809101b2028405940b5815e107c05a40b384b60d3415282dd016609840f54093816e024a061d05b05a63c42057cda305a6392204cc221043e00a2045c4ef01163b9a041caab09de0a3203fd171219501ee0048aaa80f30b040634005800a0b344234005800a095a03bd33b00a901c603c807700e204cc0414055aa96287c02a80af01322dda031c51906ed01562ad80e900f61dec03f8b511446018c02a80f70a8e2da41c5848901862dac2c9813102ae2d6a03fc07f026e2a641d1807b06361ee45ad407f826e157c03f83a313de0c6c3dc8aaa80c7015425084ab00c502be06f809980aa02642ae8a228133026405780ea813303ac0738859111a18c404c40e78956071c2158aaa813303b40738bd50abe02644ec8303065a1c043718a1081db03b454c855f13dd03b6079806301da03cc76392fa81db169c07692951392215c93f855b168a0df451182e102a22dac201900a81e7071c250842b10ae221407680f306da288a079c6610b4e0b92076c07b01d7157c03f40e9826e2a62057c0af1555039e10480d681bf157c51240d7800e00d2006c0d705c6003206dd4cf0836515206bc0a10882516430780d7078a305a06bc44128b209d460b40cd93fa009449c40c5802e276202dc3f52151016602c805b018902a6068806b010d027e7378daf05a6373204ec4ef013d011e04e819d00b2011a04ec4a9013a02a46ff40c7858e095a062c18f0ab605f2061c5b326be0432060c6d30da207d205bc635010d01ce0d68072816b23947b840b18c46160c1b18447014208cc05881f1016620a41f28b2881670a7412d40b1814202c449c82a4816308cc311858306c61084058945d165102c61b1823309ee188c2c180a1046607c413c80b9094a1b7c16a40af8cc20082043c331015500360068086815b003452540ab801a535a054c00d06fd015e0068056814b00340ef40a1801a12f204ec00d1615026600685e28127003416d4091801a0b0a046c00d056d022600682828107003411d407f801a288203ec00d14f101ee0068b7280f3003409f4077801a04ea038c00d0271019e0068ae080c700345ac4061801a03aa02ec01300ba041c17185190a2e14440308809240228dc02483c708d208e43d98277000d018617185190dcd017600b825f02da058c08884c10a2e14641718333113a0a6c0388a36809b28e4021d32f055d00f64fd84151f8500de49c801585d6005201ac00d006d00be017918f00670ad42ec40219c02107c8648415214e106c2198438801b0134006803301890036555803d001a010c01094ff08660874014400d801a00d402e82310a01017601a8043007a0084006868900ba10cc06d81cd219208ac05c834880bb00840268082806b008401e8043164610cc02e8557004200d46e6405d804200f40218b23086653ec0068500808700f4006830708f6031201ec04d007a003460e403d808600f4019c0d70065011e126805b026900f60558433008611a40238021007a004459c404780420cac02380210156097c0068043031a111c219846d08d20b8c218830100ba00cc1d681b30afe0c34801405d88da24540b483ad03a1011e01080ab04be10cc34e804308d20b8c33c876904b601dc74388ef086a15f493b853b2005010e335802104b5) (ReplayFast.packedGroup 5 0x102406791a309264662012c00b1da100660058309082a4c6a004c01b0002002c00482e3029212542cf82bd00f639ca004c0050046002c11c80312136006400484110d16025401c83c7168d008e005826705c62d2a00dc001000a003400d805d0046002c88f40238036017440c8005001a002c800800d00460af41e78eec8047002c03d8eae8043002c03f401b800200140068019006210241078aaa8033002c9da400980162f92002c01900120014015825f018a0e32004c0190012006c02e8001074617fc3178209001632c44048c670dce1f345ca87eb04c22fac147868f1d3202e488c401b84120024011862f00320e8c2ff800b0ffe1b9c5ca826117d61a3c0b94009803218bca9e8239001200041d6803b01c221d4088837d04b60b9c239830a801300641d782090012000400c86110c5e08e401a8181200e0092002c25f0026002c0028417003500660108013003200ae20f801a8043097c00cc001004218bc00c880900221b9c11c802728ba00ac01f80328043006420f8413007900660008019131e00ec02e862f047217fc0058021057a107c70192dd147e39bc73188370d1e03743e487cd04b6009c06988710b2e3964623833b03b20b74a2e911a806748e403a402180320174019803b0c5e08e401380208067002c2ec830925ba385494f8696804f096c135930b0fe207443dd4021803201744c780210016176437c8088804332a43e788790016176431780210d5a41f45c584e31fde3b6c83f4019800218bc12d94fd041247b463387cd10e21f24069823f0012250431782390bfe009c15d841f0066366c6bf80370d1e165c35880dd1b4e311c19d81d905ba51742038018804f01541cc820923da319c3e688710fa21e94317823903c6002c20f80331bda361494f9443004e5004325864d04d21bf437b8386801300048f68c670f9a21c40058149092a099c2cf868f057a39cc00484d30d92175a00fc00b003d00f600582168073002c0224037801636ac15d8e0e8067002ca77403180164eea012c6b30dad006e005801b059a0ad46ce40198016369415d8e08802f002c16780328017005c00c800d183a005c0058019001a00d4003933b002a0fda00bc00b0032003411e82392a7a011c0188017004a014a018c25f00160064006823d2a7a08e400bc3af075a0df4137400b8096006400680370032002c01c804b001a00d401e8053014a010400b937b00c60564018403d80960064006800b00023072005c04b00320034005803780a214fc197400b809600640068037009a001c12d8939049200f49d2800b022900de0258019001a00dc1fb4053803200341fa80308097)) (q (ReplayFast.packedGroup 4 0x11405f80bd003d009e01380548097030402a4005800a1622003c261000d000e1308002808f00143344045800a3a4a020c8fd00a900fe9858054807b001405d403b800a3a4201cd39700a900de00294d880670014a5d4031800a40b2017c27700a900b60028fd0805709ac02a4025800a36da011c0051b2900860028dca803f00146c0401b848e015200cc00500be0c4c20f805a802f001402b8d9500fa03dc033400b800a002c1eb8017083a36542758dc8802f0014982400b800a3c0c81384eb2051001600289a90032005c002800b0132083426480648033278400bc00513520064555800b0442088c00b805d00264b9488c92dd001a117c82f401980360014005801700ba004c01783090032096c11480211846199c00f8111075a0df43b3826b05cd007e0028338803700144d440198016086200bc01705c6006411082230061006600b82e30016008c2e782290b1d005e005826704421992008c0591351002603680a3080210647264005800a08f411a800d074e007a002c00b000a0024008800d05c624cc20a802c8023002c3c980d100ba005a004c0010036002402e800b0022446420a800b1d61004600482090036017400c80110016009482f92dd01ca1374a1380ca804b006c004805d00322aac20a800b004a0cfc3458459057a) (q (ReplayFast.packedGroup 3 0x3403080368003000412f8003002608f2000c001000a00340194001800200d4001800b016208cc0ba8255080616da005c003001e08f401e898f09a20104015803f04aa1fc40058026800308d411c800d006e18841e08d01000200ea005c3ad0d4d000e0308003001a00da004c0390f6600ba001c061047a00f40018239282a002406d83e70031000e01e802500c200c412f825b000606d44a082390012007c00583e50c5a4dc426880ad2472417400d804b00e1000e01e823d00c208e4004938307ca013c12d82eb1272000c15289f50d7a0072012c02d083e0092022c4a30669000e1518003003500ee01d8aaa803f) (ReplayFast.packedGroup 2 0xc00084a900220082001c001095200d40438a17000e024c03b822f045a00a400a800300ba02dc19880170046227407a80a8800700042548003007a00144c79015142e02ac043802d000e00c402480088007000c00084a9008a26a2001c0010952011c02140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30762 : (runProg 6 (evenMask 217) (s30762,get4 s30762 0) p30762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,(R Z7241 u82 82),(R u1 Z4 1)⟩,⟨Z965,(R Z4924 u76 76),Z965,Z965⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2546 49),(R (R (R Z6804 u68 68) u88 88) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3832,(R Z7498 u88 88),(R Z270 u22 22)⟩,⟨Z1190,Z5061,Z1190,Z1190⟩,⟨Z2028,Z6070,Z2028,Z2028⟩,⟨(R u127 Z2849 127),(R Z6899 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z503,Z4358,Z7605,Z503⟩,⟨Z1393,(R Z5254 u112 112),Z1393,Z1393⟩,⟨Z2154,Z6402,Z2154,Z2154⟩,⟨Z3093,(R Z7045 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z720,Z4778,(R Z7716 u118 118),Z720⟩,⟨Z1530,(R Z5628 u112 112),Z1530,Z1530⟩,⟨Z2341,(R (R Z6714 u68 68) u82 82),Z2341,Z2341⟩,⟨(R u127 Z3292 127),Z7151,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7268 u82 82),Z35⟩,⟨Z982,(R Z4963 u76 76),Z982,Z982⟩,⟨Z1871,(R Z5857 u112 112),Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R Z6822 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R Z7525 u88 88),(R u79 Z331 79)⟩,⟨Z1277,Z5126,Z1277,Z1277⟩,⟨Z2045,Z6122,Z2045,Z2045⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6951 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4546 u124 124),Z7631,(R Z562 u76 76)⟩,⟨(R u26 Z1409 26),(R Z5294 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2186 u108 108),Z6495,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3194,(R Z7083 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),(R Z4834 u112 112),(R Z7746 u118 118),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5678 u102 102) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2361,(R Z6737 u68 68),Z2361,Z2361⟩,⟨Z3372,(R Z7177 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,(R Z7308 u88 88),(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R (R Z5008 u76 76) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1928,(R (R Z5963 u68 68) u82 82),Z1928,Z1928⟩,⟨(R Z2696 u100 100),(R Z6842 u68 68),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z375,Z4026,(R Z7556 u88 88),Z375⟩,⟨(R u26 Z1299 26),(R (R Z5163 u102 102) u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2107,Z6166,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6981,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4718 u112 112),Z7651,(R u79 Z657 79)⟩,⟨Z1465,Z5443,Z1465,Z1465⟩,⟨(R u44 Z2246 44),(R Z6595 u118 118),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3228 u118 118),(R Z7105 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z764 15),Z4858,Z7791,(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5723 u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2399 u102 102),(R (R Z6755 u68 68) u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3460,(R (R Z7203 u82 82) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,Z7396,(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5040 u76 76) u124 124),Z1129,Z1129⟩,⟨Z1944,(R (R Z6022 u68 68) u118 118),Z1944,Z1944⟩,⟨Z2767,(R Z6868 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4115 u76 76) u124 124),Z7581,(R u65 Z437 65)⟩,⟨Z1356,(R Z5190 u124 124),Z1356,Z1356⟩,⟨(R u44 Z2138 44),(R (R Z6227 u82 82) u118 118),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3024 63),Z7019,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z702,Z4751,Z7686,Z702⟩,⟨Z1496,Z5491,Z1496,Z1496⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6647 u118 118),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3257 127),Z7125,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4898 u112 112),Z7839,(R Z887 u22 22)⟩,⟨(R u36 Z1771 36),(R Z5750 u124 124),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2527 113),(R Z6778 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,(R Z7220 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7247 u82 82),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4933 u76 76) u112 112),Z970,Z970⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5819 u112 112),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2550 49),(R Z6809 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3858,(R Z7505 u88 88),(R u86 Z281 86)⟩,⟨Z1200,Z5070,Z1200,Z1200⟩,⟨Z2032,Z6086,Z2032,Z2032⟩,⟨Z2859,(R Z6904 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4438,Z7611,(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R Z5264 u112 112),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2168,Z6412,Z2168,Z2168⟩,⟨(R u63 Z3140 63),(R Z7052 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4783,Z7729,(R u15 Z726 15)⟩,⟨(R u86 Z1540 86),(R Z5643 u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2345,(R Z6720 u68 68),Z2345,Z2345⟩,⟨Z3317,Z7159,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z7274 u82 82),(R u1 Z39 1)⟩,⟨Z986,(R (R Z4987 u76 76) u112 112),Z986,Z986⟩,⟨Z1894,(R Z5862 u124 124),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R Z6828 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R Z7530 u88 88),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z5135,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u36 Z2049 36),Z6134,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2912,Z6959,Z2912,Z2912⟩⟩,⟨⟨Z586,(R (R Z4606 u102 102) u112 112),Z7636,Z586⟩,⟨Z1413,(R Z5301 u124 124),Z1413,Z1413⟩,⟨(R u44 Z2191 44),Z6535,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3203,(R Z7088 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z749 79),(R Z4840 u102 102),(R Z7752 u118 118),(R u79 Z749 79)⟩,⟨Z1630,(R Z5694 u112 112),Z1630,Z1630⟩,⟨Z2365,(R Z6741 u68 68),Z2365,Z2365⟩,⟨Z3395,(R Z7181 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R Z7316 u88 88),(R u65 Z127 65)⟩,⟨(R u86 Z1052 86),(R (R Z5021 u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1932,(R Z5982 u68 68),Z1932,Z1932⟩,⟨Z2700,(R Z6847 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z394,Z4038,(R (R Z7564 u88 88) u118 118),Z394⟩,⟨(R u26 Z1303 26),(R Z5170 u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2113,(R Z6190 u82 82),Z2113,Z2113⟩,⟨(R u26 Z2978 26),Z6994,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z669,(R Z4738 u76 76),Z7663,Z669⟩,⟨Z1470,Z5457,Z1470,Z1470⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6614,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3238 63),Z7109,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4874 u102 102) u124 124),Z7800,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5734 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6760 u68 68) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3488,(R (R Z7207 u82 82) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3773,Z7413,(R u65 Z225 65)⟩,⟨Z1155,(R (R Z5045 u76 76) u124 124),Z1155,Z1155⟩,⟨Z2004,(R Z6027 u68 68),Z2004,Z2004⟩,⟨(R Z2778 u22 22),(R Z6880 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z447 65),Z4194,Z7588,(R u65 Z447 65)⟩,⟨Z1366,Z5211,Z1366,Z1366⟩,⟨Z2142,(R Z6294 u88 88),Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z7033,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z707,Z4757,Z7690,Z707⟩,⟨(R u26 Z1501 26),(R Z5497 u124 124),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2303,(R Z6667 u118 118),Z2303,Z2303⟩,⟨(R u127 Z3263 127),Z7129,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z927,Z4902,(R Z7852 u118 118),Z927⟩,⟨Z1791,(R Z5793 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2531 113),(R (R Z6791 u68 68) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3546,(R Z7226 u82 82),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7253 u82 82),(R u65 Z22 65)⟩,⟨Z974,(R Z4953 u76 76),Z974,Z974⟩,⟨(R u36 Z1831 36),(R (R Z5833 u112 112) u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2575 113),(R Z6814 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3862,(R Z7511 u88 88),(R u86 Z290 86)⟩,⟨(R Z1204 u22 22),Z5091,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u36 Z2037 36),(R Z6094 u118 118),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2875,(R Z6909 u82 82),Z2875,Z2875⟩⟩,⟨⟨(R u15 Z518 15),Z4470,(R Z7616 u118 118),(R u15 Z518 15)⟩,⟨Z1401,(R Z5277 u102 102),Z1401,Z1401⟩,⟨Z2172,Z6434,Z2172,Z2172⟩,⟨(R u127 Z3154 127),Z7058,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4804 u102 102),Z7733,(R u15 Z731 15)⟩,⟨(R Z1549 u90 90),(R Z5650 u124 124),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2351,(R (R Z6729 u68 68) u118 118),Z2351,Z2351⟩,⟨Z3324,(R Z7168 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R Z7280 u82 82),(R u1 Z43 1)⟩,⟨Z990,(R (R Z4998 u76 76) u112 112),Z990,Z990⟩,⟨Z1912,(R Z5870 u112 112),Z1912,Z1912⟩,⟨(R u36 Z2664 36),(R Z6832 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z349,Z3978,(R Z7539 u88 88),Z349⟩,⟨(R u26 Z1291 26),Z5141,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6146,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2932 49),(R Z6969 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4638,Z7642,(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5307 u112 112),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2235,Z6555,Z2235,Z2235⟩,⟨Z3215,(R Z7094 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),(R Z4847 u124 124),Z7763,(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),(R Z5702 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2369,(R Z6747 u68 68),Z2369,Z2369⟩,⟨Z3420,(R (R Z7188 u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3746,Z7340,(R Z139 u68 68)⟩,⟨(R u86 Z1059 86),(R (R Z5026 u76 76) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1936,(R Z5995 u68 68),Z1936,Z1936⟩,⟨(R u49 Z2707 49),(R Z6855 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4062 u76 76),Z7568,(R (R Z404 u68 68) u88 88)⟩,⟨(R u26 Z1307 26),(R Z5179 u112 112),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2121,(R Z6202 u82 82),Z2121,Z2121⟩,⟨Z2997,Z7000,Z2997,Z2997⟩⟩,⟨⟨Z690,(R Z4743 u76 76),Z7670,Z690⟩,⟨Z1480,(R Z5462 u124 124),Z1480,Z1480⟩,⟨(R u44 Z2254 44),(R Z6622 u118 118),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3247 63),Z7114,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4885 u112 112),(R Z7815 u118 118),(R (R Z810 u76 76) u112 112)⟩,⟨Z1758,Z5740,Z1758,Z1758⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6765 u68 68) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,(R (R Z7212 u82 82) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3813,Z7483,(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5050 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2010,(R Z6035 u82 82),Z2010,Z2010⟩,⟨(R u63 Z2815 63),(R Z6884 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,(R Z4246 u124 124),Z7593,Z455⟩,⟨Z1375,Z5219,Z1375,Z1375⟩,⟨Z2146,(R Z6342 u118 118),Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z7037 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z712,Z4765,Z7696,Z712⟩,⟨(R u26 Z1507 26),(R Z5505 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2326,(R Z6694 u118 118),Z2326,Z2326⟩,⟨(R u63 Z3267 63),Z7134,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z948,(R Z4910 u76 76),Z948,Z948⟩,⟨(R Z1813 u100 100),(R (R Z5800 u102 102) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2537 113),(R (R Z6795 u68 68) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3564,(R Z7230 u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7257 u82 82),(R u65 Z28 65)⟩,⟨Z978,(R Z4958 u76 76),Z978,Z978⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5847 u112 112),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2598 49),(R Z6818 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R Z7521 u88 88),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),(R Z5100 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u36 Z2041 36),(R Z6102 u82 82),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2884,(R (R Z6915 u82 82) u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z551 79),Z4503,Z7627,(R u79 Z551 79)⟩,⟨(R u26 Z1405 26),(R Z5282 u102 102),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2182,Z6454,Z2182,Z2182⟩,⟨(R u127 Z3165 127),Z7070,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4810,Z7740,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2357,(R Z6733 u68 68),Z2357,Z2357⟩,⟨Z3328,(R Z7172 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R (R Z7290 u82 82) u118 118),(R u65 Z68 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z5004 u76 76),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5955 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2680,(R Z6838 u68 68),Z2680,Z2680⟩⟩,⟨⟨Z365,Z4006,(R Z7548 u88 88),Z365⟩,⟨(R u26 Z1295 26),Z5147,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6158,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2947 113),Z6974,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4698,Z7646,(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5311,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R Z2240 u108 108),Z6567,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3224 u118 118),Z7098,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),Z4853,Z7767,(R u15 Z760 15)⟩,⟨(R Z1657 u88 88),(R Z5707 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2393,(R (R Z6751 u68 68) u82 82),Z2393,Z2393⟩,⟨Z3454,(R Z7194 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3760,Z7359,(R u36 Z160 36)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z5034 u76 76) u124 124),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z1940,(R Z6007 u68 68),Z1940,Z1940⟩,⟨(R u113 Z2743 113),(R Z6862 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4106 u76 76) u112 112),Z7575,(R u1 Z414 1)⟩,⟨(R u26 Z1311 26),Z5186,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2134,(R Z6218 u82 82),Z2134,Z2134⟩,⟨(R (R Z3014 u90 90) u124 124),Z7013,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z694,(R (R Z4747 u76 76) u112 112),Z7682,Z694⟩,⟨Z1491,(R Z5478 u102 102),Z1491,Z1491⟩,⟨(R u44 Z2258 44),Z6631,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3252 127),Z7118,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4891,(R Z7828 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1762 u100 100),(R Z5745 u124 124),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2514 49),(R Z6772 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3506,(R Z7216 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z247,Z3823,(R Z7491 u88 88),Z247⟩,⟨Z1181,(R (R Z5054 u76 76) u124 124),Z1181,Z1181⟩,⟨Z2022,Z6058,Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6891,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4334 u102 102),Z7599,(R u26 Z475 26)⟩,⟨Z1388,(R Z5243 u112 112),Z1388,Z1388⟩,⟨(R u44 Z2150 44),(R Z6370 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3085 44),(R Z7041 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z716,Z4772,Z7709,Z716⟩,⟨Z1516,(R Z5594 u112 112),Z1516,Z1516⟩,⟨Z2330,Z6707,Z2330,Z2330⟩,⟨(R u63 Z3271 63),Z7144,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z952,(R Z4918 u76 76),Z952,Z952⟩,⟨(R u36 Z1819 36),(R (R Z5807 u102 102) u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2542 49),(R (R Z6799 u68 68) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3574,(R (R Z7236 u82 82) u118 118),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R Z7244 u82 82),(R u1 Z6 1)⟩,⟨Z966,(R Z4925 u76 76),Z966,Z966⟩,⟨(R u36 Z1824 36),(R (R Z5813 u102 102) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2547 49),(R (R Z6805 u68 68) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3842,(R Z7500 u88 88),(R Z272 u22 22)⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨Z2029,Z6071,Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6900,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4362 u124 124),Z7606,(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,Z5257,Z1394,Z1394⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨Z3124,(R Z7046 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z721,(R Z4780 u112 112),Z7717,Z721⟩,⟨(R u86 Z1534 86),Z5629,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2342,(R (R Z6717 u68 68) u88 88),Z2342,Z2342⟩,⟨(R u127 Z3294 127),Z7154,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7269 u82 82),(R u1 Z36 1)⟩,⟨Z983,(R (R Z4964 u76 76) u124 124),Z983,Z983⟩,⟨Z1873,(R (R Z5858 u112 112) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2624 113),(R Z6825 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R Z7527 u88 88),(R u79 Z334 79)⟩,⟨(R Z1282 u90 90),Z5127,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2046,Z6126,Z2046,Z2046⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6952 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z580 44),Z4550,(R Z7632 u118 118),(R u44 Z580 44)⟩,⟨(R u26 Z1410 26),(R Z5296 u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2187,Z6507,Z2187,Z2187⟩,⟨Z3199,(R Z7084 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z746 79),Z4835,Z7747,(R u79 Z746 79)⟩,⟨Z1606,(R Z5683 u112 112),Z1606,Z1606⟩,⟨Z2362,(R Z6738 u68 68),Z2362,Z2362⟩,⟨Z3375,(R Z7178 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7309 u88 88),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),(R Z5009 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1929,(R (R Z5964 u68 68) u82 82),Z1929,Z1929⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6844 u68 68),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z377,Z4030,(R Z7561 u88 88),Z377⟩,⟨(R u26 Z1300 26),(R Z5164 u102 102),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2108,(R Z6174 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6991,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4733 u76 76),Z7657,(R u79 Z658 79)⟩,⟨Z1467,(R Z5450 u112 112),Z1467,Z1467⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6599,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3229 u118 118),Z7106,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4868 u102 102),(R Z7794 u118 118),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6756 u68 68) u82 82),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3462,(R (R Z7204 u82 82) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,(R Z7397 u118 118),(R u1 Z201 1)⟩,⟨Z1130,(R Z5041 u76 76),Z1130,Z1130⟩,⟨Z1977,(R (R Z6023 u68 68) u118 118),Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R Z6873 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4116 u76 76) u124 124),Z7584,(R u65 Z440 65)⟩,⟨Z1362,Z5191,Z1362,Z1362⟩,⟨(R u44 Z2139 44),(R Z6230 u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3025 63),(R Z7020 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z703,Z4753,(R Z7687 u118 118),Z703⟩,⟨Z1497,(R Z5492 u124 124),Z1497,Z1497⟩,⟨(R u44 Z2265 44),Z6651,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3259 127),(R Z7126 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z917,(R (R Z4899 u112 112) u124 124),Z7841,Z917⟩,⟨(R u36 Z1774 36),Z5751,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2528 113),(R Z6781 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R Z7223 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R Z7248 u82 82),(R u65 Z19 65)⟩,⟨Z971,(R Z4934 u76 76),Z971,Z971⟩,⟨(R u36 Z1828 36),(R Z5824 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2551 49),(R Z6810 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z284,Z3859,(R Z7508 u88 88),Z284⟩,⟨Z1201,(R Z5071 u124 124),Z1201,Z1201⟩,⟨Z2034,Z6087,Z2034,Z2034⟩,⟨Z2860,(R Z6905 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z510 u90 90),(R Z4454 u112 112),Z7612,(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),Z5265,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2169,Z6414,Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R Z7054 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4800,(R Z7730 u118 118),(R u15 Z727 15)⟩,⟨(R u86 Z1541 86),(R Z5647 u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2347,(R Z6721 u68 68),Z2347,Z2347⟩,⟨Z3318,Z7160,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7275 u82 82),(R u1 Z40 1)⟩,⟨Z987,(R (R Z4989 u76 76) u124 124),Z987,Z987⟩,⟨Z1896,(R (R Z5864 u112 112) u124 124),Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R Z6829 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R Z7532 u88 88),(R u79 Z343 79)⟩,⟨Z1287,(R Z5136 u124 124),Z1287,Z1287⟩,⟨Z2050,Z6138,Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z6961,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z618,(R Z4610 u102 102),Z7639,Z618⟩,⟨Z1414,Z5302,Z1414,Z1414⟩,⟨(R u44 Z2197 44),Z6539,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3209,(R Z7091 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),Z4843,Z7753,(R u79 Z750 79)⟩,⟨Z1631,(R Z5696 u124 124),Z1631,Z1631⟩,⟨Z2366,(R Z6742 u68 68),Z2366,Z2366⟩,⟨Z3397,(R Z7184 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,(R Z7317 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1053 86),(R (R Z5022 u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1933,(R Z5990 u68 68),Z1933,Z1933⟩,⟨(R u49 Z2701 49),(R Z6849 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4042 u124 124),(R Z7565 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1304 26),(R Z5174 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2115,(R Z6194 u82 82),Z2115,Z2115⟩,⟨(R u26 Z2981 26),Z6997,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z671,(R Z4739 u76 76),(R Z7665 u118 118),Z671⟩,⟨Z1471,Z5458,Z1471,Z1471⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6615,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3239 63),Z7110,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4875 u102 102),(R Z7801 u118 118),(R u79 Z786 79)⟩,⟨Z1712,Z5735,Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6761 u68 68) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3489,(R (R Z7208 u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3774,Z7416,(R u65 Z226 65)⟩,⟨Z1167,(R Z5046 u76 76),Z1167,Z1167⟩,⟨Z2006,Z6030,Z2006,Z2006⟩,⟨(R Z2779 u22 22),(R (R Z6881 u68 68) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z449 65),Z4210,Z7589,(R u65 Z449 65)⟩,⟨Z1369,(R Z5213 u102 102),Z1369,Z1369⟩,⟨Z2143,Z6318,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7034 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z708,(R Z4759 u102 102),Z7693,Z708⟩,⟨Z1503,(R Z5501 u124 124),Z1503,Z1503⟩,⟨Z2304,Z6671,Z2304,Z2304⟩,⟨Z3264,Z7130,Z3264,Z3264⟩⟩,⟨⟨Z938,(R Z4903 u124 124),Z938,Z938⟩,⟨Z1808,(R (R Z5794 u102 102) u124 124),Z1808,Z1808⟩,⟨(R u113 Z2532 113),(R Z6792 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,(R Z7227 u82 82),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7254 u82 82),(R u65 Z24 65)⟩,⟨Z975,(R Z4954 u76 76),Z975,Z975⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5834 u112 112),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6815 u68 68),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3866,(R Z7512 u88 88),(R Z295 u102 102)⟩,⟨(R Z1205 u22 22),(R Z5093 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2038,(R Z6095 u118 118),Z2038,Z2038⟩,⟨Z2878,(R Z6910 u82 82),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z519 15),Z4482,Z7617,(R u15 Z519 15)⟩,⟨Z1402,(R Z5278 u102 102),Z1402,Z1402⟩,⟨Z2179,Z6438,Z2179,Z2179⟩,⟨(R u127 Z3162 127),Z7065,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4806,Z7734,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5652 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2352,(R Z6730 u68 68),Z2352,Z2352⟩,⟨Z3325,Z7169,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R Z7287 u82 82),(R u1 Z44 1)⟩,⟨Z1005,(R Z4999 u76 76),Z1005,Z1005⟩,⟨Z1917,(R (R Z5871 u112 112) u124 124),Z1917,Z1917⟩,⟨(R u36 Z2666 36),(R Z6835 u68 68),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z353,Z3990,(R Z7542 u88 88),Z353⟩,⟨(R u26 Z1292 26),(R Z5144 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6147,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),Z6970,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z630 15),Z4646,Z7643,(R u15 Z630 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5308 u112 112) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2236 u108 108),Z6559,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3216,Z7095,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),Z4848,(R Z7764 u118 118),(R u79 Z757 79)⟩,⟨(R Z1654 u88 88),(R (R Z5703 u112 112) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2380,(R (R Z6748 u68 68) u82 82),Z2380,Z2380⟩,⟨Z3434,(R Z7189 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z146,Z3756,Z7350,Z146⟩,⟨Z1075,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1075,Z1075⟩,⟨Z1937,(R Z5998 u68 68),Z1937,Z1937⟩,⟨(R u49 Z2719 49),(R Z6859 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4070 u76 76),Z7570,(R (R Z405 u68 68) u88 88)⟩,⟨(R u26 Z1308 26),(R Z5181 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2122,(R Z6203 u82 82),Z2122,Z2122⟩,⟨Z3008,Z7006,Z3008,Z3008⟩⟩,⟨⟨Z691,(R Z4744 u76 76),(R Z7671 u118 118),Z691⟩,⟨Z1481,Z5463,Z1481,Z1481⟩,⟨(R u44 Z2255 44),(R Z6623 u118 118),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3248 127),Z7115,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4886,Z7816,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5741 u124 124),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u44 Z2466 44),(R Z6767 u68 68),(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3496,(R (R (R Z7213 u82 82) u88 88) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3814,(R Z7488 u118 118),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R Z5051 u76 76) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2015,(R Z6046 u88 88),Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6888,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z4318,Z7594,Z459⟩,⟨Z1376,(R Z5220 u124 124),Z1376,Z1376⟩,⟨(R u44 Z2147 44),Z6346,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3063 127),(R Z7038 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z713,(R Z4766 u124 124),Z7702,Z713⟩,⟨Z1510,(R Z5506 u124 124),Z1510,Z1510⟩,⟨Z2327,Z6699,Z2327,Z2327⟩,⟨(R u63 Z3268 63),(R Z7135 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z949,(R (R Z4912 u76 76) u102 102),Z949,Z949⟩,⟨(R Z1814 u100 100),(R Z5801 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2538 113),(R (R Z6796 u68 68) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3566,(R Z7231 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7262 u82 82),(R u65 Z29 65)⟩,⟨Z979,(R Z4959 u76 76),Z979,Z979⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5848 u112 112) u124 124),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2610 49),(R Z6819 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3875,(R Z7522 u88 88),(R u15 Z314 15)⟩,⟨Z1261,Z5101,Z1261,Z1261⟩,⟨(R u36 Z2042 36),(R Z6103 u82 82),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2891,(R Z6916 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z555 79),Z4530,(R Z7628 u118 118),(R u79 Z555 79)⟩,⟨(R u26 Z1406 26),(R (R Z5283 u102 102) u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2183 u108 108),Z6455,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7080 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4811 u124 124),Z7741,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5672 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2358,(R (R Z6734 u68 68) u88 88),Z2358,Z2358⟩,⟨Z3351,(R Z7173 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R Z7291 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5005 u76 76),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1922 u102 102),(R Z5958 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2686,(R Z6839 u68 68),Z2686,Z2686⟩⟩,⟨⟨Z366,(R Z4014 u102 102),(R Z7549 u88 88),Z366⟩,⟨(R u26 Z1296 26),(R Z5158 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2083,Z6159,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6975,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4710 u112 112),Z7648,(R u79 Z647 79)⟩,⟨Z1447,(R Z5312 u124 124),Z1447,Z1447⟩,⟨Z2241,Z6579,Z2241,Z2241⟩,⟨(R Z3225 u118 118),Z7099,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4855 u112 112),(R Z7768 u118 118),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5717 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6752 u68 68) u82 82),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3455,(R Z7195 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3761,Z7361,(R u36 Z161 36)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5035 u76 76),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z1941,(R Z6015 u68 68),Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R Z6865 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4108 u76 76) u112 112),(R Z7576 u118 118),(R u1 Z415 1)⟩,⟨(R u26 Z1314 26),(R Z5187 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2135,(R Z6222 u82 82),Z2135,Z2135⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7014 u118 118),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z695,(R Z4748 u76 76),(R Z7683 u118 118),Z695⟩,⟨Z1493,(R (R Z5479 u102 102) u124 124),Z1493,Z1493⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6638,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3253 127),Z7119,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4892 u124 124),Z7829,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5747 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),(R Z6775 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z7217 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z256,Z3827,(R Z7494 u88 88),Z256⟩,⟨Z1187,(R Z5055 u76 76),Z1187,Z1187⟩,⟨Z2024,Z6062,Z2024,Z2024⟩,⟨(R u127 Z2841 127),Z6893,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4346,Z7601,(R u26 Z478 26)⟩,⟨Z1389,(R Z5245 u124 124),Z1389,Z1389⟩,⟨(R u44 Z2151 44),(R (R Z6394 u88 88) u118 118),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3087 44),(R Z7042 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z717,Z4773,(R Z7710 u118 118),Z717⟩,⟨(R u26 Z1519 26),(R Z5606 u124 124),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2331,(R Z6710 u118 118),Z2331,Z2331⟩,⟨(R u63 Z3272 63),Z7148,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z960,(R (R Z4919 u76 76) u124 124),Z960,Z960⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5809 u102 102) u124 124),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2543 49),(R (R Z6800 u68 68) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R Z7237 u82 82),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7245 u82 82),(R u1 Z8 1)⟩,⟨Z967,(R Z4926 u76 76),Z967,Z967⟩,⟨(R u36 Z1825 36),(R (R Z5814 u102 102) u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2548 49),(R Z6806 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z275,Z3847,(R Z7501 u88 88),Z275⟩,⟨Z1192,(R Z5064 u102 102),Z1192,Z1192⟩,⟨Z2030,Z6075,Z2030,Z2030⟩,⟨(R u127 Z2852 127),(R Z6901 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4366,Z7608,(R Z507 u76 76)⟩,⟨(R u26 Z1395 26),(R Z5259 u102 102),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2156,Z6410,Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z7050 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z722,Z4781,Z7727,Z722⟩,⟨(R u86 Z1535 86),(R Z5634 u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2343,(R Z6718 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3299 127),Z7155,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R (R Z7270 u82 82) u118 118),(R u1 Z37 1)⟩,⟨Z984,(R Z4965 u76 76),Z984,Z984⟩,⟨Z1892,(R Z5859 u112 112),Z1892,Z1892⟩,⟨(R u113 Z2632 113),(R Z6826 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R Z7528 u88 88),(R u79 Z335 79)⟩,⟨(R Z1283 u90 90),(R Z5129 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2047 36),Z6130,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6955 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4590 u102 102),Z7633,(R u44 Z581 44)⟩,⟨Z1411,Z5297,Z1411,Z1411⟩,⟨(R Z2188 u108 108),Z6523,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3200,(R Z7085 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),(R Z4836 u124 124),Z7750,(R u79 Z747 79)⟩,⟨Z1628,(R Z5689 u112 112),Z1628,Z1628⟩,⟨Z2363,(R Z6739 u68 68),Z2363,Z2363⟩,⟨Z3378,(R Z7179 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7310 u88 88),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),(R (R Z5010 u76 76) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1930,(R (R Z5974 u68 68) u88 88),Z1930,Z1930⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6845 u68 68),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z378,(R Z4034 u112 112),(R (R Z7562 u88 88) u118 118),Z378⟩,⟨(R u26 Z1301 26),(R Z5168 u112 112),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2110,(R (R Z6178 u82 82) u88 88),Z2110,Z2110⟩,⟨Z2961,Z6992,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z659 79),(R Z4734 u76 76),Z7659,(R u79 Z659 79)⟩,⟨Z1468,(R Z5452 u124 124),Z1468,Z1468⟩,⟨(R u44 Z2248 44),Z6603,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3235 63),Z7107,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4872 u102 102) u112 112),Z7795,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5728 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6757 u68 68) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3463,(R (R Z7205 u82 82) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3769,(R Z7404 u88 88),(R u1 Z213 1)⟩,⟨Z1132,(R (R Z5043 u76 76) u112 112),Z1132,Z1132⟩,⟨Z2001,(R Z6025 u68 68),Z2001,Z2001⟩,⟨(R Z2776 u22 22),(R Z6878 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z441 65),Z4130,Z7585,(R u65 Z441 65)⟩,⟨Z1363,(R Z5192 u124 124),Z1363,Z1363⟩,⟨(R u44 Z2140 44),(R Z6231 u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3031 63),Z7031,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z705,Z4755,Z7688,Z705⟩,⟨Z1499,(R Z5495 u112 112),Z1499,Z1499⟩,⟨Z2295,Z6659,Z2295,Z2295⟩,⟨(R u127 Z3260 127),Z7127,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z922,(R Z4900 u112 112),(R Z7849 u118 118),Z922⟩,⟨Z1784,(R Z5752 u124 124),Z1784,Z1784⟩,⟨(R u113 Z2529 113),(R Z6783 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R Z7224 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R Z7249 u82 82),(R u65 Z20 65)⟩,⟨Z972,(R (R Z4935 u76 76) u124 124),Z972,Z972⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5828 u112 112),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2569 113),(R Z6811 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3860,(R Z7509 u88 88),(R u86 Z285 86)⟩,⟨Z1202,Z5072,Z1202,Z1202⟩,⟨(R u36 Z2035 36),Z6090,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2871,(R Z6906 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4458,Z7614,(R (R Z511 u76 76) u90 90)⟩,⟨Z1399,(R Z5266 u124 124),Z1399,Z1399⟩,⟨Z2170,Z6418,Z2170,Z2170⟩,⟨(R u127 Z3152 127),Z7055,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4801,Z7731,(R u15 Z728 15)⟩,⟨Z1542,(R (R Z5648 u112 112) u124 124),Z1542,Z1542⟩,⟨Z2348,(R Z6723 u68 68),Z2348,Z2348⟩,⟨Z3319,Z7162,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z7276 u82 82) u118 118),(R u1 Z41 1)⟩,⟨Z988,(R Z4991 u76 76),Z988,Z988⟩,⟨Z1897,(R Z5865 u112 112),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R Z6830 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3974 u76 76),(R Z7535 u88 88),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),Z5137,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2066,Z6139,Z2066,Z2066⟩,⟨(R u49 Z2921 49),Z6967,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z619 15),Z4630,Z7640,(R u15 Z619 15)⟩,⟨Z1425,(R Z5303 u112 112),Z1425,Z1425⟩,⟨Z2229,Z6543,Z2229,Z2229⟩,⟨Z3210,(R Z7092 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),(R Z4845 u112 112),Z7755,(R u79 Z751 79)⟩,⟨Z1644,(R Z5698 u112 112),Z1644,Z1644⟩,⟨Z2367,(R Z6745 u68 68),Z2367,Z2367⟩,⟨Z3399,(R Z7185 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R Z7319 u88 88),(R u65 Z129 65)⟩,⟨(R u86 Z1057 86),(R (R Z5023 u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1934,(R Z5991 u68 68),Z1934,Z1934⟩,⟨(R u49 Z2705 49),(R Z6853 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4044 u124 124),(R (R Z7566 u88 88) u118 118),(R (R Z402 u68 68) u88 88)⟩,⟨(R u26 Z1305 26),(R Z5176 u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2116,(R Z6195 u82 82),Z2116,Z2116⟩,⟨(R u26 Z2984 26),Z6998,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z688,(R Z4740 u76 76),Z7666,Z688⟩,⟨Z1478,(R Z5460 u112 112),Z1478,Z1478⟩,⟨(R u44 Z2252 44),Z6618,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3241 63),Z7111,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4879 u112 112),Z7812,(R u79 Z787 79)⟩,⟨(R u36 Z1723 36),(R Z5736 u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,(R (R Z7209 u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3794,Z7422,(R u65 Z227 65)⟩,⟨Z1168,(R (R Z5047 u76 76) u112 112),Z1168,Z1168⟩,⟨Z2007,Z6031,Z2007,Z2007⟩,⟨Z2806,(R Z6882 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),(R Z4238 u112 112),Z7590,(R u65 Z450 65)⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨Z2144,Z6323,Z2144,Z2144⟩,⟨(R u127 Z3057 127),Z7035,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z709,Z4762,Z7694,Z709⟩,⟨Z1504,(R Z5503 u112 112),Z1504,Z1504⟩,⟨Z2312,Z6690,Z2312,Z2312⟩,⟨(R u63 Z3265 63),Z7131,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z940,(R Z4904 u76 76),Z940,Z940⟩,⟨Z1809,(R Z5795 u102 102),Z1809,Z1809⟩,⟨(R u113 Z2533 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z7228 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7255 u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z976,(R Z4955 u76 76),Z976,Z976⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5835 u124 124),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2594,(R (R Z6816 u68 68) u118 118),Z2594,Z2594⟩⟩,⟨⟨Z300,Z3868,(R Z7519 u88 88),Z300⟩,⟨(R Z1208 u22 22),(R Z5098 u112 112),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2039,Z6098,Z2039,Z2039⟩,⟨Z2880,(R Z6913 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z531 15),(R Z4498 u112 112),Z7620,(R u15 Z531 15)⟩,⟨Z1403,(R Z5280 u102 102),Z1403,Z1403⟩,⟨Z2180,(R Z6442 u118 118),Z2180,Z2180⟩,⟨(R u127 Z3163 127),Z7067,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4807,Z7738,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2354,(R (R Z6731 u68 68) u82 82),Z2354,Z2354⟩,⟨Z3326,(R Z7170 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7288 u82 82) u118 118),(R u1 Z45 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5000 u76 76) u124 124),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1918 u102 102),(R Z5872 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u36 Z2667 36),(R Z6836 u68 68),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z356,Z3998,(R (R Z7544 u88 88) u118 118),Z356⟩,⟨(R u26 Z1293 26),Z5145,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6154,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2943 113),Z6971,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4678 u112 112),Z7644,(R u15 Z634 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z5309 u112 112),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2237 u108 108),(R Z6563 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3219,Z7096,Z3219,Z3219⟩⟩,⟨⟨Z758,(R Z4850 u102 102),Z7765,Z758⟩,⟨Z1655,(R Z5704 u112 112),Z1655,Z1655⟩,⟨Z2381,(R (R Z6749 u68 68) u82 82),Z2381,Z2381⟩,⟨Z3451,(R Z7190 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z7352,Z158⟩,⟨(R u86 Z1110 86),(R (R Z5028 u76 76) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1938,(R Z5999 u68 68),Z1938,Z1938⟩,⟨(R u113 Z2738 113),(R Z6860 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z406,(R Z4078 u76 76),Z7571,Z406⟩,⟨(R u26 Z1309 26),(R Z5183 u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2125,(R Z6207 u82 82),Z2125,Z2125⟩,⟨(R Z3012 u124 124),Z7009,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z692,(R Z4745 u76 76),Z7672,Z692⟩,⟨Z1482,(R Z5473 u102 102),Z1482,Z1482⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6626,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3249 127),(R Z7116 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4887 u124 124),(R Z7817 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5743 u112 112),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2478,(R Z6768 u68 68),Z2478,Z2478⟩,⟨Z3498,(R (R Z7214 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3816,(R Z7489 u88 88),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2016,Z6050,Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6889,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4322,(R Z7595 u118 118),(R u26 Z465 26)⟩,⟨Z1381,Z5221,Z1381,Z1381⟩,⟨(R u44 Z2148 44),(R Z6350 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3068 u124 124),(R (R Z7039 u82 82) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z714,Z4767,Z7705,Z714⟩,⟨(R u26 Z1512 26),Z5507,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2328,(R Z6703 u118 118),Z2328,Z2328⟩,⟨(R u63 Z3269 63),Z7136,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z950,(R Z4916 u76 76),Z950,Z950⟩,⟨(R Z1815 u100 100),(R (R Z5803 u102 102) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2540 113),(R (R Z6797 u68 68) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3569,(R Z7234 u82 82),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3635,(R (R Z7263 u82 82) u118 118),(R u65 Z31 65)⟩,⟨Z980,(R Z4960 u76 76),Z980,Z980⟩,⟨(R u36 Z1837 36),(R Z5849 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2621 113),(R Z6820 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,(R Z7523 u88 88),(R u15 Z320 15)⟩,⟨Z1273,(R Z5123 u112 112),Z1273,Z1273⟩,⟨(R u36 Z2043 36),(R Z6114 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2902,Z6931,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z556 79),(R Z4538 u112 112),Z7629,(R u79 Z556 79)⟩,⟨(R u26 Z1407 26),(R Z5284 u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2184 u108 108),Z6482,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4812,Z7744,(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5676 u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2359,(R Z6735 u68 68),Z2359,Z2359⟩,⟨Z3352,(R (R Z7174 u82 82) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3701,(R (R Z7292 u82 82) u118 118),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z5006 u76 76),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨Z1925,(R Z5959 u68 68),Z1925,Z1925⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6840 u68 68),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z369,Z4018,(R (R Z7550 u88 88) u118 118),Z369⟩,⟨(R u26 Z1297 26),(R Z5160 u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2104,(R Z6162 u118 118),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z6978,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4714 u112 112) u124 124),Z7649,(R u79 Z648 79)⟩,⟨Z1452,Z5432,Z1452,Z1452⟩,⟨(R u44 Z2243 44),Z6587,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3226,Z7100,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z762 15),Z4856,Z7778,(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u102 102) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6753 u68 68) u82 82),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3456,(R Z7201 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3762,Z7380,Z162⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5038 u76 76) u112 112),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1942,(R Z6018 u68 68),Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R Z6866 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4110 u76 76),Z7577,(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5188 u112 112) u124 124),Z1341,Z1341⟩,⟨Z2136,(R Z6223 u82 82),Z2136,Z2136⟩,⟨(R Z3016 u90 90),Z7015,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z696,(R (R Z4749 u76 76) u124 124),Z7684,Z696⟩,⟨Z1494,(R Z5484 u112 112),Z1494,Z1494⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6639,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3254 127),Z7120,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4894 u112 112),Z7831,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z5748 u112 112) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2525 113),(R Z6776 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3519,(R Z7218 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z262,Z3829,(R Z7495 u88 88),Z262⟩,⟨Z1188,(R (R Z5056 u76 76) u124 124),Z1188,Z1188⟩,⟨Z2025,Z6063,Z2025,Z2025⟩,⟨(R u127 Z2846 127),Z6895,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z481,Z4350,Z7602,Z481⟩,⟨Z1390,Z5246,Z1390,Z1390⟩,⟨(R u44 Z2152 44),(R Z6398 u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u44 Z3088 44),(R Z7043 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z718,(R Z4775 u102 102),Z7714,Z718⟩,⟨(R u86 Z1528 86),(R (R Z5621 u102 102) u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2338,(R Z6711 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3273 63),Z7149,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z961,(R Z4920 u76 76),Z961,Z961⟩,⟨(R u36 Z1821 36),(R Z5810 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2544 49),(R (R Z6802 u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3578,(R Z7238 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R (R Z7246 u82 82) u118 118),(R u1 Z12 1)⟩,⟨Z969,(R (R Z4928 u76 76) u102 102),Z969,Z969⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5816 u102 102) u124 124),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2549 49),(R Z6808 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3854,(R Z7502 u88 88),(R u86 Z276 86)⟩,⟨Z1199,(R Z5069 u112 112),Z1199,Z1199⟩,⟨(R u36 Z2031 36),Z6079,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2855,(R Z6902 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4426,Z7609,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1396 26),Z5262,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2167,Z6411,Z2167,Z2167⟩,⟨(R u63 Z3128 63),(R (R Z7051 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z723,(R Z4782 u124 124),(R Z7728 u118 118),Z723⟩,⟨Z1536,(R Z5639 u112 112),Z1536,Z1536⟩,⟨Z2344,(R Z6719 u68 68),Z2344,Z2344⟩,⟨(R (R Z3316 u112 112) u124 124),Z7157,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z7272 u82 82),(R u1 Z38 1)⟩,⟨Z985,(R Z4980 u76 76),Z985,Z985⟩,⟨Z1893,(R Z5860 u124 124),Z1893,Z1893⟩,⟨(R u113 Z2633 113),(R (R Z6827 u68 68) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R (R Z7529 u88 88) u118 118),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),(R Z5134 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u36 Z2048 36),Z6131,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6957 u88 88) u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4593 u102 102),Z7635,(R u44 Z585 44)⟩,⟨Z1412,(R Z5299 u112 112),Z1412,Z1412⟩,⟨Z2189,Z6534,Z2189,Z2189⟩,⟨Z3201,(R Z7086 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),Z4838,Z7751,(R u79 Z748 79)⟩,⟨Z1629,(R Z5691 u124 124),Z1629,Z1629⟩,⟨Z2364,(R Z6740 u68 68),Z2364,Z2364⟩,⟨Z3380,(R Z7180 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R Z7313 u88 88),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R Z5011 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1931,(R Z5978 u68 68),Z1931,Z1931⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6846 u68 68) u118 118),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z383,(R Z4035 u112 112),(R Z7563 u88 88),Z383⟩,⟨(R u26 Z1302 26),Z5169,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2112,(R Z6186 u82 82),Z2112,Z2112⟩,⟨Z2965,Z6993,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z660 79),(R Z4736 u76 76),Z7660,(R u79 Z660 79)⟩,⟨Z1469,(R Z5455 u102 102),Z1469,Z1469⟩,⟨(R u44 Z2249 44),Z6607,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3237 63),Z7108,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4873 u102 102),Z7799,(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5730 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6758 u68 68) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,(R (R Z7206 u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R Z7407 u88 88),(R u65 Z221 65)⟩,⟨Z1153,(R Z5044 u76 76),Z1153,Z1153⟩,⟨Z2002,(R Z6026 u68 68),Z2002,Z2002⟩,⟨(R Z2777 u22 22),(R (R Z6879 u68 68) u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,Z7587,(R u65 Z446 65)⟩,⟨Z1364,Z5210,Z1364,Z1364⟩,⟨Z2141,Z6246,Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R Z7032 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z706,Z4756,Z7689,Z706⟩,⟨Z1500,Z5496,Z1500,Z1500⟩,⟨Z2300,Z6663,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7128,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z924,(R Z4901 u124 124),Z7850,Z924⟩,⟨Z1785,(R (R Z5792 u102 102) u112 112),Z1785,Z1785⟩,⟨(R u113 Z2530 113),(R Z6785 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3543,(R (R Z7225 u82 82) u118 118),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7250 u82 82),(R u65 Z21 65)⟩,⟨Z973,(R Z4936 u76 76),Z973,Z973⟩,⟨(R u36 Z1830 36),(R Z5832 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2570 113),(R Z6812 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3861,(R (R Z7510 u88 88) u118 118),(R u86 Z287 86)⟩,⟨(R Z1203 u22 22),Z5089,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u36 Z2036 36),Z6091,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2872,(R Z6907 u82 82),Z2872,Z2872⟩⟩,⟨⟨Z512,(R Z4462 u124 124),Z7615,Z512⟩,⟨Z1400,Z5267,Z1400,Z1400⟩,⟨Z2171,Z6423,Z2171,Z2171⟩,⟨(R u127 Z3153 127),Z7056,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4802,(R Z7732 u118 118),(R u15 Z730 15)⟩,⟨(R u86 Z1546 86),(R Z5649 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2350,(R Z6728 u68 68),Z2350,Z2350⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7277 u82 82),(R u1 Z42 1)⟩,⟨Z989,(R (R Z4993 u76 76) u102 102),Z989,Z989⟩,⟨Z1911,(R (R Z5869 u112 112) u124 124),Z1911,Z1911⟩,⟨Z2647,(R Z6831 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z346 79),(R Z3976 u76 76),(R Z7536 u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),(R Z5139 u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6143,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2926 49),Z6968,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4634 u112 112),(R Z7641 u118 118),(R u15 Z621 15)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5306,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2230,Z6547,Z2230,Z2230⟩,⟨Z3213,(R (R Z7093 u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z752 79),Z4846,Z7758,(R u79 Z752 79)⟩,⟨Z1645,(R Z5700 u124 124),Z1645,Z1645⟩,⟨Z2368,(R (R Z6746 u68 68) u118 118),Z2368,Z2368⟩,⟨Z3418,(R (R Z7186 u82 82) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,Z7322,(R u65 Z130 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1935,(R Z5994 u68 68),Z1935,Z1935⟩,⟨(R u49 Z2706 49),(R (R Z6854 u68 68) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4046,Z7567,(R Z403 u88 88)⟩,⟨(R u26 Z1306 26),Z5177,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2119,(R Z6198 u82 82),Z2119,Z2119⟩,⟨Z2986,(R Z6999 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z689,(R (R Z4742 u76 76) u102 102),Z7669,Z689⟩,⟨Z1479,Z5461,Z1479,Z1479⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6619,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3244 63),Z7112,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4881 u124 124),(R Z7813 u118 118),(R u79 Z792 79)⟩,⟨Z1737,(R Z5739 u112 112),Z1737,Z1737⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6763 u68 68) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R (R Z7211 u82 82) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3810,Z7450,(R u65 Z232 65)⟩,⟨Z1174,(R (R Z5049 u76 76) u124 124),Z1174,Z1174⟩,⟨Z2009,(R Z6034 u82 82),Z2009,Z2009⟩,⟨(R u63 Z2814 63),(R (R Z6883 u68 68) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4242,Z7591,(R u65 Z452 65)⟩,⟨Z1371,(R Z5218 u112 112),Z1371,Z1371⟩,⟨Z2145,Z6334,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7036 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z711,(R Z4764 u112 112),(R Z7695 u118 118),Z711⟩,⟨(R u26 Z1506 26),(R (R Z5504 u112 112) u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2319,Z6691,Z2319,Z2319⟩,⟨(R u63 Z3266 63),Z7133,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z941,(R Z4906 u76 76),Z941,Z941⟩,⟨(R Z1812 u100 100),(R (R Z5798 u102 102) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2534 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3563,(R Z7229 u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R Z7256 u82 82),(R u65 Z26 65)⟩,⟨Z977,(R (R Z4957 u76 76) u102 102),Z977,Z977⟩,⟨(R u36 Z1834 36),(R Z5837 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2597 49),(R Z6817 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R (R Z7520 u88 88) u118 118),(R u15 Z308 15)⟩,⟨Z1235,Z5099,Z1235,Z1235⟩,⟨Z2040,Z6099,Z2040,Z2040⟩,⟨Z2883,(R Z6914 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R u79 Z550 79),Z4502,Z7622,(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5281 u102 102) u112 112),Z1404,Z1404⟩,⟨Z2181,Z6446,Z2181,Z2181⟩,⟨(R u127 Z3164 127),Z7069,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4809 u112 112),(R Z7739 u118 118),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5659 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2356,(R Z6732 u68 68),Z2356,Z2356⟩,⟨Z3327,Z7171,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7289 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5003 u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z1919 u102 102),(R Z5954 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2669,(R (R Z6837 u68 68) u118 118),Z2669,Z2669⟩⟩,⟨⟨Z359,Z4002,(R Z7546 u88 88),Z359⟩,⟨(R u26 Z1294 26),(R Z5146 u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6155,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2946 113),Z6972,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4682,Z7645,(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z5310 u124 124),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R Z2238 u108 108),Z6566,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3222,Z7097,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),Z4852,(R Z7766 u118 118),(R u15 Z759 15)⟩,⟨(R Z1656 u88 88),(R Z5705 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2384,(R (R (R Z6750 u68 68) u82 82) u88 88),Z2384,Z2384⟩,⟨Z3452,(R Z7193 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3759,Z7355,(R u36 Z159 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5032 u76 76) u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1939,(R Z6003 u68 68),Z1939,Z1939⟩,⟨(R u113 Z2739 113),(R (R Z6861 u68 68) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4098 u76 76),Z7574,(R u1 Z408 1)⟩,⟨(R u26 Z1310 26),(R Z5185 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2133,(R Z6210 u82 82),Z2133,Z2133⟩,⟨(R (R Z3013 u90 90) u124 124),Z7012,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z693,(R Z4746 u76 76),Z7677,Z693⟩,⟨Z1490,(R (R Z5477 u102 102) u112 112),Z1490,Z1490⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6627,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3250 127),Z7117,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4890 u112 112),Z7827,(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5744,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2510 49),(R Z6769 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3500,(R Z7215 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3817,(R Z7490 u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z5053 u76 76) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2019,Z6054,Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6890,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4326,Z7596,(R u26 Z471 26)⟩,⟨Z1382,Z5236,Z1382,Z1382⟩,⟨(R u44 Z2149 44),(R Z6354 u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3079 44),(R Z7040 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z715,Z4769,Z7708,Z715⟩,⟨(R u26 Z1513 26),(R Z5508 u124 124),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2329,Z6706,Z2329,Z2329⟩,⟨(R u63 Z3270 63),Z7142,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z951,(R (R Z4917 u76 76) u112 112),Z951,Z951⟩,⟨Z1817,(R (R Z5805 u102 102) u124 124),Z1817,Z1817⟩,⟨Z2541,(R (R Z6798 u68 68) u88 88),Z2541,Z2541⟩,⟨Z3572,(R Z7235 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3637,(R Z7264 u82 82),(R u65 Z34 65)⟩,⟨Z981,(R (R Z4962 u76 76) u112 112),Z981,Z981⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5852 u124 124),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2622 113),(R Z6821 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R Z7524 u88 88),(R u79 Z328 79)⟩,⟨Z1274,Z5124,Z1274,Z1274⟩,⟨Z2044,Z6118,Z2044,Z2044⟩,⟨(R Z2906 u118 118),(R Z6949 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4542,(R Z7630 u118 118),(R u79 Z557 79)⟩,⟨(R u26 Z1408 26),(R Z5288 u112 112),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2185 u108 108),Z6490,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3177,(R Z7082 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4827,Z7745,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5677 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2360,(R Z6736 u68 68),Z2360,Z2360⟩,⟨Z3353,(R Z7176 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R Z7307 u88 88),(R u1 Z90 1)⟩,⟨Z1023,(R Z5007 u76 76),Z1023,Z1023⟩,⟨Z1927,(R (R Z5962 u68 68) u82 82),Z1927,Z1927⟩,⟨(R Z2695 u124 124),(R Z6841 u68 68),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z372,Z4022,(R Z7551 u88 88),Z372⟩,⟨(R u26 Z1298 26),(R (R Z5161 u102 102) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2105,(R Z6163 u118 118),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6980 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4716 u112 112) u124 124),(R Z7650 u118 118),(R u79 Z656 79)⟩,⟨Z1464,Z5442,Z1464,Z1464⟩,⟨(R u44 Z2245 44),Z6590,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3227 u118 118),Z7104,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4857 u124 124),Z7779,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5722 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6754 u68 68) u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3458,(R (R Z7202 u82 82) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3763,(R Z7395 u118 118),Z194⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z5039 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1943,(R Z6019 u68 68),Z1943,Z1943⟩,⟨(R Z2750 u118 118),(R (R Z6867 u68 68) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4114 u76 76) u124 124),Z7578,(R u65 Z434 65)⟩,⟨Z1355,(R Z5189 u112 112),Z1355,Z1355⟩,⟨(R u44 Z2137 44),(R (R Z6226 u82 82) u118 118),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R Z3017 u90 90) u124 124),Z7018,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z697,(R Z4750 u76 76),(R Z7685 u118 118),Z697⟩,⟨Z1495,(R Z5486 u124 124),Z1495,Z1495⟩,⟨(R u44 Z2261 44),Z6643,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),Z7121,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4896 u124 124),(R Z7832 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5749 u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2526 113),(R (R Z6777 u68 68) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R Z7219 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3830,(R Z7497 u88 88),(R Z268 u22 22)⟩,⟨Z1189,Z5058,Z1189,Z1189⟩,⟨Z2027,Z6067,Z2027,Z2027⟩,⟨(R u127 Z2847 127),Z6898,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z492,(R Z4354 u112 112),Z7604,Z492⟩,⟨Z1392,Z5247,Z1392,Z1392⟩,⟨Z2153,(R Z6399 u88 88),Z2153,Z2153⟩,⟨(R u44 Z3091 44),(R Z7044 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z719,Z4776,Z7715,Z719⟩,⟨Z1529,(R Z5622 u102 102),Z1529,Z1529⟩,⟨Z2339,(R Z6713 u68 68),Z2339,Z2339⟩,⟨(R u63 Z3274 63),(R Z7150 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z964,(R Z4922 u76 76),Z964,Z964⟩,⟨(R u36 Z1822 36),(R (R Z5811 u102 102) u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2545 49),(R (R Z6803 u68 68) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3579,(R Z7239 u82 82),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30762 ok30762)
