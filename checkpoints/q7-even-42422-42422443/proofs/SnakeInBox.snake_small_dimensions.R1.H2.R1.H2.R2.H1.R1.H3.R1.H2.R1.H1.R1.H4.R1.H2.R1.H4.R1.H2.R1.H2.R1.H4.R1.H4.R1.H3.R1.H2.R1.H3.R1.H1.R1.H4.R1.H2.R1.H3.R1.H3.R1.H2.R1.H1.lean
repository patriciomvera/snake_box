import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s38785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 7231970430594467725324) (lf 57349)) (node (lf 1564815) (lf 123159128334414) (lf 9002956967253887303740) (lf 1564815)) (node (lf 15503843527) (lf 8043744286519220420662) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 1044940128051331110) (lf 7315742763) (lf 7315742763))) (node (node (lf 1188959098322862084) (lf 3227993) (lf 882786898073387028) (lf 1188959098322862084)) (node (lf 15771984011) (lf 7896044212248988041232) (lf 15771984011) (lf 15771984011)) (node (lf 22549217296) (lf 9150666030031676768320) (lf 22549217296) (lf 22549217296)) (node (lf 68727597867093) (lf 1004418178778546244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956877) (lf 3473791) (lf 91266713583654) (lf 9731956877)) (node (lf 31339772796951) (lf 112160655704092) (lf 31339772796951) (lf 31339772796951)) (node (lf 189124053770326) (lf 9150566962934502342742) (lf 189124053770326) (lf 189124053770326)) (node (lf 16980599019) (lf 134155384815704) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 927837191689322542) (lf 7305757431078695960632) (lf 1269787)) (node (lf 1548475) (lf 138552156323880) (lf 1548475) (lf 1548475)) (node (lf 13060808272824844976194) (lf 945860934504169484) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018097) (lf 7748479262460251439112) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204359) (lf 3277117) (lf 8560280119092047478796) (lf 1204359)) (node (lf 1368227) (lf 1080981571400237142) (lf 9002920942854914785348) (lf 1368227)) (node (lf 15570862216) (lf 1117004870257147962) (lf 15570862216) (lf 15570862216)) (node (lf 1639378441399517284) (lf 105014769680426) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403029131) (lf 3162467) (lf 1044916484659019796) (lf 10403029131)) (node (lf 16040452267) (lf 1117004867438575632) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 1080981572004216918) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 909835982755938374) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 112163273441296) (lf 8560118005998136262698) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1116978477548601372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 122610311200831) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 6789032397843495747592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888187405) (lf 123158390030390) (lf 891813887195267128) (lf 18143888187405)) (node (lf 532543) (lf 131956428636200) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 8560235080896750436360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 7231889370199221420052) (lf 4630618117)) (node (lf 56628003266567) (lf 1135043458626453624) (lf 108858899628102) (lf 56628003266567)) (node (lf 129207314800843) (lf 927853686309896256) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1044957721042681906) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940491) (lf 3244397) (lf 8117369124431514189862) (lf 9731940491)) (node (lf 63225878470707) (lf 783712100156768284) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 1117005965339295822) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077785) (lf 122609103208522) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312403) (lf 112163273539612) (lf 9002920928561263624234) (lf 10537312403)) (node (lf 136902151184567) (lf 123156979630120) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 891817738707189768) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 6789149491433807593480) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682637) (lf 112163273834560) (lf 1044936275599753272) (lf 121506840682637)) (node (lf 141300197728441) (lf 1008919577906233390) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 105013293285396) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 666609716570521612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3260753) (lf 9002839851673342902292) (lf 2617434119)) (node (lf 7046897705) (lf 123154966315024) (lf 9003002015344788996178) (lf 7046897705)) (node (lf 120960038027404) (lf 123158187900992) (lf 120960038027404) (lf 120960038027404)) (node (lf 8255332403) (lf 1099000916973879352) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239495) (lf 3449251) (lf 8117414160427787976742) (lf 3154239495)) (node (lf 12416606357) (lf 918836589034422300) (lf 12416606357) (lf 12416606357)) (node (lf 48934106587159) (lf 123159664312404) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641238713) (lf 122609640243282) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 105557613084712) (lf 9002857882564526833714) (lf 12282159239)) (node (lf 138001260044443) (lf 1135009369000722472) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 122604674187272) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 8117369107938839773192) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 113263389204558) (lf 9002893916859104002108) (lf 778267)) (node (lf 1459221259480481796) (lf 864791189650931766) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 1004403883113906214) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 8560054939110678544396) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3227955) (lf 846753701665669132) (lf 90119)) (node (lf 2214830097) (lf 119857706909780) (lf 1098981670956761148) (lf 2214830097)) (node (lf 15503777927) (lf 1117015865104990262) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 91266713640998) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188972292932182020) (lf 3359067) (lf 9002920916466635718676) (lf 1188972292932182020)) (node (lf 1400973) (lf 918839886764048400) (lf 1400973) (lf 1400973)) (node (lf 50033618231379) (lf 981897982155374670) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028083) (lf 990899682979577924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 100066497421366) (lf 9003001991155533185062) (lf 720655664502898824)) (node (lf 65424767508503) (lf 1117004868243882012) (lf 65424767508503) (lf 65424767508503)) (node (lf 104575551798932480008470554) (lf 1135030265761988694) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 122610311331932) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 123158389964846) (lf 8117414170323392626744) (lf 6107389979)) (node (lf 16980091067) (lf 1117005965339246632) (lf 16980091067) (lf 16980091067)) (node (lf 1876163) (lf 76972190007308) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 846751503984590856) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3440961) (lf 6272640663966070390804) (lf 1335435)) (node (lf 19596607528) (lf 123159933640794) (lf 945863681135755332) (lf 19596607528)) (node (lf 58829174300683) (lf 981886979388637242) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211023) (lf 1044957720505810986) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3309923) (lf 6789167522324991524902) (lf 13624270987)) (node (lf 131403384971431) (lf 1008919575892967440) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 1080983771027472474) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 122608834773062) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 123156242235408) (lf 8117414162626811232298) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8855401011470265925660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 860264503768612872) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 8559919828922833928200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 9002902921859335503928) (lf 51129237020685)) (node (lf 1581247) (lf 1135039055815114792) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 1004403881905946644) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 74774039166984) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 7231925398996240449556) (lf 9463472261)) (node (lf 819750800901554310) (lf 918820095554453520) (lf 9003056051943247773766) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 1080976073640771648) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 882810542673657912) (lf 1974385) (lf 1974385))) (node (node (lf 9731940485) (lf 3285391) (lf 7231952430489609371686) (lf 9731940485)) (node (lf 1378164162030886930) (lf 112160655343644) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133264076821) (lf 8855401038958056620110) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 1044957722653294666) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1286293) (lf 963877533110681628) (lf 1044928579286925354) (lf 1286293)) (node (lf 2039993) (lf 927841584031383592) (lf 2039993) (lf 2039993)) (node (lf 139103053652125) (lf 945860934235734024) (lf 139103053652125) (lf 139103053652125)) (node (lf 974943) (lf 8117315064743311228936) (lf 974943) (lf 974943))) (node (node (lf 121508719730829) (lf 107215269298240) (lf 990893080339775544) (lf 121508719730829)) (node (lf 1597507) (lf 1116988373153251374) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118569510) (lf 1004423673115541524) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227927) (lf 6272640659568023879692) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 7748479269057321205780) (lf 10134560903)) (node (lf 1400875) (lf 7084333429808762830864) (lf 1044956066809086040) (lf 1400875)) (node (lf 5302214727) (lf 8043744292016778559552) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 105015977639996) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 3187075) (lf 7748515307749944885286) (lf 13892722831)) (node (lf 16443138197) (lf 8855274910680699322396) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038939215151126) (lf 123159932780628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284664) (lf 120959097602136) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416376981) (lf 117658683621416) (lf 882803390747803698) (lf 12416376981)) (node (lf 9224227824150619963546) (lf 963875879145439272) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668572) (lf 860268902083624972) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445859000902036996286) (lf 7231952413996934955016) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 117661435977814) (lf 8117459208518689669180) (lf 1319067)) (node (lf 13758931077) (lf 8855301946572114755638) (lf 13758931077) (lf 13758931077)) (node (lf 136905372803303) (lf 882810541465698342) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375401) (lf 8560090967907697573900) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 882782498684698636) (lf 548883)) (node (lf 10805813393) (lf 131952334995540) (lf 1044938474891575356) (lf 10805813393)) (node (lf 13356277897) (lf 864793388674187322) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 1099000915765919782) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187977) (lf 3490139) (lf 945837292856688660) (lf 1187977)) (node (lf 1433647) (lf 1008911879311458320) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 1135020369486250062) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 1044942872669577284) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 734172510832263184) (lf 6936777505910978658346) (lf 5570207763)) (node (lf 65424633159703) (lf 8043708243428550230044) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003542139091) (lf 1135030266030424154) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 127558314983528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698127515) (lf 837769597188259894) (lf 7305793459875714990136) (lf 14698127515)) (node (lf 16980123837) (lf 138546787287080) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 1044957718492545036) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8117450172732132589576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7748380189865518874644) (lf 7158066364012550996100)) (node (lf 1368103) (lf 131956429316208) (lf 107759388000324) (lf 1368103)) (node (lf 12175328519691862294538) (lf 1008923976758116410) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 1098971775352168490) (lf 7449927727) (lf 7449927727))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7748398214159633039398) (lf 7453250302387237781643)) (node (lf 1433745) (lf 1080943082922999824) (lf 1433745) (lf 1433745)) (node (lf 51133264076883) (lf 136354475901048) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 1044957722384859206) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 7305793452179133595690) (lf 1220629)) (node (lf 66524279136297) (lf 1135030261869674524) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846287716436) (lf 860278797419986952) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139104664395965) (lf 6936642379230459625480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 909828287046959160) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 918839888777314350) (lf 1581121) (lf 1581121)) (node (lf 958565) (lf 1004410478975811604) (lf 958565) (lf 958565)) (node (lf 3178765) (lf 9003001974662858768392) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 6936804515414115024916) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 1044946171204403274) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 7896134310629814681664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242088) (lf 105015709204536) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112710479093893) (lf 3178869) (lf 828753596807315494) (lf 112710479093893)) (node (lf 16308953267) (lf 1116978477548240924) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 8855419053356566134862) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 1099000918181838922) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 828760193877082162) (lf 5838921751)) (node (lf 32439015923739) (lf 1080963973643681832) (lf 32439015923739) (lf 32439015923739)) (node (lf 9298167940976811278492) (lf 74773166751752) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105583) (lf 6789167505832317108232) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 123158188548160) (lf 1098979471933669432) (lf 8117414157133615939724)) (node (lf 680003) (lf 1117015864568119342) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 122605479493652) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 7231871351402665394188) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3391829) (lf 846758101054357524) (lf 13355835527)) (node (lf 1342130966965370923) (lf 6863008529720864587792) (lf 1099005860212703320) (lf 1342130966965370923)) (node (lf 113813078204559) (lf 9298122889031309770816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 105015977803836) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3416479) (lf 9002893904764476096550) (lf 13892706439)) (node (lf 16443220117) (lf 864776895999770652) (lf 16443220117) (lf 16443220117)) (node (lf 1108007568553951430) (lf 131956428636244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 127556167467096) (lf 2056315) (lf 2056315))) (node (node (lf 12416360585) (lf 138549404860456) (lf 9002956961756329164850) (lf 12416360585)) (node (lf 68723839311931) (lf 1116998268757737512) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668512) (lf 1004393985764278284) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067521) (lf 828737104132898824) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 131955086876784) (lf 909830484728037436) (lf 1826977)) (node (lf 56630687948871) (lf 7896134305132256542774) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 909832139229970470) (lf 16175145189) (lf 16175145189)) (node (lf 3162411) (lf 7305739392490930634764) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 990868890010189836) (lf 1204357)) (node (lf 1581217) (lf 138546787287107) (lf 9002902928456405270596) (lf 1581217)) (node (lf 13289160840) (lf 8855301948771138011194) (lf 13289160840) (lf 13289160840)) (node (lf 13429788193594314408036) (lf 882798991828877354) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3293533) (lf 81371108933652) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 927853683088670736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 131955086458964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147507) (lf 122608700719172) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570256915) (lf 864780748316999696) (lf 7231952432688632627242) (lf 5570256915)) (node (lf 101717107957911) (lf 963856087936303132) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1135043460572610680) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558077) (lf 134148204101727) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 927841589735833654) (lf 8560172056890246201400) (lf 14698111115)) (node (lf 1548445) (lf 1135024762163740712) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 1098983321835044876) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 8117477194329896861704) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73733) (lf 3260741) (lf 747678909252026388) (lf 73733)) (node (lf 30239321546759) (lf 138553499082876) (lf 9003056050843736145988) (lf 30239321546759)) (node (lf 113813212455051) (lf 1135030263882940474) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194319) (lf 1004410480989077554) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 3309929) (lf 9002776811174164250662) (lf 1206973497100812292)) (node (lf 1974417) (lf 1008926172962832400) (lf 1974417) (lf 1974417)) (node (lf 51132995625029) (lf 963883575726997582) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1099000917913403462) (lf 2039929) (lf 2039929))) (node (node (lf 1243039678521843730) (lf 819744752848519196) (lf 882798992701292586) (lf 1243039678521843730)) (node (lf 12953526455) (lf 112161863352360) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218715) (lf 860290892048072712) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606779068) (lf 8117233999950018412552) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506572230805) (lf 1116994973108994106) (lf 8560235107285029503032) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 1008911881324724270) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 1004413777510744084) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 6124985642184786214924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 828743701202665492) (lf 1006706695)) (node (lf 31338833174537) (lf 864770297587630096) (lf 990907372917162066) (lf 31338833174537)) (node (lf 121509793800333) (lf 9150512907644345892928) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 105015709368376) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3252619) (lf 9002839861568947552294) (lf 1171471)) (node (lf 102816619585683) (lf 1008901984511967260) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726246480931749908) (lf 1117015866715603022) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775554745) (lf 1004423677276291154) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1499287) (lf 95668450738216) (lf 9002839868166017318962) (lf 1499287)) (node (lf 138001394393259) (lf 102260219002920) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 1044909887320743944) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8560054936911655288840) (lf 2056431) (lf 2056431))) (node (node (lf 516129) (lf 1116998271643877440) (lf 882808886963765308) (lf 516129)) (node (lf 1728707) (lf 9150422830154240180278) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 860280998456541222) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 9002758782482003574796) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7748515297854340235284) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 8043600150440423374864) (lf 1098999263142969436) (lf 11745452171)) (node (lf 1071978770998018190) (lf 9298140903429819285568) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 909834883244310596) (lf 2007157) (lf 2007157))) (node (node (lf 1140973581) (lf 3359103) (lf 8560235097389424853030) (lf 1140973581)) (node (lf 134153036513428) (lf 8855301932278463594524) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798001593970114710) (lf 1135039055815114836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 7248535640) (lf 8255332411) (lf 8255332411))) (node (node (lf 101165808402580) (lf 864786796906020910) (lf 1044932977333436466) (lf 101165808402580)) (node (lf 1423205656265465914) (lf 117661435084840) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 876647) (lf 1004410478438940684) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 9002839845076273135624) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 138552156905596) (lf 945859281747066940) (lf 1826971)) (node (lf 12027664488512300269574) (lf 981884780365381686) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925227) (lf 105014501244966) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 8117396131735627300876) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3506479) (lf 7305757406889440149516) (lf 90117)) (node (lf 1826959) (lf 1117005968225271886) (lf 990895278289256508) (lf 1826959)) (node (lf 13893165191) (lf 1008923976489680950) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 1044926379995160614) (lf 7449960491) (lf 7449960491))) (node (node (lf 9740061023700435124228) (lf 3277145) (lf 9002893894868871446548) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 1008908580776525840) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470298128) (lf 9298239982621621616704) (lf 184725470298128) (lf 184725470298128)) (node (lf 13724936103172250681444) (lf 107764958036036) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417976457) (lf 3506559) (lf 1098969576328855590) (lf 88520417976457)) (node (lf 65424767508531) (lf 963882480913006620) (lf 65424767508531) (lf 65424767508531)) (node (lf 189124053770324) (lf 9298140915524447191126) (lf 189124053770324) (lf 189124053770324)) (node (lf 16980599003) (lf 1044956066809110620) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378251) (lf 95668451049518) (lf 7453331383668640809016) (lf 1946378251)) (node (lf 12685107357) (lf 113255335444520) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 945832893937762316) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 846751502642413576) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1044912086612508684) (lf 1335431)) (node (lf 1400995) (lf 1117010368419266646) (lf 945863679793578052) (lf 1400995)) (node (lf 1663051) (lf 1135019268766662714) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 122606955724842) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476770955) (lf 3195235) (lf 9003056024455457079316) (lf 11476770955)) (node (lf 11745419407) (lf 1135019265948090384) (lf 11745419407) (lf 11745419407)) (node (lf 133605092909203) (lf 1117010369023246422) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 1004413780866187334) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 89619862028304) (lf 828755797172748330) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1134992876326518812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 120959097626716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 6936606350433440595976) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537319477269) (lf 1080963977066709046) (lf 8117459206319666413624) (lf 33537319477269)) (node (lf 516155) (lf 136354475212840) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1004396185324437524) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 9002956938666584981512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 172037) (lf 3227975) (lf 8560054943508725055508) (lf 172037)) (node (lf 10847144907794660253702) (lf 702640709391581200) (lf 1098987168514900038) (lf 10847144907794660253702)) (node (lf 120410416439435) (lf 112163071623232) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 122607492759602) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537246859) (lf 3260781) (lf 801732000385220646) (lf 10537246859)) (node (lf 1378133375436873746) (lf 819740897712603164) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 64327135158293) (lf 1135020364117213262) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 990902975072010314) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220755) (lf 927831143905607708) (lf 990885382684606506) (lf 1220755)) (node (lf 16711622839) (lf 1135002771930857512) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218701) (lf 1004411577682149384) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007735) (lf 6936723444023752441864) (lf 1007735) (lf 1007735))) (node (node (lf 121508719763613) (lf 927847087293972544) (lf 101162318233656) (lf 121508719763613)) (node (lf 12953526433) (lf 963865983540953134) (lf 12953526433) (lf 12953526433)) (node (lf 7449927719) (lf 81370236518420) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 8117234002149041668108) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3293521) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 7046766601) (lf 1080943082922639376) (lf 1044950569519480914) (lf 7046766601)) (node (lf 990904631520952460) (lf 1080969471202066496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7718199347) (lf 882810542942093372) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 3473785) (lf 8560136018197622521894) (lf 5301985295)) (node (lf 16443187379) (lf 7600896313666168111132) (lf 16443187379) (lf 16443187379)) (node (lf 65426915254343) (lf 1080981565829988436) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956185273) (lf 1098993770618060882) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 13691543592) (lf 7305793456577180106802) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 112163071459368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1098983321566609416) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 8560090965708674318344) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 113263389466702) (lf 7453376421863937851452) (lf 188431)) (node (lf 11953940565910645915652) (lf 7896071254737473241142) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 860290894061338662) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326245) (lf 6789203536828359393292) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3277107) (lf 8117414146134136815628) (lf 155655)) (node (lf 4362346525) (lf 15033720916) (lf 8560280145480326545468) (lf 4362346525)) (node (lf 127008023109831) (lf 1135030263614505014) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 122606687453222) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907719) (lf 3391835) (lf 945837291514511380) (lf 9731907719)) (node (lf 12684976269) (lf 864770298930003984) (lf 12684976269) (lf 12684976269)) (node (lf 63227757764691) (lf 123159128408142) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114419) (lf 990899676537126980) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 105564055560256) (lf 1044926380263669798) (lf 1204243)) (node (lf 30239992635415) (lf 1135019266753396764) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 9150666042126304673878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1098999263142862940) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361555) (lf 1080959579020197934) (lf 8560136028093227171896) (lf 10537361555)) (node (lf 139100906021021) (lf 15033073704) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 122604942458892) (lf 1876131) (lf 1876131)) (node (lf 17248821441) (lf 9002857859474782650376) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3473729) (lf 6789149498030877360148) (lf 1597579)) (node (lf 160535408869380) (lf 1117012565295038554) (lf 9002956971651933814852) (lf 160535408869380)) (node (lf 12175328519692063694914) (lf 123157785247802) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 93465736896554) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3342691) (lf 6936741474914936373286) (lf 11476885643)) (node (lf 131403384938639) (lf 963849490866536464) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 1117012568046501978) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 990900776048754758) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 123158389719056) (lf 8560136020396645777450) (lf 14161240211)) (node (lf 1515577) (lf 1008926173768138780) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 630578720997998600) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 630578721870413832) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569877) (lf 878307492936286266) (lf 909828285704781880) (lf 51131384569877)) (node (lf 1564859) (lf 1135043453861691432) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 860290892853379092) (lf 7315693637) (lf 7315693637)) (node (lf 3227913) (lf 1098953083654438920) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 7305712375291212873748) (lf 10000343173)) (node (lf 1035927981531652258) (lf 702640712344371216) (lf 1098987168515063878) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 1117004870659801152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211053) (lf 1004410481391730744) (lf 7584211053) (lf 7584211053))) (node (node (lf 10537279629) (lf 3457393) (lf 7305739406784581795878) (lf 10537279629)) (node (lf 11289920815357227327506) (lf 85767544438812) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 64327403610181) (lf 9150548944137946316878) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 111057922941002) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1220741) (lf 981874339434151964) (lf 9003056036550084984874) (lf 1220741)) (node (lf 16711688377) (lf 100061195714600) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520908) (lf 945830694914506760) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 115457138689183988937637950) (lf 8560036922513145774088) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 963877535526600768) (lf 9003002001051137835064) (lf 6936696433977169445004)) (node (lf 565315) (lf 1135002771931168814) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1044916484390510612) (lf 16040927463) (lf 16040927463)) (node (lf 3277079) (lf 6567788564747913576460) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 846758099712180244) (lf 11208302727)) (node (lf 32438747488267) (lf 918829991159250960) (lf 120953527566424) (lf 32438747488267)) (node (lf 7449731147) (lf 1008923977160769600) (lf 7449731147) (lf 7449731147)) (node (lf 16443662515) (lf 990895278490615868) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3219847) (lf 882796792335859750) (lf 11745222795)) (node (lf 12685090965) (lf 9150422815860589019164) (lf 12685090965) (lf 12685090965)) (node (lf 103367511432038389123694614) (lf 1080983764853276756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121531563521933496) (lf 120952655151192) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376969) (lf 119857706909736) (lf 9002893911361545863218) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 981890277923356712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 666609717040283660) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105473) (lf 7305739390291907379208) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 119860459233370) (lf 8560181066288524214332) (lf 1319063)) (node (lf 15369543813) (lf 9298023804341949300790) (lf 15369543813) (lf 15369543813)) (node (lf 16175145191) (lf 1004410480183771174) (lf 16175145191) (lf 16175145191)) (node (lf 3424553) (lf 9002812825677532119052) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424567) (lf 8560172032700990390284) (lf 9518817189505810874372)) (node (lf 12953329821) (lf 136350381572180) (lf 9003056046445689634876) (lf 12953329821)) (node (lf 15637995657) (lf 7896071256936496496698) (lf 15637995657) (lf 15637995657)) (node (lf 1126030764498567338) (lf 860288695306485802) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1138699) (lf 3539291) (lf 9002956945263654748180) (lf 1138699)) (node (lf 25841409253391) (lf 8855301925681393827856) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026183699) (lf 117661435084884) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549861) (lf 1044957722250641476) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422740499) (lf 89619861667856) (lf 8560090984400371990570) (lf 3422740499)) (node (lf 93696104730989123407855638) (lf 1008919576698273820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 9150666044325327929434) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 1099005860212703327) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 7748515317645549535288) (lf 12550627475)) (node (lf 12953559197) (lf 981902372551442472) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 105012756578316) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 8560172030501967134728) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3178821) (lf 747678907909849108) (lf 1089541)) (node (lf 30239724216359) (lf 136354475565176) (lf 1098986069003272260) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1099000916034355242) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3211625) (lf 8117333095634495160358) (lf 1155085)) (node (lf 1974447) (lf 1116971880478834704) (lf 1974447) (lf 1974447)) (node (lf 48933972369477) (lf 138553499156604) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 108858899685446) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 89620666974236) (lf 7453367404769078444074) (lf 46731190509573)) (node (lf 66524816023593) (lf 9150666010240467468316) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567320846287716380) (lf 1004393985495842824) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975708) (lf 7231790284410349322248) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 123157785894970) (lf 9002920936257845018680) (lf 85837127663781805736280084)) (node (lf 70922862567481) (lf 864786791604420654) (lf 70922862567481) (lf 70922862567481)) (node (lf 827461) (lf 891794096455729172) (lf 827461) (lf 827461)) (node (lf 3244301) (lf 1044909887589253128) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 7231952420594004721684) (lf 13221666949)) (node (lf 3825541159) (lf 9297861653864642740240) (lf 111057922883658) (lf 3825541159)) (node (lf 121509793849541) (lf 8043708263219759530048) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 122607895248952) (lf 16175194345) (lf 16175194345))) (node (node (lf 13758472325) (lf 3277173) (lf 8117396146029278461990) (lf 13758472325)) (node (lf 12550824083) (lf 1134992876326158364) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 9150566958536455831630) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 115461539430482) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10256777044238822162438) (lf 1116982328255512604) (lf 8117396152626348228658) (lf 10256777044238822162438)) (node (lf 67623924949035) (lf 1135007169977434152) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135028616763637916) (lf 122604674023432) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105567) (lf 6936741458422261956616) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 123158390112320) (lf 7305793462074738245692) (lf 8117414155484147122316)) (node (lf 1614019) (lf 1135030263077634094) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1098983322371915796) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 747674509863337996) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3424597) (lf 9002857866071852417044) (lf 11208417415)) (node (lf 1342130966160039946) (lf 7084369458605781860368) (lf 134148204101720) (lf 1342130966160039946)) (node (lf 1071978770998051014) (lf 1008926176184057920) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 891820484734795844) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3441021) (lf 7748542329347709157414) (lf 13892968591)) (node (lf 103366442500244) (lf 7896071240443822080028) (lf 103366442500244) (lf 103366442500244)) (node (lf 999917328870719638) (lf 136354475212884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 127550328922200) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458889) (lf 138546787147816) (lf 990889780731117618) (lf 12416458889)) (node (lf 68723570860061) (lf 1135012667535654952) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 860288693293219852) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 8117396129536604045320) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 131955086458947) (lf 8117477222917199183932) (lf 1269911)) (node (lf 47834057990151) (lf 8043708257722201391158) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016101) (lf 1004413778718703654) (lf 16712016101) (lf 16712016101)) (node (lf 3244331) (lf 7453313345080875483148) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1044912086343942156) (lf 1335429)) (node (lf 1843361) (lf 981902379597906006) (lf 909834882774548548) (lf 1843361)) (node (lf 127556637982856) (lf 9150449853951027707962) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429788193594314408036) (lf 1004410480452206634) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885902347) (lf 3342685) (lf 1098959680724205588) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 112159850397712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 136353133035604) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 1098986074036666436) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570453523) (lf 864770297789153296) (lf 7453313361573549899818) (lf 5570453523)) (node (lf 101717107859607) (lf 981870486714220572) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 9298276037806919712880) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 134155384815724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698373275) (lf 107214598209590) (lf 882806689282687032) (lf 14698373275)) (node (lf 2072765) (lf 123159932780584) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 1098955282677751820) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8560199052099731406856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9002758786880050085908) (lf 4630585349)) (node (lf 56628540153895) (lf 1117024659922944112) (lf 1098986069003436100) (lf 56628540153895)) (node (lf 129207314784459) (lf 9150666026733141884986) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 1004411580500721714) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094371930122) (lf 3342697) (lf 6936777503711955402790) (lf 1206980094371930122)) (node (lf 131954281660560) (lf 1117015862554853392) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045651) (lf 981897974504915022) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 1004418179181199434) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243039678052057092) (lf 837759151358033948) (lf 9002893906963499352106) (lf 1243039678052057092)) (node (lf 1515703) (lf 927837185984806952) (lf 1515703) (lf 1515703)) (node (lf 123709890977949) (lf 882810539452432392) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054572732) (lf 8559955857719852957704) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 945857084065988664) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 8855301942174068244526) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 134155989721284) (lf 945860935041040404) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375377) (lf 6789068428839538032652) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 8117396136133673811988) (lf 1543577607)) (node (lf 57728185999399) (lf 112159850037264) (lf 1044950569250914386) (lf 57728185999399)) (node (lf 120960038027460) (lf 9298086860234290741312) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679251) (lf 122607895412792) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 3375481) (lf 7231970444888118886438) (lf 3154255887)) (node (lf 133603213598867) (lf 6863008536317934354460) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400518164) (lf 1135030265225117774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456441) (lf 1044950569250971730) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1761431) (lf 100066497314856) (lf 7231970451485188653106) (lf 1761431)) (node (lf 102816351084699) (lf 981886979388424232) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 1044957718224109576) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 6789203534629336137736) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 1116999922857476160) (lf 8117450201319434911804) (lf 778273)) (node (lf 1613893) (lf 9297996782744185028662) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 860285396503117862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 6789167508031340363788) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3490135) (lf 882786896731209748) (lf 1122313)) (node (lf 15772016811) (lf 9150404794865009737744) (lf 1099005860212736104) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 1080987068757049408) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 1004413780731969604) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140957193) (lf 3383707) (lf 9002956955159259398182) (lf 1140957193)) (node (lf 134153036562580) (lf 9150449837458353291292) (lf 134153036562580) (lf 134153036562580)) (node (lf 66526426882133) (lf 1135043453861691476) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255266907) (lf 14966161496) (lf 8255266907) (lf 8255266907))) (node (node (lf 101165137297544) (lf 878307492130979886) (lf 9003056040948131495986) (lf 101165137297544)) (node (lf 1423205656064114716) (lf 15034056744) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 942183) (lf 891789698409218060) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 7231970428395444469768) (lf 17249050865) (lf 17249050865))) (node (node (lf 1237135) (lf 113260637093966) (lf 8117513251714218213436) (lf 1237135)) (node (lf 12027736546106338197510) (lf 123157516812342) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449976939) (lf 122606687289382) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 8560117989505461846028) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 7453331359479384997900) (lf 155653)) (node (lf 8191210140627507527822) (lf 1135020366734786638) (lf 1044938474623008828) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 1008926175512969270) (lf 15503909063) (lf 15503909063)) (node (lf 8255266859) (lf 1044957720237375526) (lf 8255266859) (lf 8255266859))) (node (node (lf 1188972292462395396) (lf 3293529) (lf 891794095985967124) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 8855274904083629555728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 22549495824) (lf 9298276011418640646208) (lf 22549495824) (lf 22549495824)) (node (lf 13724918087124272316500) (lf 107758515585092) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9731940489) (lf 3539327) (lf 8560280133385698639910) (lf 9731940489)) (node (lf 31339772698647) (lf 123158993797148) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1080987070233444438) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1044957723861254236) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 7748479288848530505784) (lf 3959660571)) (node (lf 16980091067) (lf 963883575726948392) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 1004418175020449804) (lf 1925349) (lf 1925349)) (node (lf 17249018049) (lf 8117414143935113560072) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3375425) (lf 9003056020057410568204) (lf 1597575)) (node (lf 1466531) (lf 1135024766928781398) (lf 8117513256112264724548) (lf 1466531)) (node (lf 58829979639883) (lf 1008919578711539770) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1004423674591936554) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3228003) (lf 1098959680724369428) (lf 13624254603)) (node (lf 16040452263) (lf 927820693713305616) (lf 16040452263) (lf 16040452263)) (node (lf 133605361344659) (lf 1135024767532761174) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 1004418178912763974) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 79170474893328) (lf 7231970447087142141994) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8043744272225569259548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 12818677855) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 7231754255613330292744) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477261) (lf 1116992774085738550) (lf 8560181064089500958776) (lf 33537319477261)) (node (lf 516151) (lf 138553498501160) (lf 516151) (lf 516151)) (node (lf 7047258181) (lf 1004400583371014164) (lf 7047258181) (lf 7047258181)) (node (lf 3408135) (lf 990866690986934280) (lf 3408135) (lf 3408135)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 9002776801278559600660) (lf 4630683653)) (node (lf 10847144912192706764806) (lf 6862891436130552741904) (lf 9003002008747719229510) (lf 10847144912192706764806)) (node (lf 129206509461643) (lf 963882483328925760) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 1098983324385181746) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093899) (lf 3309933) (lf 9002812839971183280166) (lf 112710479093899)) (node (lf 1378164162030911539) (lf 837755296490520604) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 51133264076869) (lf 8043744299713359953998) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528305946681) (lf 1004423676739420234) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312403) (lf 89620667334684) (lf 1044928579018358826) (lf 10537312403)) (node (lf 1581241) (lf 837769590141796392) (lf 1581241) (lf 1581241)) (node (lf 123709890863261) (lf 909832137216704520) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007727) (lf 7231871349203642138632) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 927848738507571264) (lf 1098979471933505592) (lf 121506572181645)) (node (lf 17248559289) (lf 981880382318870574) (lf 17248559289) (lf 17248559289)) (node (lf 7986798631) (lf 122605479329812) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 8559955859918876213260) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79187223900077411688054791) (lf 3342673) (lf 7305757411287486660628) (lf 79187223900077411688054791)) (node (lf 57728185999369) (lf 1116971880478474256) (lf 9003056058540317540434) (lf 57728185999369)) (node (lf 120960037978252) (lf 1116998268757901376) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577896691) (lf 882808887433527356) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 3506553) (lf 846767996659007526) (lf 9731956875)) (node (lf 12685041813) (lf 837755298235498524) (lf 12685041813) (lf 12685041813)) (node (lf 65426781003799) (lf 1117010363385823316) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284712) (lf 1098993765584724050) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 113260637044776) (lf 7748515314347014651954) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 927847081589604392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 1098953083654496264) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 9002812823478508863496) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 13691543636) (lf 7748524327043827548220) (lf 516111)) (node (lf 11953940565910645915652) (lf 8043645207327418089526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 846767995786592294) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 7231925394598193938444) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3309875) (lf 8560136003903971360780) (lf 548871)) (node (lf 4362346513) (lf 15033073731) (lf 990895279363031100) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 918839889582620730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1098983323579875366) (lf 16846250187) (lf 16846250187))) (node (node (lf 1122439) (lf 3440987) (lf 8117513229723985657876) (lf 1122439)) (node (lf 1548429) (lf 7896071233846752313360) (lf 1548429) (lf 1548429)) (node (lf 63227623530515) (lf 1080977173957705806) (lf 63227623530515) (lf 63227623530515)) (node (lf 16980549875) (lf 1004423676336767044) (lf 16980549875) (lf 16980549875))) (node (node (lf 1543675923) (lf 10939433027) (lf 9003056034351061729318) (lf 1543675923)) (node (lf 65424633258023) (lf 927827290783072284) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1080987070501879898) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1099000919389798492) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361547) (lf 1116988376039227438) (lf 846777892263657528) (lf 10537361547)) (node (lf 1581245) (lf 131948912214056) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 1004423672578670604) (lf 1925351) (lf 1925351)) (node (lf 9482761497348356702400) (lf 7748515291257270468616) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335443) (lf 3506497) (lf 6936723450620822208532) (lf 1335443)) (node (lf 160535408869380) (lf 1135026963804553306) (lf 990899676335767620) (lf 160535408869380)) (node (lf 12175256455500754599946) (lf 1135009369000935482) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 122606955888682) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624369291) (lf 3424615) (lf 7231889380094826070054) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 981863889644453904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 1135026966556016730) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 846770195682263082) (lf 14161436819)) (node (lf 35737953558569) (lf 1080987066341130268) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 860268901815189512) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 6124985639985762959368) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 112163273785402) (lf 8117477220718175928376) (lf 51131384569869)) (node (lf 1564855) (lf 1008908582789791790) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 882810540257738772) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 8560280116893024223240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3195211) (lf 7748434233061047418900) (lf 13221568645)) (node (lf 1035923583015338118) (lf 7895909104260166680592) (lf 8560235117180634153034) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 1135019269169315904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194665) (lf 1004411580903374904) (lf 7584194665) (lf 7584194665))) (node (node (lf 13758505101) (lf 3482023) (lf 7453313359374526644262) (lf 13758505101)) (node (lf 12550856883) (lf 123155771621404) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 9298122896727891165262) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943288) (lf 122609103372362) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237015) (lf 123156242333724) (lf 1098971775352274986) (lf 1237015)) (node (lf 1531963) (lf 963870381587218472) (lf 1531963) (lf 1531963)) (node (lf 1008927827197264028) (lf 1004418174752014344) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105595) (lf 747672312182259720) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 981890282822516800) (lf 1044936275868319800) (lf 8117288054694580748428)) (node (lf 581699) (lf 1008923975952810030) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1044957719029415956) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 6789149493632830849036) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 8117414150532183326740) (lf 13355786375)) (node (lf 58827831894059) (lf 783705505637187600) (lf 1098999263142838360) (lf 58827831894059)) (node (lf 100949364644899552838074382) (lf 8855401031261475225664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880275) (lf 1044938474623066172) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3375485) (lf 8560172046994641551398) (lf 13892706443)) (node (lf 16443220153) (lf 918839887569354780) (lf 16443220153) (lf 16443220153)) (node (lf 135804116164807) (lf 1117012562409111636) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 122610311200856) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10805747849) (lf 15033720872) (lf 9002902918560800620594) (lf 10805747849)) (node (lf 1548349) (lf 123158187737128) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1004384090159480844) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 7453313342881852227592) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 15034056867) (lf 891816087560699964) (lf 1319055)) (node (lf 1026932878448541828) (lf 123158994010166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712016103) (lf 891817740720455718) (lf 16712016103) (lf 16712016103)) (node (lf 3457321) (lf 6936804511016068513804) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 882782500026875916) (lf 1106053)) (node (lf 15100813469) (lf 136352529055828) (lf 7453376426261984362564) (lf 15100813469)) (node (lf 15637979273) (lf 8043645209526441345082) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930667) (lf 1004403883382341674) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1812045835) (lf 3244381) (lf 990873288056700948) (lf 1812045835)) (node (lf 61026049810471) (lf 9150449830861283524624) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 119860458373204) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863588) (lf 107764958199876) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570224147) (lf 783715955024183312) (lf 9002812842170206535722) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 9150512887853136592924) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 1117024664016584816) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 1099005867393450088) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111123) (lf 878307492667850806) (lf 882806687940509752) (lf 14698111123)) (node (lf 16980123837) (lf 123159664312360) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 76973062479884) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 882780301003620360) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3195205) (lf 8117315071340380995604) (lf 872488965)) (node (lf 25841275035655) (lf 136354475827320) (lf 9003002007648207601732) (lf 25841275035655)) (node (lf 120410416455883) (lf 1080987068354396218) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194347) (lf 860288695843356722) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3228009) (lf 8560054953404329705510) (lf 15944059559941)) (node (lf 1581201) (lf 1134986279256752144) (lf 1581201) (lf 1581201)) (node (lf 64327403610195) (lf 1117024662674407536) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 122608834936902) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243008891726479364) (lf 85766403588124) (lf 882798991359115306) (lf 1243008891726479364)) (node (lf 1405158271937331240) (lf 9298239962830412316700) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1567320846287667228) (lf 1004396184519131144) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1153060609606975676) (lf 7748299118475156291592) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280076) (lf 123158390063162) (lf 945857082723811384) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 7896071250339426730030) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 1004411578487455764) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 9003056017858387312648) (lf 3260685) (lf 3260685)))) (node (node (node (lf 882786900221427845) (lf 3342667) (lf 7305739396888977145876) (lf 882786900221427845)) (node (lf 2751782921) (lf 783705503087001616) (lf 9003056054142271029322) (lf 2751782921)) (node (lf 112713566560397) (lf 1008919579114192960) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 990896933730746424) (lf 17248952553) (lf 17248952553))) (node (node (lf 13758603405) (lf 3309941) (lf 8560118003799113007142) (lf 13758603405)) (node (lf 16308986035) (lf 6862972507520915324956) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 9298140911126400680014) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 115455096979538) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237139) (lf 1116999920441557020) (lf 8560118010396182773810) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 864793387331960872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232406172) (lf 990866691188293640) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105535) (lf 7231889363602151653384) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 1080969474624847936) (lf 7453367414664683094076) (lf 8117414157133615890572)) (node (lf 1630403) (lf 7084387493895012302902) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1098959680724262932) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 8560036924712169029644) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 7305793440084505690132) (lf 13355901063)) (node (lf 1342130966965346314) (lf 918834389205827600) (lf 1044956067077619804) (lf 1342130966965346314)) (node (lf 999912930287337614) (lf 8855419045659984740416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 1004411581708681284) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 8560199068592405823526) (lf 7600842263877932630150)) (node (lf 134153036562610) (lf 8043645193033766928412) (lf 134153036562610) (lf 134153036562610)) (node (lf 1108007568553951382) (lf 138553498501204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 127558314950744) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302433935496) (lf 819750800632234030) (lf 1098976173398622258) (lf 828750302433935496)) (node (lf 68723839311901) (lf 113263388508200) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 882810539720867852) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 131955087138928) (lf 8560199080687033729084) (lf 1269903)) (node (lf 56630687883271) (lf 1008919578443104310) (lf 56630687883271) (lf 56630687883271)) (node (lf 16712081641) (lf 945860936248999974) (lf 16712081641) (lf 16712081641)) (node (lf 3260715) (lf 7748461250260765179916) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 76973062422540) (lf 1597573)) (node (lf 15100813457) (lf 123159664943190) (lf 8560199085085080240196) (lf 15100813457)) (node (lf 127556637982856) (lf 112162668970042) (lf 127556637982856) (lf 127556637982856)) (node (lf 1639371844329750628) (lf 1004411579963850794) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033517067) (lf 3318163) (lf 8560280123490093989908) (lf 5033517067)) (node (lf 11745452199) (lf 123158993698832) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 138552156323924) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 1098986069003329604) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 878307490117713936) (lf 828755795830571050) (lf 10134659219)) (node (lf 135802102669479) (lf 123155771981852) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 107764958093380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 5460866824533992112136) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8043618171440365453450) (lf 981884785264377910) (lf 9002893914660080746552) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 1080983764853276712) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 945830694444744712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 6789167512429386874900) (lf 1409392645)) (node (lf 30239724199943) (lf 1135039058432458864) (lf 8117513257211776352326) (lf 30239724199943)) (node (lf 120410282221707) (lf 9298239979323086733370) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943823) (lf 105015306551346) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094170578948) (lf 3178861) (lf 7231925408891845099558) (lf 1206980094170578948)) (node (lf 1466419) (lf 1135030261064368144) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 123159127425102) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440295513) (lf 111063492919370) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 909820589123387434) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 963865983540641832) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766861) (lf 882780300131205128) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609204125884) (lf 9002677715489687502856) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730843) (lf 1135009369000796218) (lf 9002956965054864048184) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 123158993944622) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 945837291984273428) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 6936642381429482881036) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 8560117993903508357140) (lf 2617319431)) (node (lf 57727112241161) (lf 79170474672144) (lf 115455969394770) (lf 57727112241161)) (node (lf 990904631520952460) (lf 963875879145603136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 1098983324787834936) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 3408249) (lf 7305757421183091310630) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 7084369465202851627036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 9298276019115222040654) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1044957723190165586) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 102265520603176) (lf 7748479285549995622450) (lf 12282159251)) (node (lf 138001260109995) (lf 123157785034792) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 105012488142856) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 6936777487219280986120) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 1135012670153392192) (lf 8560172059089269456956) (lf 221207)) (node (lf 1459221260487139394) (lf 918839889314185270) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 1004400584578973734) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 6936741460621285212172) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541129293829) (lf 3178841) (lf 8117450179329202356244) (lf 22541129293829)) (node (lf 12550758539) (lf 7084387473004291375120) (lf 12550758539) (lf 12550758539)) (node (lf 7583948817) (lf 1117015865776078912) (lf 7583948817) (lf 7583948817)) (node (lf 66528306159701) (lf 945863686705791044) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2214731789) (lf 3408255) (lf 990883183661350950) (lf 2214731789)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 1008926177660452950) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255135803) (lf 134153237332056) (lf 8255135803) (lf 8255135803))) (node (node (lf 101165808402568) (lf 112161864310830) (lf 1098976173398786098) (lf 101165808402568)) (node (lf 12953559227) (lf 131955086458920) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 1004411577950584844) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 7305757404690416893960) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564823) (lf 963883583041880142) (lf 8560235109484052758588) (lf 1564823)) (node (lf 12027736550504384708614) (lf 1116992771199762486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 990896932522786854) (lf 8255283307) (lf 8255283307)) (node (lf 3408175) (lf 828739304498331660) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 548869) (lf 3162419) (lf 7748479264659274694668) (lf 548869)) (node (lf 1318945) (lf 117660831105108) (lf 103361341489212) (lf 1318945)) (node (lf 14430036103) (lf 8855419040162426601526) (lf 14430036103) (lf 14430036103)) (node (lf 7181262891) (lf 105014501408806) (lf 7181262891) (lf 7181262891))) (node (node (lf 1188972292932182022) (lf 3342681) (lf 9002902902068126203924) (lf 1188972292932182022)) (node (lf 1548459) (lf 9297996761853464100880) (lf 1548459) (lf 1548459)) (node (lf 1728595) (lf 113263388557390) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 122608700555332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10805715085) (lf 95668450910254) (lf 990883184735125542) (lf 10805715085)) (node (lf 65424767508519) (lf 1080976071224852508) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 1117015867252473942) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 120953527591004) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 123156980588590) (lf 846777890921480248) (lf 6107144219)) (node (lf 12685107357) (lf 123159127375912) (lf 12685107357) (lf 12685107357)) (node (lf 1990885) (lf 105012756414476) (lf 1990885) (lf 1990885)) (node (lf 17248952545) (lf 8560136001704948105224) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1098955282677858316) (lf 1204363)) (node (lf 19596115972) (lf 123159933378650) (lf 8560235113882099269700) (lf 19596115972)) (node (lf 50033081278475) (lf 9298086856935755857978) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 1044928579018416170) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 3260771) (lf 6567806593440074252326) (lf 11476787339)) (node (lf 96218744414351) (lf 7896134284241535614992) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 123159933714522) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 108858027212870) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 846770194340085802) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1008923974744850460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 134153237332063) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8117197971152999383048) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 1135007172595253302) (lf 891813888537444408) (lf 33537050976269)) (node (lf 516143) (lf 1117024657037197352) (lf 516143) (lf 516143)) (node (lf 860261) (lf 860288693830090772) (lf 860261) (lf 860261)) (node (lf 3178761) (lf 1044909887320686600) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3293511) (lf 6936777493816350752788) (lf 565253)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 1044943972449714246) (lf 100617059360903)) (node (lf 129207314768011) (lf 123158994092096) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 1099000916571226162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13758472331) (lf 3342701) (lf 6936804525309719674918) (lf 13758472331)) (node (lf 1378164161762451474) (lf 864776894657396764) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 64327672078421) (lf 1008923978100293710) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926621024345) (lf 1044946171204460618) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537312389) (lf 107212853379100) (lf 8560280135584721895466) (lf 10537312389)) (node (lf 16711688377) (lf 112162400288808) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 1004413776705437704) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 747672310840082440) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730837) (lf 105564055699520) (lf 8560280143281303289912) (lf 121508719730837)) (node (lf 9445602264933595545760) (lf 123156979941422) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 9002677717688710758412) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 7453331363877431509012) (lf 9597689991)) (node (lf 10920940896786378440712) (lf 1134986279256391696) (lf 1098993765584830546) (lf 10920940896786378440712)) (node (lf 1695823) (lf 1135012667535818816) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1004411581171810364) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 3539321) (lf 9002857875967457067046) (lf 9731956871)) (node (lf 16443220147) (lf 1008908581581832220) (lf 16443220147) (lf 16443220147)) (node (lf 103367511432038939215151174) (lf 1135024762163740756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 1099000918718709842) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659209) (lf 113262784528424) (lf 882803389405626418) (lf 10134659209)) (node (lf 9224227824150620029082) (lf 105558753935400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474209) (lf 1099000913752653832) (lf 141302345474209) (lf 141302345474209)) (node (lf 1958079) (lf 6936804508817045258248) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 13691805780) (lf 891816086218522684) (lf 86441664369572614215221262)) (node (lf 15369609413) (lf 1008911881861595190) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860028456) (lf 1004406082137194534) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 8117369110137863028748) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3326259) (lf 846753703007846412) (lf 155659)) (node (lf 1319069) (lf 15033983060) (lf 9003002003250161090620) (lf 1319069)) (node (lf 15637995717) (lf 7600923351756606799930) (lf 15637995717) (lf 15637995717)) (node (lf 16846250155) (lf 1098969576328912934) (lf 16846250155) (lf 16846250155))) (node (node (lf 1122437) (lf 3473755) (lf 8560235087493820203028) (lf 1122437)) (node (lf 12617859212) (lf 8043645186436697161744) (lf 12617859212) (lf 12617859212)) (node (lf 63228026216531) (lf 1117005970976735310) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 1044942878508122180) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422724115) (lf 15033720899) (lf 1098969576329019430) (lf 3422724115)) (node (lf 65424633258007) (lf 7896134290838605381660) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733439179) (lf 1117015867520909402) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 127550597431391) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550643867) (lf 1135002774548742190) (lf 9002857885863061717048) (lf 12550643867)) (node (lf 12953559197) (lf 136347495596072) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1044912086343999500) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 882780299661443080) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3522881) (lf 7231871355800711905300) (lf 1597587)) (node (lf 19596607492) (lf 131956429054064) (lf 1044942872669519940) (lf 19596607492)) (node (lf 12175328513094792527882) (lf 8043744288718243676218) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927759) (lf 1098983323848310826) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624500363) (lf 3539303) (lf 7453250308979743342630) (lf 13624500363)) (node (lf 1581231) (lf 123154966675472) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 131956429389936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1044943972181205062) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 1116982327450206224) (lf 9002857878166480322602) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 1117015863360159772) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 666607518017028104) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 6789068426640514777096) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85835946946058649289785356) (lf 102265520816186) (lf 8560199078488010473528) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 9297996778346138517550) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 882786897200971796) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 990866692060708872) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 9002812830075578630164) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1008892088101863440) (lf 990902974870650954) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 927847081992372288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8657969261) (lf 945860937456959544) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537246853) (lf 3506545) (lf 7748461264554416341030) (lf 10537246853)) (node (lf 12282388627) (lf 1080949679992406044) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 1008926177123582030) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 1098989367538212938) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838659591) (lf 123158389817372) (lf 7231952437086679138354) (lf 5838659591)) (node (lf 33539064487979) (lf 123157516566568) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 105012487979016) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105591) (lf 9002758780282980319240) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 981891934036115520) (lf 9003056044246666379320) (lf 8117414157133615939732)) (node (lf 614467) (lf 1008926174976098350) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 81371108990996) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 6936723446222775697420) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3375445) (lf 8560136008302017871892) (lf 11208351879)) (node (lf 1342104577880973322) (lf 1008901983706660880) (lf 127550597431384) (lf 1342104577880973322)) (node (lf 131405532717255) (lf 9150548936441364922432) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 1044957721713770556) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3391869) (lf 882796793678037030) (lf 11745222791)) (node (lf 16443187349) (lf 7600923335263932383260) (lf 16443187349) (lf 16443187349)) (node (lf 135804116164759) (lf 1135026961187029076) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410180968632) (lf 127550328864831) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416458901) (lf 15033983016) (lf 9002920932959310135346) (lf 12416458901)) (node (lf 35738222026781) (lf 1080969471201902632) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 860278797688422412) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 7748461248061741924360) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 15034056899) (lf 7748542341442337062972) (lf 1564833)) (node (lf 1630279) (lf 1117004869988712502) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1004411579695415334) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506473) (lf 7231952416195958210572) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 8560235083095773691916) (lf 1138821)) (node (lf 1319057) (lf 138549404860500) (lf 891820484265033796) (lf 1319057)) (node (lf 15570878660) (lf 1008911882130030650) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930661) (lf 882810541734133802) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 3277149) (lf 1044916484390453268) (lf 2885787659)) (node (lf 11142112669538808283150) (lf 9298023783451228373008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 15034056788) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 107759388057668) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 837759150552727568) (lf 6936804527508742930474) (lf 3422773267)) (node (lf 101717107957927) (lf 9298086840443081441308) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1135039062526099568) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 134153237332076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 112163273752630) (lf 8117450199120411656248) (lf 12550627467)) (node (lf 139101174472861) (lf 1080981565829988392) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 122604942622732) (lf 1925283) (lf 1925283)) (node (lf 3252619) (lf 9002893888271801679880) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 8560036929110215540756) (lf 1409359877)) (node (lf 56628003282983) (lf 138553498820732) (lf 1044942872938086468) (lf 56628003282983)) (node (lf 129206509478091) (lf 1117015865373425722) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194343) (lf 882810542271004722) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3260777) (lf 765703203366191142) (lf 9887580933094851559428)) (node (lf 1974465) (lf 1008923973939544080) (lf 1974465) (lf 1974465)) (node (lf 48933972369429) (lf 1135039061183922288) (lf 48933972369429) (lf 48933972369429)) (node (lf 9150697582724241866934) (lf 1098987168514957382) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046450943836164) (lf 783715955829489692) (lf 8560172049193664806954) (lf 10182981046450943836164)) (node (lf 11511308769138242404392) (lf 9298275991627431346204) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 123709890977997) (lf 860288693024784392) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345000124) (lf 666607517547266056) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 8117513249515194957880) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 8043645202929371578414) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 909808494965243924) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 1098953083654602760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3457359) (lf 7453313349478921994260) (lf 1105927)) (node (lf 7046766631) (lf 819734300642836496) (lf 1098989367538319434) (lf 7046766631)) (node (lf 121509793849485) (lf 8855365002464456196160) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541480) (lf 1004423675531460664) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7526974222789667537028) (lf 3342709) (lf 828753598149492774) (lf 7526974222789667537028)) (node (lf 16308920467) (lf 783712102706954268) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1080987069696573518) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 122609640079442) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237127) (lf 1134996726765027356) (lf 828760195219259442) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 112162668757032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1004423672310235144) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 8117333079141820743688) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1080971125838446656) (lf 7748515319844572790844) (lf 270359)) (node (lf 1663171) (lf 8855274924974350483510) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1099000914557960212) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 747674511205515276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 7453367392674450538516) (lf 13356032135)) (node (lf 12550791339) (lf 7896026197850478526480) (lf 9003056064037875679324) (lf 12550791339)) (node (lf 1071978770998050958) (lf 9150566950839874437184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 909834889686761540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3539325) (lf 909818391442309158) (lf 1187857)) (node (lf 134152768077972) (lf 1008911880116764700) (lf 134152768077972) (lf 134152768077972)) (node (lf 1108007568553853078) (lf 1117024657037197396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332443) (lf 12818677848) (lf 8255332443) (lf 8255332443))) (node (node (lf 87970997764232) (lf 837765199141748782) (lf 9003001997752602951730) (lf 87970997764232)) (node (lf 1423172670715281436) (lf 13690896424) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942181) (lf 882782499154460684) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 828737105475076104) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 136353133650040) (lf 909830486070214716) (lf 1564827)) (node (lf 12027736550504854511682) (lf 9150512902146787754038) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117024664621465828) (lf 1004418176765280294) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309867) (lf 828739303156154380) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 1098955282677694476) (lf 1138823)) (node (lf 15101075617) (lf 123159665205334) (lf 909834884116725828) (lf 15101075617)) (node (lf 15570878600) (lf 123158994042938) (lf 15570878600) (lf 15570878600)) (node (lf 1639378441600868458) (lf 1004418177033715754) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9597722763) (lf 3514795) (lf 9003001981259928535060) (lf 9597722763)) (node (lf 11745452175) (lf 1080976070419546128) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 123159665279062) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 1099000917779185732) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 112161125957648) (lf 8117396148228301717546) (lf 10403094675)) (node (lf 135801968418983) (lf 1080949679992766492) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 12818571352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 6124949611188743929864) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1286173) (lf 123157517459510) (lf 7453376419664914595896) (lf 1286173)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 860278798225293332) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8117513223126915891208) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106501) (lf 3162439) (lf 6936741465019331723284) (lf 106501)) (node (lf 56628540203047) (lf 1135043456478969976) (lf 990900775847395398) (lf 56628540203047)) (node (lf 129206375243915) (lf 9298276008120105762874) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943791) (lf 1004423675128807474) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094371930116) (lf 3195245) (lf 7453286337776762372134) (lf 1206980094371930116)) (node (lf 32439284424723) (lf 9298275985030361579536) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 1080977167783460942) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926621122617) (lf 111057050468426) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1243039678521843716) (lf 878307490923020316) (lf 8560199070791429079082) (lf 1243039678521843716)) (node (lf 12953526455) (lf 981880382318559272) (lf 12953526455) (lf 12953526455)) (node (lf 121510733389981) (lf 1004410478170505224) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056887) (lf 6272640657369000624136) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682645) (lf 112163072270400) (lf 990893079266000952) (lf 121506840682645)) (node (lf 12953559225) (lf 927837186387722286) (lf 12953559225) (lf 12953559225)) (node (lf 7047274567) (lf 1004418175557320724) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 7231790286609372577804) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 828743702544842772) (lf 4764803079)) (node (lf 3825541129) (lf 963849490866176016) (lf 1098993765584666706) (lf 3825541129)) (node (lf 112713499443340) (lf 981890277923520576) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986896947) (lf 1098979471933562936) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723147) (lf 3424633) (lf 846767995316830246) (lf 5301723147)) (node (lf 12685090995) (lf 9150404801462079504412) (lf 12685090995) (lf 12685090995)) (node (lf 48934106587207) (lf 981902372551442516) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283577) (lf 115455969452114) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 105564055535656) (lf 846774592386596914) (lf 14429642899)) (node (lf 138001260109979) (lf 1080966172666970152) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 74774039224328) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 7231925392399170682888) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 1135014321366990912) (lf 882808888305942588) (lf 221199)) (node (lf 1459212463387459588) (lf 7600923349557583544374) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66528037642281) (lf 860288695038050342) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 765688908372852748) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061023700435124228) (lf 3211609) (lf 8560172037099036901396) (lf 9740061023700435124228)) (node (lf 15772115115) (lf 918836588229115920) (lf 15772115115) (lf 15772115115)) (node (lf 22549495886) (lf 1135030264285593664) (lf 22549495886) (lf 22549495886)) (node (lf 68727597867109) (lf 945863680263340100) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 1044926379995103270) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 927853683893977116) (lf 31339772796967) (lf 31339772796967)) (node (lf 189121973370964) (lf 8855419057754612645974) (lf 189121973370964) (lf 189121973370964)) (node (lf 16980599027) (lf 134148203995224) (lf 16980599027) (lf 16980599027))) (node (node (lf 101165808386184) (lf 112163273687086) (lf 7231970454783723536440) (lf 101165808386184)) (node (lf 139101174472891) (lf 136353133035560) (lf 139101174472891) (lf 139101174472891)) (node (lf 942147) (lf 1004413776973873164) (lf 942147) (lf 942147)) (node (lf 17249050817) (lf 7453331357280361742344) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826967) (lf 123159128072270) (lf 945859283089244220) (lf 1826967)) (node (lf 14430101703) (lf 1135007169977679926) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 1004423674323501094) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 9002839847275296391180) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p38785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16049788620845b169c116484b8b8e018c1fe47a984aa1e7e11580830f2f1f6c3c9c8eb0f511e462cf8793238216dc8ca8047045e1e4c8e085b5238a1f843cf883b0f2e461c3ec8791109616dc8ca91c325f23fdc1e580470b3e16242c383e5262e12fc97a91b5235612b42ff850508620274145911c8f2f1f843cf883b0fba1e5c4608793238216dc8ca83cb008e16d48e291c30b3e1c741f2862125ea17fc8d5479b80be02123c9c79b1ee200e43c946ef8fb208b2375c6ef0e9e1baa3c9c79b1ee2167c8e18263045619342cf87db0fba1e4c3cb88b31182178c990c5790c394c1698587dca5eb135c26884bf20b246fc8da812325e94bee131822aa5df1f743cb87b310d54b7638d862090d700d43f2c0fb01711e6e96e91c50b16161c3cd8027012621ac2bd857d0cba4544982919523864c848d580af014a44747fb803f25f61f643c887e50fe209d4977834d21a20b7412b82fd26520912990c79b23864b748e2886b0cb646d42bf857d0126009c2cf85890b0e12b4282864d08624aac30e530587b64c1298dc837261319343cb88c10c394c1696e85dd0b7521ae43591c2a5eb16242c384bf25e921ae96e85dd0b3e16ec43583cf0bfe10448d0864d0b7e187497fc58125e322f447488a090d71e6c2cf91ab014a3fdc43590d125de1fc43c887d926454bbe3cd91ab015e44743008093003e162c2c1827305220932435c79b014a3fdc01f80af223a18042ee92dd0b76167c2e0825704561f643c888a10b020f34993479ba5ba47142cf858b0b121614982931b232a01348e1803125fe4164021932125de43442e093090fb21f7c3c8879b1142234c99291bf10d60f3c2ff8580a5df4b748e293050b16162498d9195009a00c499092ff20b2010c8e1859f0b0a160c97792f1049a44741488601045e1f643ef87910f361fc44698273264a02748df886ba356114c43553218cb619748da812d22a14bbe97f905900864b748e2859f045a1f7c3cd88d30fba1e5c460931b232a470c9779325264246fa992c71b09aa1a1a977d2ff20b2010c96e91c50b3e08b43ec879111421f7c3cd931b232a470c977911d0c024c948d583cf0b0216fc99353258b3e16242c2886b90d6113a977d3050b16160c97752ffa60a162c2c492dd238a4c6c8ca804d0062042c2cf85850242454432e92ff04521f643c8880705920d34992911d050a4cac14e90d0a657161496e91c5260a162c2c4931b232a0134018812122a2042c32e859f25fe08a43ec8791100e0b241a69325223a0a1414887e50b82090c994c063264f10448d05325a5ba4714982858b0b124c6c8ca804d006204848a8865d0216167c8e192ff04521f643c88807058e0bf409191b511420f442c186010b02170412790d0a5ff4c142c585831ca2394c12b90d1049a0a8c97f5323807e08ba990c45323564c7e326931d8bfe187298dc04707964b748e2931b00964164974883b0f3e1f84970531b808e4c1496e91c50b3e162c2c48031262e20ec3cf87e12633011c117531787964ba41f29059097e048c8da53158c021872989c71d0c3d4c461078178a60b01ac868859f04ae470c9828228a61f0f84310930d906e4c2e46c88c0a613167c12b822aa60b01ac86882570b3e4c12983c71d0d0d4c163ed8793116601b48d093038b7e4c0632685e2a5bb4b742dc9195008e4bea97fc58b0b12012c018816d02394bc62c5858304ae4bc296ec7e10f3e20ec2dc9195008e0f2c2cf83e090d721ac26a84c3237e143c8da486b90d6234c96e86870e3646fa97ec79b11a61a1a97dc59f045d4be601f91c50b3e08bc1e5859f0b12161c3ec87e10f221e7c425883b07ca4ba426884bf20b246fc8da8123095a141428791ab013217fc21852f78d6a059419252f5a36a143c25652f3909623a441952f1a1a24bbe14e824ca5db01042d9822aa5d705b40b38204a5d316bc02284d707c94b9e2cc858725cb11641f652e38986044409e52e18b6208ba96fc6b502ca13d296ec5050a1e46d41e8865b0222126a96dc13d25b31f7c3e1c8c90f854b5e42588e90f614b5636b86dd0ed14b4e0d480bea5a31b4c40888fb11b54b3e2af8570a5930f5c96446238ba20c6c039824e8c3f188c2ba861ea59b05bc0b48204a59717fc31052c98c2202bc22652c78e1a0d92957c5790bc5047608f811d040911de32284768e7b1594322847a8e771cec3a6873c800f001c00192ae8fcf159423b47a38f461f9a423c89d108d4b16474884aa5870f4c1f6483f8f2220fa954c3d325514b0647487f0a57f210442652bd80064aee3008272a57318042ff9132a56f1e6c43552b5800e0004959c5bf07f54ac63c988b290171e6c40548418f262102957c5ff085d1fde21788530fed4ab631092ab909623a445e52a98b720fb2429c79f10a54a9e47487e4901320243f9c8d90fe51ef646687bca54b057c0b18030a54705840ae8030a543055c0aa8030a53f1c0c0c88520a53b01dc127529b8ac210d423b5299903223ec47643bb87420eea94bc0a7053e0a1294ac1eb03e60742949c20f02b205f2948c7550ea606e40df8204a51f07b40fa81d0a51b134425c91bca5171d543a6827d06d14a263aa874d031e0d9a943c06f00e60812942cd0f09f633f293ec05124f94a0e25984c521194a061e584cd07bd49fe01c8043007e3c7293ec45507d9) (ReplayFast.packedGroup 6 0x228645285808faf228c2c047d5914216023e9c8ab0b011f2e454858083cf1f540f347c98fae079a3d2c7d303cd054e3e481528f431f2c0a940658f4a0192009c7a100251e763ce80128f331e6400947958f2a004a3c7c78f002550462d4822ea81f014c961435587460d521abc3a306ad142e2ac850a89cf156c27344e98ab613a2275c55b09d511b62ae846c885b0f3c2164431879e10c2215c3cf0855126e1e8849aa507133494153e387564f8a2b8c55f0ae14e9e1d493a6a76f08849db52e587a64b929c4c56327114f0611193c0a75b0eac9d653bb87b24eea1c8c34507214d262ec9348a707181c9c1534787ae4d1a9a8c67526a14cbe1eb932ea5d30f2c974540d8b5a4c8a97cc3a325f14ce61eb933890970f3442552e780a24b9a963c3ab258d4a7e2a0929e855b0ebc156447b8aca11ea93ec3d724f914762b0851c88a30f5c228444b87ae112a224c3d7089111d62b2847488e7159423944798aca11e2191c3ad06450c9e1d6832686530eb419444a787b2129a1b5c3ab06d50d961d5836486c70eac1b1424f8442093a125c221049509461108250a52f088c94b44af87b212ba254c3d909510926110824889f3158c27c44f78ac613da27ac56309e90c861d68320864b0eb419242dd844a0b72142c223050910361ea840c889b0f5c226444f87ae113a256c3d9095913c62b184f089e7158c27943c787520f1a94dc639253514962b085248a431584290451f8ac2147a291c5610a4515ae2af856a8ad3157c2b4456f8abe15ba9fac3d527e94fc61a193f0a76b0f649da52df8ac64b7a97bc3ad25ed188e1108622a817014c954540980de4ceaa03d29d049e174420e424d8bb20932a02d3eb2076440c26690f0a80701141f1540182224f523f5c8e10fd521ee44f887a9027238440953ff84ee0d8a9fec17108414fee34283e3107623529f4c10f27a94f2e9f493caa7f301bc077933aa7ef086c0be42ab8ed20aac10253f580ee176420640ef81de03ac01843e387960f8a9f9c591004a4cea9f8c3ad0d560564192528b832e4a2a9f7d3db0cad4fb69f684b5099e132c83c53eda7da130c25f907aa7db422c26b922289570f6425553eba7d643ac26b9032a7d7133c265902ea7d34fa481884d721d14fa626184bf205d4f9e0ad93cea44f082c1b78185036521de26b84c3244d075e0c2855b27ca1224444888b11f623c43e688770366075c27447d190621f429f2c1890dfa122428553e38e0a0d929f0c4fb18d54f7e27d8b94a7b718dc31a859c9e4f0eb40ac832091bf238446f4f1da7b63c9c0d581ad1e393c9e79c81a71e4d4f762e885f6a7b73cc479181a91f094f668419233096e48aa9ebc74f0eae1cca9eac3cb008a04ec7d883e2895719d425553d3831a030c0e553d18ef61cd29e7c5630d62101427b53cd8ac64a749db86b109ed4f2e81d90fb098243c29e4cdd71dce130474f53c7843605e2255c12d09554f162958d0ea787061c2448508a7830f5c308859c8adb157c10d877d0ad94b9602892e486cf0eac1b353bf83d207cc0ba53bd895a129c0af84f68ff3208c3fc43ed88a60fb29ddc12309594ee69d993b685070b740188283032e0da29dbc06b049d4ed62b08563094d4ece2eb85d50ed14ec613b8364a75f083c0ba53ab87b2048c25553a9a7524eaa9d6c70506cd4eae8fd84b724054ea626484bd035647e2978c77b25e14e9e3bf83c6a74b0f6425553a391721eb644e87aca7430564193539fa43211a4910539d844217441254391875208641c883c6a737036c14d47a38b8a197c1868581048a1e8c455436987560da29ccc3ab0e0a0da290fc6010c0e487a9cbc6430c7e16721efc3cb07bd4e5604b82748ae31e1c2b853938b4a0f8a9c8c601012e4dac13a938fa5821ec29c6c7570e9a1bb29c5c76f0e494e260ad84f48fef0f3c30387f727054e1e02083e4a70b07a40f98176a707027413a43e58b560f9241dc89d10754e060f481f302f94dfe088804309864b849bed2d902751f1644e87c4a6f7195432987689f6320f43e3c8230f8d3e467cf8fb1097e3e429bcd37909aa12f47d153799f3e130c7d853778b1a163c388529d8bb24a7210fc3a90f16087c1e353758efe1ce29b9c62b074e036c14c53718ee20ee29b7c3cb0b560f829b6c5a9007208ba9b5c09710d523062d4871d0c411fc62d688bd118223a446c87f10fba4da695e822ea6cf16b43008097264609cc9b2d2c10fb14d8e99e87790ed14d861ea85650ac610329acc78b26b11b6e36d86e30ed14d7e267813aa6bb0ab405480f308994d6e04e8272900f23a440353598abe087c2b85357842e4d560748108a6a7097c12a90c882ff16c42d6923a82f705ec0f5817ea6a304b42574313874a0c4a9a7c79310694d3601d83e0a6970f5403880f3081909361108077054a09329a4c31725394d1e052844aa68b20943fdc8fb0ff54d0e0f7820102114d0610c933f82b605f2994c69f26514cf638086ff0b394cee110824ca6730294226529d84424a7299bc5b50dc217da99ac7030a821ce2999c1870a194cc63158233053511de2b280f308ed4cbe052844ea65b1504995c39d0e754ca61d282330c560a6c0f18314a64f013c08e8030a62f056410c833f02f94be637e818906a94bd61d5870d25e318d43b441d58ac20eac387876883a7074c0f481d49167)) (q (ReplayFast.packedGroup 6 0x10446985541808654fe09d92d9045554f6331811b093154ee3e2813aaa7304ec3e187df045d54de342953591ae54ce3f1822eaa6319a49dd552f875a0ebca96c06b049154ae1d186f51149535e0f681f529ad54a60239527a8c60f72a92c4a309f151fe339947eaa470b5c097866905ed54860218226aa3f086c0ad856f2a3b1d3c27b551ba9c21142a8cc1f30a49545e0ad8176aa2b02a404f845eaa2700e412f85b12a230214a87c797045554369a783deaa17066c387852081cf1e0c37440e581ca039c01854158f0650523dfc7bf077954260c286f506a9541e1c49398aa0b087496755038d46054418a5501a54600c41678324a9ff0b4c1b353278146088c99354fd8a5a14ac67a54fb8d3e0c52a7cd4f9239a1b1493d54f98d821b248e854f7835606b47e054f582ca13e2a79c18b039553c60958127040953bea2a815905ca05e2a37cb8116ae51bc56454ed831e0e0c0e554eb8de614a49c554e98756063c102549d81e218e4a4e54e7831e0da2a72c1910876148aa71cd15157611f466c54e18c8a03cc23c542781da509aa67c151299d537e40d8826a9bb4d1414c544f8dfa513aa6dc18f275953663798726a98353040d954d781aa072aa6ac16509ed534e0ad84f6902b205445654d187b20f5c28f54cf8d460c4aa66c43d0332148aa63c435298d532e0a886a3273553260ca8204a98f1d343a88523298b07d43f34c338dea1bcc61954c3a8a206d2a60c7cf103952fe40d87fca97b056c9ae54bb83ea148aa5cd2b10fad52de95888348117074c94781d10212012c045948ca96b1c3413f8368a9030eaca4054b380964ec401854b187fe11caa57d20920d6135c8ec54ad9f0a095487054ab9046061c37981e709c2142aa54cf8904aa4392a53d39d294b4a7420f54a382b205e2a50c19b06cd527e3be93c2a91f09f4a47549d880611e2a4dc3ff082d52662c2932ea92f0eec0da94958f9e20b2a17c77d285d524e13b828ea92351841f145478efa151aa47c2d9006151b60c2946ca91b062c0c68030a8db0dcca36548b8cd24eaaa44c74f0eae1ce2a43c7b9118d5216142828ea9071ab43b454818e120d9ca3fc66f0ed151f63198298a8f71794a3cd2b10fb551de3868368a8eb1f641175473830a0dbc0da544186ea5102a38c26926e551be0c2946d8dea0d5aa35c77128d30eec39394679192209aa26c147289950c60c89430a8cb4ac445f54178efa150ca0b5463845651863f1883ca8bf09ec309545da5460c9aa2dc70f0a49516606480c10061515e2aa8522a8ab05641925453809e035aa28c7d111ed513e0c4850ca89b0504018544b83da07ec0bb54498ba2511e035933aa88b18ec32b54438ba24ceaa20c771077550fe3c393c2a87b1514a1dc2150ad550e60fa8108a86f086c2b55435830e14b4a19c6f30a1950c621a8522a6af02449ab542f8a8615a2a16c5ad28575034a14d3050c41509e21c80b0a84b10d423b542380f60fbc20c5421886a066c3878522a83f0ffc23c875f09ed5076105941b8eee0eea3dfc7bf1059151e2a39414a8330a342325417843a15baa0ac2150add504e0c386f3280f122428553ff8c660a6a9fcc5d1276d4ade95b8838a7cb1bcc28553d9919222aa9e6c1fb02f94f0e10d92cea77b085496753b988ca117c21a854ea763019c0348204a7431e743e5539b83ce22a29c9c63908f14dc62d793faa6bf18e432b535d87fe13da44fc6f3113d4d6e39285a90e4d0a0e112828285570ebc15541d78a56075a9a6c3d927794c3e1e5930ea6670884a035329875a4e82992c22127714bc61eb935ca5bb0cc499447a980721ea2969c22127f14ace11093cca5034fb49ec49058ab24f0a481c03726bd240601e92d291ff16a499248fd8b624c1a47dc5a925b923e61d593fe91e315649f248ef80764e4a475c70125e11fde04e87f687db0f5c1f648e9874e4e6a470c3af276123661d0937087cb0f2c1f248d387964d32466c60726b5227e2ac9332913b0f34959489180864b821dec3a107790a661d3829888670f3c21943f7879a0fda1fec3cd07f90c561d2831485370e9c14d4297874e0a5a217c3cf085d0ee61d083b8876f0e841db43b587420ed21f0c3cb07c120c6022928087bb0f2c1ee449987a212621fcc3cd07f10fee1e683fa892b0f4424a449d87a2127224bc3d1092d14262ac85088a1b156428647c990621f22417c831105d207e418881e902b20c440a4805906220120f3c89f03cd1f3e44f87ce90b3227c42c4823913e22423dfc89f0f7d004e41180128fc7208c3f147b990461ee23d7c8230f5d203e411880e8f3b22743ce4899913a2262442c89d1109218e44e88628f6f22743db486d913a21b2465c8cd1195215e46688569003233440047ed919a1fb2451c8e1114521ce470887290f3238443c48c991e223ba445c8f1111521c64788870903723c440d48a591f622923d2c8fb0f49222647d888890eb23ec43a481991f62062408c8fb10211e8646487a0915f232446948979192225a441c8c9110520864648820902f232440b489591b2225242fc8d910bd213e46c884e8f6723643d9487f91d621fa42ec8eb10b91f5647487d48f1f23a43c7486791d2219a3a5c9010e9522b6482874a915723f43a548a992061d2a453c8ff0e95229647c874a8b9322bc2e448a3915a17222c0c8a70b01) (q (ReplayFast.packedGroup 6 0x558c1d783a91dc60f8c41e88370fc64c2c70982e305760a2478b8649262a38ba709c0471c2608aa771c4cd09823b4a72cc019004e035a709c04713e60ebc1d482530576396414486491c261804727c3e3261a18726ddc10b27a9369e1ba8b549a5b558c6dd8d2d1b4e0b8c6e984bf1a91358e02393fa9a93011cab34d2d93e6094cab18dbb008e08ac3f0883b07c612cc6e0407f9b3e01fc6b480f713e6041469687a980ba1ea203fc9f31ac6094c07b8e89008e558c11587e10f8a1eb403f8e4f1dc6549c26081051a91549ea9389f3008e54fe129953eaa4f042cad44ee3aac6135c08295ad1a91393e4f9804704a608ac3f087c52ac6360408884c10275358e74480471b3e558cac78d631b0235a46b995d905c636626b1c0f7008e558caee80911c9e358c26b95269ac70b8c07b956313e63b8caed8d629c9f27cc7278d372bb71304aed55d9abb208aaaeed5631b76369c1718dd3097e03dc4f981051a5a576e02e95a4ab1f27cc12a958f1ad20414696558f808e558cac78d811ae60b8c6cc95d7abb22242ac7c9f304aa563c0828d3705c6358aac7c9f304aa011cab1822f020a57646a44e899b3e558c4f98d751cfa36b40218e892bae576411582552b1d5766261811126f9575e07b804313e63a6c1718e4904a608ac3f087ad00fe563e0828d3a80ff017403f4e899d2a3a241468e629d13010cab18e7d07560eb411787d90fc21f7c3ee92c10f8a22bc98593071d3619ac16e8019004e563c0cf81ab01ae3a2422b8e772ba657561448e16aba7180431083732705563e0888134a60f130c32d93069b3f27cc174959b0b2a0b841728d9f1aea3924ac782531c2e08a43ee930b1cc63a6c74a86011181367e17082e92ac60af4ae98d9f008e52449704d9f808e27cc6cf82532a4d563e1d583af2b1d574eae98ee309663bf2ae9c4cb097e3b4aae8d5790459573e26083e2ab9b0ebc1d482baab97180447d55a18a0e10c2982c2291c0f4c1430e4d6f80be56824f9cd6f13e61d9c3aa8e070cae0ebc1d495c0ab9302f429692caab8f020c9d185e2ab8b027430395c388d210baae0c0cd05754bbe04b92eeab7f0d3caa952b588d2001c95f92b4ab7b16fc2f155b9ab722312addc5a10b7e19342f194650c3956e63db958cab6f4afc21749f393e6381ca9787670eaa56d61d783a92686195c15d55b3875e0ea49a182baab631e5ca9055af8cd24e92ad6c1110275376e2ff8dda9cbb1c6c9874e358e4237f26cfce5d05d238d26b7c9f31ade367aad5c595050956a608883ab075a558c16e866b1dc5569e04b80991c2e560c73b55a580760f8c9a78082ab47211c3e54e8f80760f8441e87af0109376e324861c9b3f376c6cf85a70b663a3a6cfcddb1b3e27caad0c46907f5567e45d959d8fc608a2acdc3ab075a566609082dc97fb0cb45fe55978a1e129aacac3ab075a0ebcaca8248a8c7011ca31559580420b742c7824aab2720f4ac8c7e32819563e0518284ab1b025c05c4d9f9b3e55eca978d3aab1720cc1f05463a8c60f82ac4c7e110764dba6cfc07b1b3e106aac3c7e30455561601c822b00be1f843d68084ab070eac1d795818c2202bc1424ddb93e60eb41d78ddb0b06092aaa1c039045951eea3c85e2a55b18043ea4e079ade27ca700c469013237c6303842e9bdb00549614ddb9bb627ca6f4c5a728f608b26efc55d01c6079a6edc3ad075e4b0c00a82489bb31e743f04d9f875a0ebc2ec807704a12a9e26f8469154d35be1d683af273934c62fa86e493e7377c6cf957d1bd234c402992c31bbe367cabe8de91a62502c4f9875d0ece1d542db8e010cae381c399864d1bb632da698ce070b5a37646ed92ad2afa37a4aa1803f1ade381c6ec84551be200e46988003085e11a42088decaa87381cabe8de92a8635bc22a8df11bb637f62d6822f260a4b2a6edc9f31bfa377c6cf871b1bb5550e6ec85ad13e637f46ef8d9f281a1f74985862111f6376e3908dda9c1b007c06b4de3aa6620f24f9c9f32afa37a26edcde305e238324f9cddf1b3e381cac095691c0219346ec940b1c1a376c3b387550cae503c2cf89f30c3a22f446387d50fc616fc1148ded04c6550aac0d57d1bd2114c22c8e071be235bc2d68dd9007e503404c957f8fb21f843ee92c50f6e4c2c21780b908fa1872abec5b32af7011c11795798fc220ec1f05577a88255b6a4a81b2aad316dca075567a92208baaa2c5bf07ed377eabb8ddf2ace38326fcc50f265d37d607d80829bbf55dc6ef8dfd099237e26efd569008655b43f087c5026a1eb4abb87550ec637e426684b71bd237d4ab785b90cd235bc0d38de305da1cc46ef86950dda1054698825f2a8955deab4804326fa55b2abac36f06ea30b2ab6c043045e16cc2d38de92ada3802ab9c1a916391a1636084cf0d094c2698487dcaae3193430e556f8b724b92ab6c13103fa07bcab5c41502ed556633486949bb71974aac8ddaaad304440878df52ac6376aab3c4cf1bf15596021813aaac70eac1d69561825a19d416e555f851a0beaaaec5b72ab70144961555987560eb432c865b05ba04b46fa554b8f9e200a6ecc6012a963762aabd30b0c355556aa380b8aaa7000c002827510120b22aa8c50f0aa5553e40288acaa9b025c05e554b87560ebc2fc85ff050a02bc6f855498c024e52aa3c7b30fb9551607d8088aa87) (ReplayFast.packedGroup 6 0x4d847564e93813217fc21880992b91229e46f88a68f571eac0414e0581f62aba6e6c457268d36ee03185c707f5356e9da8587258521463ca8427909e57a21fac06d26c104de78883f51d2616ac2b1856110a2364421381371dba584c2548dbb1b9904de78883f51d2616acb108491091e38146ad813710660f7209bcf1107ea3a4c2d581371d9217fc1e792c5085e11a4758806d26c216f43ea4e059e220fd474985ab026e3b242ff83cf0ac6159401d88d310664b1421784691d624fd4702805d0f1d109e42881371d92157c2b28427197921461fa96251d250fd6b11885107ea39063ad87530abe158422c854b0a9a072439a43f58eca1d4c32b83f51dba58847208489026e3b24101855f03e2159465e8cf108d211f47588aaf08220422720c3f51dba588c78a8d91096a3bd26c8c5610abe33a2428c3f51dba588c78a8f11026e3b243ad87530ac23c1439984bb0a0e1c6c67743f5ac26373409b8ec90ac6158425493b50042163c2c393611d620fd423496231e2a3c4409b8ec90eb61d4c2b295e91b224b94782873309aa1c6c66143f58ac2158c2548021276a163c9b08eb10b0e006496196231e2a584c6e683d326a23904087865d1e2216a409b8ec90bfe0f3cb10885110a6213c45787cb11fe0fd478284591b22026401e8794ac47588c77a962103fe07c426f8eb1082258f60bb82ef02f958ee00c84a8ac4f158c2b085650896112401395df8b2a12ba09bc5630ac204dc76e85652bbe114401384a8abbf04dc76e859527694ba6aef883c826f58842b28561026e36449a38455014a11442c685630aca3bd4aeb96269c53157c67a4137ac6a02cc14781371b9a052478896351c524ba4b1cc7b72c6f1f84a0656358ac21594b17c0af0c221142974c03f1e2256349748e932c5e03ec6ad562fac423bd426f84111d614ba61e8855f0ac24ba425c84bf2c6a3c12974d593270d04de09b8f109cdf114cb1741379cde00f4088813107a258840ff81f11dea05dc26f84b71d6204dc3e1841110724e1c7494e6f8abe15840cf81a9034e3c1473792e92c6b3c54b19c7310a9d4ba60d48f05033e130cb1981a91e0a067c2af85610a9a06a4782845325d23a4ab19c55f0ac258c6389854eac5f15842b2844b0892005c2c292c2a5d3158c2b080450b5e4ba441e88390f8e22bc09d86870216044432c84af1db958b62b185612c19589e26f8eb0a8fb038ca3e5625ac4e58946e65627ac26589c77a5621ac4258ae3b287530cad58a627f887f90fe20d2b13c4b31db95886b10855f0ac6327ab12c4d709823c54b11d6111db91eae3d987aaac4358842b1855f1a0958862af85630aca331c23e8ab7019a587e101855f0ac607c42b28cc71a0a11f455b8091021158762af85630ac233f2b0dc777076d5866a338724aa1f543c04456178966584c6c25615824612bab09c5630ac2583ab08c6692769583e09184a8ac1b0f649a84d719afa4fd46b8560b8e1e066c1b454698ee21bcca344e4f8bfe16ac72753ad870a4eb2b04c7810dd952dea5b85e2ac0f1b2412d85e4ac0b53c49d2543983d250e2ad0c06304854be62e895e284830264ad040658faa025c960939504e60f44433878f093612640a780e104820fd497c881b00c955fe04c85ff2afd580e3e187b490db21b440656018ebe195aaffd2ff2ae157de24385272bed57f636084fcabf7069c97155f98e061472afbc51d0a0e325296dc1a725b608baafac4df2bba324aaf9c611089d51e62d0930328f208aaaf8c29d267557be07d80be8233026405c409587a2046404a878eabdb064429255eb801221aaaf4c0990bfe10baaf3c5bf00be0fea6b7c5bf1add579698381a711aa1f1497155e3862e093aaf0c7050e69577e3e3813aa6fb4df4a0655dd82b613caaedc7570e9e57663498734a9eb1ad4a7a55d7881a01b421055d5807e00e4792555384fa065c1b1549182360b246d3822e8aef554c2bb82290fb24b044039490aaa70b14aa9880b0fbe089a3fac043069e043c13a87f52582202c3ec82c92b5b15dc11755a98cd2525e28793baa9230b14161857d001e09d26ccc5b3263135a63ba83b927f61b3a04dc09b1ad236626d5c2c71b4f201c3ec4d99851a35d26b4c09b03fa07bc1468d6902f2369c26b8d989b4f369c6ccc2ed1b31369e2d9804729222242330d4410f4a20921f2c20b292d0c2e08d86630935026e04d8e63008e16cc11787e1107639c41f28dab099a39a204dc09b2afa35d20d1c10f0269026e03f957d1b5a010c71b8d1d1d2a16b411787d90fc21f7c3ee92c1100e1f1498595d51042043c4f9834f0c02026c16182710466369a04dc10f13e60e7c1a7860104e209d4164837906f60b0c30d82950526026c32f86610eee068c185939aab1f003c1644da787560ea46d38134aacf16cc02383e09a9316cc6a4553f8c021882a93c7e10f8a04d29fdc82f11cd37e622b8df8901f0b2440787d295b72b6c1198ac49dc71dd436788e71d1320bc1de4e138eea0ef26cfc807058d360614682f497b716142ca869497ab0eac1d683a917aa2f6c1ba8ada9ae70bc439c4c1186e6304203fc07f0b6634b62d68e9480ff558c4f98d9f1d12011c03f8d2d1b0235a408884c11c263664171953f1ae5384e7448d9f00fe34b46b480472ac6575c6c04d2d9a5a384c717d2e9107a1f8c4484e13808e)))) (q (q (ReplayFast.packedGroup 6 0x9046b681370eca1d4c2af85611d9236c4ab78dc91dea36e42838657255b19346864ef58ac2159422a93469d93169c0238e2c9d2722843e5930b1076186434083dc9b4b158c2b0865b0cba36fcb068da49cb722c42f04e158b424ab26d4cecd0a0e3b826b0d6111b7d34d62968ce8848304dc69a82411ba236a46b096131dc136a62b185650b8216fc7644d61807e36a46b08ef504c6588c6fac7e10f5a37d26d4c5610aca169c70a883f007e157c6d4822b0fc21f6c3db883b256256341f085e31d32104475a847d07ee333c2448cbc9b5309846d44e15807e169c3ec822b2c4609846b08da982e2396a225c317049109062258d350c02025c1209635007e04dc2d380b30eca1d4cab88657117a231446392c10f6e1f8c14782732b1a08ac14880f704c236a415d444b9a6a090470a85610aca11242c6844b003e04dc30085a72612180401f85a70456588c13082572ae2025c45e92c104e60a4499d8d3302e2378270acd350c0200fc09b85a71c2a55343dc88c72ae138561208d352c6a04dc059828f1c2a180404b803f026e169c3b287530abe195c3269571117a231446392c10f6e1f8c139958d04560a4407b826105760e541df8e572c8e345a70ac601007e169cb098e9308a63854716d31b07c138567408e9f1ade0f4432d95fe9a6b0904b1a80b31b460a3cb1a803f1c5a04dcb1b8e151c4a59142d387650ea6195c32696470c3e231c3f1822b2c46098469a56478abe15842968d0c9c2b04dc2d396352c263a4c70f8e332c8e114c70d84bf2a5209841318d359a6a3852b23c55f0ac21532b22c03f0b4e58d42b085652c8e00fc2d3822b04c2591470a5637807e169cb1a85610aca067cb1b82eb1c2a098411596478fc21f743db930b017a024c22885f92ae158de0cf803f0b4e02cc0f881f903a258dcb1a87b71076591c22983e11c35591e2b085650896024c05e5645807e588c69ac1711a69590ea3d822aac8311a46dd5621900e0b12730c5a11d62351e98f848f88d222f496295e88483090424796211a8e17fc04c803f026e1684730963f8abe15843f087dd0f6e58fa730d40d2c41351e01f9621281a04dcb098ebb01661d943a987e1107639846a396411cf610447518ec10cae137cb0f56418b420f82730c7db256239842d08263260158fe98580bd0c4258c60cf96308487170402e825d04855896a43886aac4300fcb1056238b4e4beab10d6211ac204dc13185a704561f843d68ef50109588609b81711cb61d4c3b086ed1df61b243b287530abe159432b809129c557262d283e09deb158c2b2805f00ba3b2675a93f51c153a4e0e3855f0ac258ca6d0c2ff1bd512463f18ec8891f04dc6dc8491091e36c42d2804107c220cc96284692bd23742247c3cf026e36443b287530ac615842b284691952374432b85a10bfe1934af48cd119922134962885307ce4ac445e87cb197e178430c8659091e19f435c8713276a1a548494ca98abe1594645449183fe07c46da84911b6210440bb44938f1e124c3ea44919ba204dc1ed80b30eca1d4c2af865708be19346574241848212446548dc89b23158c2b285c10b7e36849fa8db49953375c09b87530abe1d846e286e50d825692248c241092232a477a8d912c261d4c3b085610dca3a4cae48507096233b2ae4c55f1dce56962638cf29a9b35342088ea49d2715847808ed709763a4a6c8c491048232a477a96130abe15846c88f011dce12c478a4d91826e1b0476b84bb1b21562e3608ec09deb584c77a4f059a8e10447514e618ac615942e085bf1be64fd47514d6f8ac615942e085bf1aa737ac9fa8e749953124412081370ea61d843728ca91cf63a7c74386c1098e354c2838d67ac263a026a9c56119d932a63b082410ea61b9424881370b4a010478283e3106620fc6b38ca90d861b047298d6f02e2354c12e805d01f656926b7c1371bf63b040b88d6f1aa537ee2b185651bf64fd47544d67826e3c0402085a51e0a0f8c768883d0f5e1d843a986e519521b24730958b1c0a163cae481711ace098c3cd55c98ac61594aeb8eb8ab17157c2b08ee71e2b141c6744f0589a213147804eb18ac6159470893f51d7132a66548ed11e021314b0985611dce3a4e2838cec9c0b158c2b096149953157c2688cf28923090424896131db204dc3b287530ac6158478486570c9a32a465084891931124678696131db212447468eed096a3812248c0b307b61172231c5630aca17042df84259bfe4fd47564241816604dc1208f0508c63a4c746845d008204dc2d296111db202641e785630ac2159478a8c93192a321c1f1848f09221094419878f0faa015c1f98eb09e2b010409b96111db202643b287530ac63c2478a84890c9a195c6504f158bfe169421892c52b153a4e23180990eb63c4478a85a50082572474983e1107a1ee405e95f78abe15842958ca69d2758447498ee0ab9312e4afb4f15ac22157c2b08e810a0e329a788c0b308b9118eb088ebb1d8a39ec25c80b30abe118c64b4f05a81602cc2304e058166080c2af856303e2338426f8ead082204247028d569b23141c6c84ef58166080c2af856303e23aec7608ec50962338426f8ea3082204247028d46848358446e48db91b7e37442ff82411dbb564442a4ec98b4e4c8a6d4c3bf1b513a4e02083e3106620f441b92c50f724c2c7494eb18b7a) (q (ReplayFast.packedGroup 6 0x10c2d3848b07ea0f3423185630ac215946a38deb1d3e130c74083d926a212a49da8e390216009c010858f0cb216542288e7b085234fc9db82fd26760b1c4058581053a181c70d4d478b4e122c09883f5079a118c2b185610aca135c9e48e1107b24d4425493b51c8e042c01380210b1e19642ca84511da2351c16382fd049d10a62d383cd00be4bec3ec883f0f1e1f5421495e69a8f202c2c085ff1e35122e1fa848b0b0e4ed42dc8d531c8239bc6b884c31ac5122e1fa848b25ca39bc6a384cf096e35c4b088d629a8f169c7608d8b1a8e3bea6b8c5a71b0a3aec6a38ee09ac73b446ce8e611e35354e6a98f0d09863b626a9c4d5097a3b9a699c8470fc1122e24596111a663c342678eec9a6713542648f008917122c477c4c9097a3b5a245ced9096e3bb2242c36f02790fd62ee84850fae0fd4b098de087eb177424282411ae20fd469980390b4e118c1e8848b1d62196c4778d530faa1f6497d4d538bf24c246d28ea291df158c2b293f509163ac432d83d10bba12141208d710b4e118c70588ef0faa22c46f348ef8bf217fc9848df289170f44242848b0bba09046b8855f0ac615842b288ef1aa616e477a92e52c56358c9fa8df31e2a37fa6b1c3f51a6600e413185a70ac23ad46b18ea30a0e193467548ef890a122c1fa8d3304c6169c23185630aca23bc41a92b11bce4fd49808eb49bcf0fd469982630b4e118c9808e0a9aa7158c2b28d52891717743eb85630aca584c6f08de727ea122c6fb8e74891717741208d710fae584c6f085650ac6169c6f393f51bf60f441fa8d330072098c23183db1dea358c75a8ea30a0e17fcb0e9301091652e26fdceb1097612fc7568e411ce9379e2ee87d72c2637846f38eb1096a37ea6f3c5dd0fae584c6f082411ae2379c6f58df7896637ea6f3c5b925ca37fc2588dfa9ac739d4756956f1cde35c47518eb5045602642ff963e9a874b64ab2448587ea04c40f881ff02ed0fd61fa8d431ae10fd624283f51cce169c75a82871c3a1804ab886858922231a1facd431ae20fd42c785dd0b4e1a126a1cd43090a0fd42c6846326123a8c2d38eb5263e231c45f87e32562178c6b18043045d350e242864d1d691a1612086850086069c407d527045d1a162b18561021604442578de0890b1a14b0885650ac64fd42088deb1bf617746a187d7099a169402283e3106a217440780f71c161934242480f8bba350c3eb8de1022215942b193f5082237ac6fd84cd0b4a01141f18837261620f43f183f50b1a37dc6b892db1bce0a1c3b282030bba0ab49768261101e0efcb1582ba9bef16949848df3263e382a6a1c5650ac64fd42088deb1bf60fd42c685dd0262584c1208de11ae2382c2599309008e19347278df28d0b0fd42c887530ac61d842b285dd1d62350c34293f5082237ec3728deb0d82132c6f7c55f19e5350e2b185610cb619746f093511a851a1675885a307ea163c2c684630bba37bc34282410fae35c470293091bc23a8c1e887d51b4b17fc75a46859d62168c6fd868511ae1f8c6d24def8b4623446f786851bf537be45885a308c617743eb8d6302e2203c36185e49b4b168c44882291ac717743eb82611b490fd66fb8d431ac6203c13085a72c5a37841e883f508c617746f78e1d1d2639d47268d711dea3a8c3038e5d0fae0ba4758865b0faa1f641144e4d9bee350c6b1880f04c2169cb168de10bba090401f8e4c9d2737dc6a18d63101e09842d38e929bdf37dc6a18d63101e09842d383f51bde01ac11085dd1cba09043eb8d7100960484051803107a639d4749c0472ba139766fb8d432c5a37846b1880f008609842d38e4d84561f843e28dfb1c77044425b813a9bef0fd46f7806b03fe1d8415e8df7064a093a6fbc3f51bde377619d93b69b4b05c44074d6387ea358a6b7d3f5083d350e2b185651bb9118e2df85c108c637ea2b9c111098604ea231c5bf0b82118c6a18eb11b4a15cc6b74da58b7e17046a18eb10d821d842ee87530dca118c6fb8da50fae05c45c782631a6536962df85c11bee16f409881ff03e205dc19d84111b49358e6f7806b2bc515ce36085730af6358a6a1c5bf0b82350cb088de09a8739342318e3b0b8216fc69985730b7a177401c826304561f843d68d43083d38ee6fb85bf0b8215ec2de85dd082237bc9db806b2bc60bf471d811b058e20343e2956502e21f5a726cd6f08c637dc2b985dd28024ff43eb44638b7e17047268eb12c22118c6f084b31add39362df85c10bba12d42678e4d1bc1118e2df85c10bba58446f084b709620904231956f1ae137de2df85c10bba37ec6fb82411ae239746f08e93096212cc25a84631ade55bc7584e938b8216fc40785dd04c237ec36487610ea61bb45c74e5d8bba37dc726d6130fad377671d93f51bb937de0ff81f1026205e26f0c5630aca37dc9fa8ea49ba309841154da5a76e37ba6a1d36100ae0212699c5630aca350c9fa8d32901f158c2b28e4d27ea3782377c80f0faa00143774d9184c6550a6b8c5630aca35c26b0c03900ba54423ebcdd1026e169c1208d6d0ac215947648d611bae1f5c6dc93471dea115c6d88dc9008e39723ebcd61026e169c1208d6d1d9236446eb8da5079e228498587d7256219342f086191d261c6c6d88e411b9135867648d60a61315842b280a508a13b262ff86011b7258d46d14d619ac2) (ReplayFast.packedGroup 6 0x7ec05892a0ad8b1d9c3b2860b050a5b140538204add307741aa56e790364f22b72c06304895b8e1ce87590ea2152439c4a45948a291c1b98a7cadc34f3c2ce56c78eea5b1a5e0c0dd01b62f02b6fc04901ad29161b8837514895b761c0836894ff29fc1b88aa2adb7063c1c38366adb31d64b4696d127b55b5e09684acadab05249d7566b870259aab53c2cd2d4e0d9ab69c69f065e58fab68c39b2bb15b3e1ca937494ef1a7453b56cd803600a406b56cb880601e2706c0151c1905161cc8145039559e63ac875f2cf15b2601f8fc0ad8f1db463f56c581565ae2b61c047008641eab60c77507715afe57b8c1706e631fa570c37115c1309e1b78c268ba7174c20648158ab62052b5ec0e908e95aee3ba8c7aac7f1dd4b1f479f80721e7ab5cc60b05095ade6418af906e63062b46c39b0d1a4f4239fd68d0e7d5ad600f8284ad671a7c60156b18a5a329ab55c7670eb21d943a896aaad5f182422656ad8142027c10256aba7660942b54c9df138a272c4e4893f13561db4340855d0d3a5a62b53c1f3064957be361926c87070e0c16a95eead4b575c20b568786765a1a46cc20b06ea23649fd86cead4706041b556a183d613d2a50c2d529415a7ea958824ad3b0c9419181612675207640e8354a8a314bca28569b844208941915699aa561bd41b9969791da1c92b4ac55b28261bcc44588aaad27172c2fb54c1a7920dcc0c294c0ad2320b43e792269c671904719568f85aa0d9a367c76d0d021b3a848d09109664202b46c3d907aa13c2b45c22507b219d42ce568985a20c92b43c2d128a95a163a8875f0d160cf437447a18dfa0624285473fa54a13da36ac2bd0ced1b4636a873f0da11e663d08798ad070dc437a96818d021c92b3fc0f5040959f629e8522acd313dcb3484f0acf74e9429256798a4a07cc27c56778de6061ca28c72528a206ca40ac6f5102959d6013802101e959ce0b28328ace3511cb22841aacdf0544274566d8ea21d7c372566b85ba0bda40ac3a50d462054a81566982be12b2b33c1f306515996291851d032a4e92b31d3bb271159862df8de8aa1f00e4a87565f8e421c748e555fbabf61f62b2ec19b032612b2b2dc165064d596601f8ffc9e5700e401f8f2aaaaf555c3ee5657917a231c96087e3257a08aaad0c5c72b414b469689502acab082cb29c37511b159464458826aa8f00fcaa3958cac9f00fc05d9547aa8e08aaaecc7590ea25762b26c5250a9d2d465b7832f16a1592e039824eac9314f439953a1821e4e82b23c19b06d5591603b933aac0b01ccb02563f877258ee9fd86d2ac6f1e9c041561da53a1062b02c31b049d0ff641f83fcabff4b0446640bf8d8649ca05dc0bf000602eaafdc1110f1d57be0c78366abcf229c36955e58cba043c16455d58d824402a5bd4b707c1574609e95cf801e02f2ab8c10f1a8d550e2c38583062e578c01082dca60b16b498254918cc652429bec03f26f94ed6b089604a69b4ed49a6530f8b564c3a976c6ad25d9399e1068e66aa7b00fca3c552f808a573a980c5a12601549602083e0aa1316a4af254ef806a57baa72c5a12ae1535619d94eea64b54bc99252f1875e4bc2984c4cb2611532601f822aa973010c11554038b4a500aa39c03d2bf54c0e2d09302a88316ac965531f8b424c7a6efc3a71bbd504e2959412920b14ac4825331874e4cc2a18c0472ba950063569524a7930dcca8453b78a7e53929c3c20b28814d8610d933ea6a314fca18529f87964e1a1c8c77f072126a62b0929e927726a449d89bb06de255a49dc37106ea24ea4d4c9a913ba0dcc49e53458b4a234a98dc09725754c262d783e2a5f7143c22752ed8b3616649528031080e13da045c21101154b6e21c80ed08e94b6635a94d4a55b172c2e687689e2b1744af84ec984ee582a758c1910a413a8e0f981eb03993a4e304845080e301c41024e6f81c618cc2364e67876a4d144744e61867a092a72ec55b1a0d39365e880db1575390630880af0a9215042274e338c7a167270ec537086a531c2b781e903da148c3ac87e69c1719ac34a4e05815a145c2274dfb8ea21d643994df78ac253226f9c213078d354e25b84cf099a354c74f4de7841651ca6f0c4691919356e76896351c65351e32e82c699c7158c2b0963b1ab533461fa81f103f217746a38cd119c6362c1208131085237840e685dd04823bb40d4855f163937863b287530aca17747378ec11bce3bea671ccd11a8e58441fa87650ea615942ee8ce31bc2361476c82411cde10a475d8ee11bcf195c234864d197d37861fa8cd10bba137cb15961e99c70fd467184b109be157c2b18ce099c7149c66896110abe07c40fc85dd1b0a09040d481310852073458e4cd19a8e584466883f52ade338a6d4c5b92ab5338e77a87650ea6158c2b285dd0cae338c76c8ec51e1234fe326846909be3322671c7650ea6177432b855f0aca37846d48ce31a7e3aea671c56309be12c46714de19bc21d943a985dd0cae157c2b092ad1dc137862b1856109be12c466f4cd19a8e55bc77a961107ea15842b285dd1d823bb476b85072c563bec326846919a136962fc85ff26123b026b8c4df2a79358e19f81789aa758447404d4787ea0fbc2ee84169a7f19342348cd699c71934671448b84ee541a214c4292c22122c26684c11dad122e214961109163a0425b8e868853))) (q (ReplayFast.packedGroup 6 0x210442e847f0c9a3c4cbf2c415081e3594969ceb700be0fe272fd7e510c9125e2ae855b0b66397c6b284971d6e017c1fc883f1066234a24bceff1cbe3594bf88e0f00ee0f54110855d0ab2559c4198835258a219c42e848101f6366c02784970062024c052842d1d9d125e2ac855b0216048c77284b3092d397e0258d270aba155c2ad9567106620e441f888302e2059c0b68e5f1dfe140427f86c9096613147898ee51e160f6409184131d6e5fac42583f7040a383c2de92d2afe715742ad805700da0fe475b57d58aba5f52bf8c25528c5358612a8d60afdf198c16357ed8d92179a995c54926555fae28984ad09525fa635694d2afcf17fc21855cf8f8a1edcae78134afcb1f8c6c857e3881e114cb5e57e18e3a16a430d562184a60bfc11385770fb215f4b1057df875a1aac3b455f3815e57ca943c75108f109469438250afbb1ac427b55378b6254dabedc6710cda1da2becc6ad0ed219c427c57d5aace5f5423f57d78ba2093a94cc76d0dea51b494c8724afab217c41b57d38cce19943b457d18cba046c6a3886d09315f3e997870d0c220da2be6c6f30a521c8abe5c5f50cad5f26684837118614ffe1b3812f0e1e1c242534e5381c64ffa728ce531ca20812be3c633046623a2353c6a70d4a1672be2c785068e0e3abe1d1b5238a12fc8ca57c186864ca2bdfc6a92f7b0ffc9ae97bb83f611e2bdcc5f52c114b5e08c92d72bd137ce37086e30e690e3e1c78df2af6f17b42f9933caf6b0ffca7040bb8c3e521c05d57b38052113abd8c9f304ae3bc2bd7c6a909ed02261ba83e4810f02240008086af5b1e0c2b44141828e05041d780ef040a0634a2657ab84420ab2bd4c4b5236d5e9e10683baaf4b58641dd554f8aba0e9c319954f05355e8e0ac8174af43010ca93822aaf3f16642cd952300615e7631588a4af3719ac16e563bac760ef2b74c829104a204c40c96e906255e6610c83c6af2f1d643a68656872b08641ca93a6af2b0e6c39d45ef8bde17ac99e45ef8eb21d342f886568bd317bc2f4933c99a3334409b5793843604fe3c192ce827304fc00281389bb3095402e8dd9044d12361e8842f10aa214c009848d0f955dce088810f22c92b161b88ac4a9ff02bcac094ff00612d565638b7306e62d5259ac37116695afeb7796be85530aa4bbb574b8b565492983c5a9260d542601e9508ad7709f4bb9568d8ee65aea37fc6ff2d195a263579688a9431c3ca50530980764c22a64c5ad29915a1e3c19504acb71abcb4343838e120e0ab22c6b52cb5536e2ec9644a803057ca0053b78e164eda1c5c38b29b5124e1e88492a9571564a55553b822254ea5f7d74b17de5e4c6254bef865a0ccc5f7579386622f72bc8d1c104ae4342bc7c26104a643fabc6c25321d55e2e98683dcaf13095c86c5787a1a6095c8e3578584460a3abc1c2670fd71fac414577584ae5dd2bc0d1d92ef2518a323c16b0409172e2e58646aeff1fec998577d87fe4b62bbdd28127da13342599092aef3481412b90deaeef01acb935775a4ca13048515773832e5b72bb8c4bf09ae095c8474877aed2095c43b9238aedf484c12b90e6aedb436c12b91dcaed748e412b90f0aed340bc12b907eaecf3f6412b9024aecb3f4412b9012aec749dc12b9108aec30e6c9e84b4b865e2d2a5adc187030a2d6aba0d7412ebf0cb41998c08aebb0dbc60f4f499e92098c12a91048bab1754125575b84ee5b72bacd0df04aa3e0ababd0c704aa3d9abaac32f2ea72d141b78ac2ae2f5c5c5b7575195960dbc5ac574f8bfe180488d574da7d6440aba5cb7f16c60cbc5a35749ae92097c1298f4cae933ddc12a90d6ae8f3e9c12b8f46ae8b025c448810f079a018c6ec538fa6d64e3c98d5743ae86442c12a8fb2ae87098c12b8f4cae8331f41988be6ae7f2db45a7832f174537c604e8df0ae7b12dc2649260a11b133c26384b521195cee2678f329f47134425c8fa29e933d2412b8facae7309547ea573784be095486c57359e3e095c79457338eb21d4439a573185f60c5c17c4797807202043cb822eae5f1cd4ab78738ae5b1ea4b8685b12e47169c93d4f4bae565c8c13082531e955c8eb918f74ae57097c131825521a95ca62d385ad0b6648dab93c5d526755c962ea82a526755c8e12b8f409bd3170412b8de8ae4314f40ce571f9eb2095c79f571d915e5c6e32d8686ae335c647c382571e855c6612a826321c54bce979842eae1b0954b86571796be0dbc56757159ee2095486857138d265c4aaecc7590ea21cd4aec97138d1a4f6ab7dc36f2df52d465a88ba6ae232db4566836f16b95c3e131825521695c3602e85ad0f3d5c2e950817cae1312cc2658fa2ae0f5c1c918923b096a48a2b83d7070966132c9335707a4e612fc92e57058bfe50aa9b8c04509ae4dc2b6bc6752dad5c0e0218f32a8c316b411553459f1248448ef803b268a5184b1157018d2616eab7fc4bf1a915bf60d9949528355bee0c283e4adf3479c90292072a7a4022b7bd4f109515bd63bb83bcad671a74b5954638b66518a373c68f0dcd5bce0f581fb0211139e34e84e6ade30f541e98418addf5bbc1b8837515cd5bbe61c836f16615b46066845e987f1bcc0c3852d0a152cde1cd87590ea21cd4b68868d272d2bae59b837106ea2baa59bcb3706de30fab35d66b05f54cd61ce9334addb291454b56eb83e6) (q (ReplayFast.packedGroup 6 0x323674b81030b460f761ee8ef88a0300fc97044338aba156404e8607086513fe2ae85590ab633f41ff8cce893b1df4a82406d80da040c24e84ff1106140258ac55d1dfe11fc45bc85d1099220e326855d1cbe11fa27fc49d020601b4280864d09fe157445b8b1508b2115423f885b10c24b144418eff1a4a131c7614b1580da16dc081849d116e323436084ff0a0202cc2ae81e10e8235ec3c393590cae15a49de875f0eb218e4293828d0dca1cd466e8b1518b21c741f24d7b820601b424e88b7191a1b042db8d7b0aba156c6638e5d0c72366e3c086569af7040c036849d116e323436085b70aba35ec2088d9b19b218e49c9865703f654726cdc7810d521b926bdc55d083e0ffc6454c8d80da0f9c24e81030d8201b4280864d0b6e15742ad8ca1191a32d4b3697be916f1404326855d116e35de993884310be11fa45bcd5108223a9a298c883116d140677c850110fa221c41f87e3264e3acc6c885309a57561c42445018d82156c2804d258ab657f2656c0fb04c6179e99187e10f5a021a27fc59f09fe36543268cad1a5600e413194610fb64ac42f386c11b1132b62088d7b1b1222562df93270d8220fc72d44ff8b3e4c8c27f87d9107e4c9c75988950822098c6af48958fb220fc9938eb30fc21eb42088d5f01f6021a432d32709023acc2b9c0fb0a6310446af44ff8aba193423f959110c9127603685b7020613fc6c783e70b6e12747818f0f0e361564a0687e1113214c42638ef2893b16dc2b98f0f281a16dc01f8f0f0b3e15743ec87e10fba55fc41f886710c64c2c763848101f635642db8f0f0b3e15742ac855b08223abc1fb83f90af215ec0058621093a1c4caa88eda8ae700fc787855d0ab6067c2b987d90fc220fc3db80bd29de00246ac83f908223aba2b9c03f282113fe03685b71e1e167c08184ff08b211547818ec70e363bfc9628533917a4b2a27fc06d0b6e3c3c2cf810309fe067c2b985331e0515ce2ac81c91a4a39b438e8cad0a7632ca299c5590e3614cc44b88c3051218843008e2689ff01b402885b71e1e160c081855d0ab213fc04980a51d8e17fc21992c5117a23041468e6c89ff3c3c2ae855b01ae03dc15881051ab24db4b9687d91c0620fc99d94db00ae3b3a036c89500da040c2ae8e9709fe35dc42d88bd090215cc22b8d9a8ae735dc46888bd0f8215cc6cdce790bfe0a344608e648ae703dc2c280a51bf239fc6ea857301ad35de2c292c510ce3bfc73c8df91b3639fa27fc06d09fe35da76fc1a72b9d3866362953689ff01b474b8895020650347428e190ab61f8444284fe9c3300fc2c3859f099e12d46d78e7f2776143c73c8d3daafe503244ac06d02063a2c7858e911d2e38646bb8edf1d2e1c6c2cf855d0c4215e444a8ee5090122562ae855b01f634f42098e851ce6131c1fb842d112a210a70cc06d02063a2c74b871b0b3e0a2470c86010c423b7e46288991dbd3c2e03681031d163a5c2ae864d08fe3b9643088971dbf10b42638e8490ff156c64943dd8ab6132c36083dd10fe13f2692c5590a82151c65344978aba156424b406d80da349475bc83d0fc6366274ec65d058938ae1448e2a9a4b167c4698d5f008e4dba036c06d020520c61c682ba885b1564418406d80da011cab3883d0fc65042036c59f008e3a74ab38833107a4b143f1883f1dbe01b421688911b9d10b6692858b0b1215742ac85570096048c0188093085a3adc765406d8aba156c02b806d07f23aca767c3f91d5d3ade05680a925d53a7625f83e3256e12562ac855b0cb612526eac1c5039236bc9838e648ae700cc02785731b5d366e32d85590ab6125425a8e849acb01ac78a4d27814a00c2418c71b0a611e6e04f80a50fcd040e4188e9d020637542ae85591dca35943cd8f131a4e216c432883f258a1ee49938eb71e32366c07d95451e16125c7674f0b88a624047854f19a64e3adc78c8eff1d9e1154aa2c26325a715742ad8b7507fe2de277fc55d0ab217fc2154d278f36349c7894e31810621163d788648f3720c474e85b7020637547728d65006e15747188849108a210c3d7888310be3bfc23f864927ba103c7078eb704aa1e6a718cee51aca20c474e855d0ab638c277fc55b0d72140477f4ee590623a7477292d310b620fc4188e9d264e104475b53278aba156caa252d390623a746938ee5882a3c4a418c1031baa156c4188efe992b0984a5c4831899a58a44184497813210b2081cf19092e3a7464a8f1302063b3c2ae85590ab617fc215884d10825f92718c40f25a532560818ecf192a216c693c55d1e32193423f4c958aba1564962842b0bfe3c62081c4971d3a014c1e98d270aba155c64a84531e320fb4ab485830b3e1614bfa8f130fb622fc326847f10b620fc7728d9b014a4ce40e280d701d2364498a8d651c625fcc08193269dcb53246c8931504ae35947188e0f2fe657c264ac4971d3a014c1e985591e163c64bfd92c30b0e162c2db8f130c9a3bfcbff8c95277612c477257ff9e16157477f9437192e322c65784b1293a110c77297fd824600c2bfdcf0b092e3a7402983d30aba156cbfd843d087610d4a1b89ff197a331c9528eff09623b9424f96e187a60f9cb7057fba86e3c2c24b8e9d0aba15642ad8cfd199e33a421c80531dfe12c4772812325da4eeabfcc7870ad15fde3c3935eafeb125c74e855d0ab6) (ReplayFast.packedGroup 6 0x10cc036855b07b221a4215855b10811256215843300da156c646849510820f4c2ad886999c2127c5058dce892b156c21583dd191a040c24a8869081e34be42f8ce090d3156c20f884187fe338224ac55d0ab6104420a94e11d5e3b6c24a886910820fdc42585bd288e380a646c3dd020634bc64684151d1534be081806d086610ac4438d2f07ba35546ac840f08e611d43af81fb01da03c49ae842b07a610cc036855b143a38cc252803107d2327a6accef3099e372a6aac88707a6156c02981232586355464983ff08062874018870729993556091855b0a7a352c9d28d090cda1a0472e83490dd61ba42078d518ea211ca6a5c3ff297a1d7c2394c8d820601b4219842b110e0f742ad8d59162a4b94a078d551aa212d476d8c8d1a95354621583dd0ab63bcc6a88c8d881e5f8c07d885f156d221e21a92c300a6221c646850f1ab3356426784c31da935666e184b51b7935566c184b51b1134be1e9842b086601b42ad858f0b2610043208dcf08e6125e21a8c9e88573acc7368d59081e157403683dd0866156c66389ff140238ac6f68cbd020615643838eeb093e16742fc84971d4e35442158ebe892f15740368433020639b47158cbd1ab2131c24b8d2f1b1e355224bc55d00da0f74219855b198e27fc5008e6d1bda32f408184cf098e1c1c775849f0b3a17e46ac840f0ab2125c7618eab0857017c1fc8843109e10aa24bc55d00da156c21981031cda37b47158d59081e4b946c78d6b1b6636dc24b805f257e0fe26c7c55d281e14f47678cda9ab3157403683dd1c5639b46f68cbd02063bcc6ac8ec7098e3c0c9728d8f1e1e03ec01a92d69dd714940f984f3081e3a2e77984b51db537b62ae8ded19793a160ca80309bdb39b4715855d140227fc2ad8cc708660f7403681031bda3bcc20f84b5080e10147428eda9bdb01b4736855d140227fc2ad8cc70866040c745849f1d661674742843b1bd93ace2ad855d27ce331a745ce6d081e15742ad95dd198d3a16250849f0a1e1674223803100a6221c6464e6d8aba10cc0818cbd1cda39fe74284cb098e12d4745850f1cfd3a1674284bf09a23b542878eea9cdb15740818e2b197a39b47598cdb0d02336477cc34902f53ace2ae806d086638ac21084190b9e156c6638a0113fe3acc24f859d1d97397c6454e6d8aba280471584190842173c4ff806d0ab6331c2198eb309da040c3838ecb0332148c7678cdb1cda3b963bc83490dd13b3e29381310aba32f42ad8cc703c2076c3408cd90bea335c0a4834916264d0462a83752df93b2e2ae8a011c5610644ff855b198e10cc75984a1080e3a82759c55d020601b42198e2b084210642e7855b198e101c65e89ff14021c1c692852503320654750c14b006138ae081806d07ba10cc715855d197a389c2098ea09c4f389c7794ea18aba32f42ad8cc702b6040c03683dd086638ac20b855b0aba331c27b97af279e1d5c66c868119b639b6bb085f69cbf10ec29e845a9c5715742ad8cc7082210540268ef3197a4b0c2638f030a7a336c0ad97af0d0233626e7ce3308e611e422081fb2fba1672602d51909e913fe0fa84710a4910ce2ae85590ab630142198cfd199e13fc42fc4f309e207ec3af8478886715642ad843310be156c2ac949f0866340c73681028867527c60281031b9e397c71583ff086538ae09f86a92d41373ea4f8c050206373c27a84f103d604fc1ff8e2a9b9f15742ac874f0ebe4b3c0f68dcf0fce32ea6e7cc050e9e4b3c0f584f307aa15a49de86b10d521ab4a4f806d1b9e040a73cd49507713996bd9859c9b9f156471585531412373a602c5590ab630147328e79293e340a73ccc050ab61564732810327861e0c6808e6d8d02337a732cc050206397c1ff8e652f2638aa732d49f1809397e10d813f259e1d3c3a8877d09ee5eec7154e5b8802190423c4e2b8aba15642198cba9c4f132c7484c058ab233a42ac806d0206329c2ac855d199e13fca708bcf0ab633f496c8c05144e0f6496d8dd503f64a940b1847907d25aac20c804b173637e611993ea9bab5f749ae875f0d5a11cc6e7c4370b3934966928e7f09ae36f2692c4bf1a49371e23984750ebe36be0fd84f89b2b11cc23a875903ea14926bdc55b192635de29e8c9e9a4b130c6d74c9388e611d43ac94ba962b147428f87592989225e0cd945a912b156467448838ab63382440cca3194a1a0464944338aba1564219487dacf211ca383c7070e161672432c6390fcd21862d884bb0e3e5c6a42fd7931a0121362e686ad0b3915ce6488681191d10ce669868119a910b614e94da87bb040c1ee84330c9a1774036855d0ae62c54216884d1aee39cc75083ed009a107a216c64d0aba11fc42d8861107e225c993842d098e3a9a426c5a31dd62254755457382060f7432685a30aba15cc360847f10ba218c45f88b9264217822b9c3dd08663a142b984111aa115ce44183dc89fb1c6c30f44338c9a5f521eec1030b4610cc1ee8e9688673be427e81030aba10cc2638f0708b2114c6ca8ecb092e2134420885d10c910ce27e81030aba349443e8881107e4b1442f932709023acc2b98d9508aa3b2c2198e2a9abf01349614d2f9aa2133c6974c8d9b8e133c7754887898e13546e144fd991a01b4081855b281e373c77c86c1099e13f443e8887107e1f8c9938eb32586104401996231abd))))) (q (q (q (ReplayFast.packedGroup 6 0x7b40fd948b0dbe05e2441c55b1106327a44ac8830ab603a403685b90e82076c0f08747092e327c3a68679298e10d49a885270e5a117c5938d09016632346828789011231aa441c4971c3a03a43c5877d0f060f7403686790e8e076c3a0855b1802220c6228ca5286e149c29d8695160616e42da888786ea2c5420b833325a5220e60084971c3a03a43c1855b1945125e0748b250f16221c44183dd0ab2156c24b832b11292c9607485590ab62c92443c0e90ab2156c4438b25881633f2443c8830ab603a43c38559180233fc3c58c69110e01b459285b51e1e177c5c94c01881603a2443c06d0cf21d240ed87410c9a221a592c0e90efa220c35c83dd0d2a01b244ac74f02b6086cb318178910703a420585590ab633f43c18d00843b08742b543dd81d20f743c5877d0f062254036866b0e9e19e43a3855903b61d042ad88831a0631a468094370a4e2c9458a832b065e51546004b258ab2156c1b6837506e22c949448c2e962b1c94a3396c087bb22542ac80e90e9e1d4403686690ab633f41ff83dc912b2c54074874d0ea201b433484ff086a225429081f508f2156c1ff8c9e962b03a43a6806d0cd2225429081e90ad52256074806d0e9a1d4433484ff086a156c4418895193d13fe23984ff0fcd225644180e900da1cb4293855b0f0e1e2c70e853b194a328403686790e8e076c3a0855b160631141ba83bb28ce4e2a441c0e900da19a443ec74f27110f766d7847881d301b444183dd0cd203a41ff8dc681d34f0c0748559162a33a228cc2892c150f76441806d07ba16e42da949a87bb220c44a8519278603a42ab8a0b07b914661ec83d707aa21f21eece3307ba373c383859d08821f9c10085190ed122569e180e911292c5621a93c301d2325a441d3c301d2220a513c5390ad1125e634833317250d1e19788d881d34f0c07486b9068e01b42ac855b19fa125c5138b15164e199c34a85b9193e10d422d46678cce19a47584b158ab634242ab852f1a462c5431c97d309f21a5258ac55b0ab233f43a381e103b6341464f8d090cf210d4a108b15186219a41b98695180616e47884a27868e156c24b8d090ab233f403686790e8e07840ed8a270b7216d49af8d05193e323629384350a7e117c59380b318060db41b98c310857066c44b84ab0855300ea61938a944f149c07486b900da125c1a3855b1a12156467e86790e8e1a543338669193e10d4a12853f0a4a225c5e68b2703ea30c494d83731a0a4e2c47988ed2cb6204c3fd8c0325ba2e5224bc5590ab60d1c67e84971aee15642ad8cfd0e061ce224bc5590ab633f4381806d0e62125cb328669162921fe0cd842b8e1e0d9a1a5c34b2f3103a69e1855b068e10ac5938e5d00da1a3c1a48d090a5e21fc07483752f3231aa074c347278639742ad842b164e01b43478d090a5e21fc50f868b143a1a4471983490ab233f433c87470e821c9473588f70aaa20bc21a87e703da03a41e38ab72f4e31aa43fc55b00da1a3c68486790e8e1d041b6872511ee20bc9c3838d18d510ae9e183470ab6397450e8a1f0ab233f403686910d1638cc215485f91ee10ce41783ba8857287450f8c9f086a4d4423984010e0d0d1e21981ed03f60d1c21592cf0ab2343c354935c88570d1c21981fb03da01b433c87490ab2076c3a086b9085628a451383ff191a4d746ea885f0cca21a4a9886950bba05e41c8832b110e31ca434c4171abe107a27cc5b50cad10ae21981ed259d0d1e219834710d213e443f851908e61104358806d085632362dc85b5082d221e1de8881a7f61b3243fc347086613e442f85198eae13b427f44f9840207ec2ab876907fe13e428c847290d30d1c21a94b0908322f498a46d58b16166c34a45738b6a1a5224ac669271110ce1a383ff08f110ae1eb86690a1e16742b489ec868f1d7ca5e4103893e13d2036c34727860d1ca1b8433068e01b42ae8537190e10cc1a3853700da1df43c181030aba15ca036c06d08171d443a797bc87bb163c2c9840b1b9d01b61a384330aba156c03683dd0f06332c70e8ca287bb4f0c1a3406d868e10cc03681030aba156c1ee842b0d021b542b492cf0a7207b466684950fcd1b56081842b0d020d1c219855d0ab61df46668e1d194912564438e7e885715742ad8cb908660d1c70e887e87bb1ae41a384330206156c3a885690a6e14e4440434788660f7403681030ab610ac24a88411c4e39fc36a83d910d20ffc2008a1d09561c1c64687e71c6612941a38d070d02342464f853d1bf50d1e1ff855b0c721d443af8e7f08ee2f3450e841308061ba45ca94db068e4fac1198c0306520d040f582bb28b24d521a3c55b179a2e54b42834705d6300c63594a1046637ccbe48de49a4b0d2c15d4c8d991a10ac076855b10d20ffc50e86d507b2100c0918ea0991b07ec0f6884110d2040c1ee84951c4e104c0bb48698daa0f642158103086612544208e7f08ee0f74713806d0aae156c20c8c9308e611d4289875f0ece07b40fd80ed26ba35ec50e8bcd1a1238cc34084a51cba52ccb428b9527f237e460146d5820610cc24a88411cfe10ac6ca8103086612544208e7f08562c542938d25026201b42ad83d507fe100450e870709fe57b459386d51aee3422420c42b0ab6210443446d58ab628740ed88970fce30c43af8e330daa5302434c8690856156c69748698856) (ReplayFast.packedGroup 6 0x20dc98596351c4a157c2b28f0908ca4c5423e8c8a8fcb02e4ac680991c4a58d476247b39b9205c472b479587f2355c6c6803f0e82105424a474187f2355c6c687411d1a10447568f0929921f6c9588415260604da3a3c415026d1d066c6803f0b6608ac3f0883b0e82125e24b8f0d2c223b642598eec892f135c25f84971b911d0694f8f0887f336341fc8ec52c6a38947848665a5de5032212c291271d0fe61fc8f0d0b6236342b18565084a09546ff93f51d5a01ec6c682030abe07c42b280fb021211a45544425884a190e01f8df504550fe61fc84258ac6159402e805f08490fe66c686431d8a58d471280972c223b641e8874107f2046c3a38dc88c8736341e780990c863a343a083f90cc91d1e1748e3e8e8300fc3ca87b30fc919962118dc908c2502a321c03f0b66234c41e87b90fc9155e25b8cb88a7f4bccab34497ac263b621fcc111021e0fe224ac13704c2098c12b8e571aae33447868495092e10a4a9b86c11dd9125e0b88dc8892b197432d83f99c7e58b476c43dd88aa014406b4215832a04ba0f0c191042a14ec0e741db875e190c3b440e985e20bb40bc406d87ba01b40f0849503b614dc07441db89f216e42b5856903d21e0caac849681d30f7424a889509f201b40f085b926b203a43a3855d03b61d042ad83f918a22c3c441853e87f301b40f085b907ba1254961801701d2199496783f90e9e1d342ca8669089a301224ac3dd293e078403685b9110e15642ae80e907ba156c662849525860134a0585190aa512562a1821b259e04fc3a784950d2907861ee935901d201b433c87470aba15640f081db0e82156c2ab8cc518a6221c2938a2719aa086c09f8cd319762c942a28b1106ea514458a8bf182620cac5c9c15b278d2c96074855d0ab23222513c3dd01d215742ac85431911221ea1b83dc8aaf0f7410d8a2700da155c2da83dd09f24d6407486790e8e15740ed87410ad604fc2938537188232444438c8e944f0f7444a80e90aba19942b5853715fd199610d83dc8aaf0f7444a84f926b203a403687470aba076c3a0855b0aae19946288883161d225629d943a9107333465c86790a5e0dd4bc98ccb2cb62c541978bf08ccb220c036455787ba01b429fc21b07f113e63be8a26892f14843a6856887f34b3c2b5813f0e5a1a521eec0e90aba15642ad8ccf198e27fc5008665080e0fe420983dd0332052c9c243dd8aba03a41ee855b198e199420283f902b6125c27a89ff140221342ac8ccf0e0e2c9429244978ab615740748cc700da0f74332840507f2103c50089ff0ab2333c334859d092e3b2c34a44978ab615740748cc700da0f7427c8665080a0fe42078b13082615646678a0113fe1c1c2ab81e10e821b849a0933f18aa07bc96a8c8b0c12397c22d845f19b6149c059808887f3156c2ae80e9198e0fe4354806d092a15740748cbd0ab6331c1fc86a907ba15646678a0113fe19942028707080e13e4589806d0cf21d1c0f081db0e8214fc09888950842014c0cc868f06920ba41788cdb2682125a44ac131197a2c4c50089ff0cf2012c0b881990dda1a3c17482f10f0a125c66d453f8ab615740748cc70ab2333c1fc86a9271212844ff8665080a0f74500859d0e0e101c27c8b1300da19e43a387410a7e3be40478031088e148c293868f0692336c376878518aa4e1c1ba96188a7f0664047938487f319942ad855d01d2331c2038a0113fe156466783f903d20664047814b2a2d0fe62ae80e907ba15646678a0113fe156c6638665080a1c1c03688950a420fe429e853f0d2922562ae80e907ba15646678a0113fe156c6638665080a1c1c03686690b3a22542918b258876322a44ac06d07ba19a434a855d01d21564667853d191506660cc8e848e930124693466581d215742ad8cc700da1d2433294d28e9303a42ae83dd0ab6331c2ac8ccf00da1d240ad94d32f5e1d3c34a88950eae4b0c29e839b0e7122562ae83e919151d26074855d07ba156c663806d0cf21d240ed8741082e4b642ee8bf502b65ebc5c38cd90d2a0cc4366839111ce3a2462a48838cd214fe332938889f303a42ae8559199e13e429f8c8a90b71aa4a69451982b613fe107817689f301b4074855d0ab2333c2ad8cc707ba13e44ff866714024edc9f3859c89f313e41ee955b00da13e4a05855d01d21564667819109fd13e6074855d191613e423244ff841e073227cc0d507f315740748c8a87bb01b42cf85b907ba3a5cab3883d0fc64c6474b43dd80da16e42da859f07ba1934abd8e9087bb0f74074855d0ab2333c03685b909fe322c21e8465140227fc2ad8cc719ae11fc42d885d107e22fc28c80d109f23ac4250803100ae101c1fc97d51ce513e63a6875909f114662ae8cd70a320adc62a45198aba2c4c2dc8c8b08ca02cc30f855d03c21d041ba83e50a5e32f227fc06d01d215742ac8ccf0cf21d1c0ed87410a4e322c29f853d162613fc66d8c5506ea5e9227fc0e90aba01b42da85b907ba0adc66b8559199e143c2c182af170e59c465e84ff0c9a3b6c74884b31de513fe78782571c110f7603685b901d215742ac8ccf0cf21d1c0f081db0e82322c22d845f0a7e149c29e80b31626336c1ee836d06e6146461243dda9861c92074c0e908160f7224bd45106ce5afa1eec49707ba03a43a8874d00da225444194c7086a1cb43f384ff0d2a)) (q (ReplayFast.packedGroup 6 0xa1c710828d1b0e50343ee930b0fc21edc300823f29ca3bc211fc00d002210549b58d4e822f227456a400d9dee003477e81171c7a558c1748ed31b8213046a44117822e4b043ec85ab2631045e08b8e210b56011c11787dd261608fc05983db0136003477e953f05e239a41a7872129224e0c7748ed32b523af2145c7b70fc208ba11fcd87046f01042d595792819045e02382871cd20ebc1d595811d7a003477e85ab022e0a246c380bd813217fca06942b0fb21f8496287b7086202f428283732a6252447694117850e39a41d783ab2b023af41ed8dc1021e045c059809a822f361c04c81a7017a1ed43e18134801b0eac1d7823f1cd20034710958105163af419a8d86801b08fc73480471a92135c6e084bf1da6558c71e865d0b560f2c4f98d1f073e180411787d90fc21f7496088070faa1edc98585c3058a351c74e800f022e0d4c1398237051a361caa6800d0c410b164f981fd040207bc0fb82ff05d6394211fc0471a9212fc76995631c7a197433c85ab079627cc3ae83ab0eaa0ebc1b6871d28221cd43ec87dd100e4c2ca208ebd2b063884300834f058a1f5411f8bae8f670bfc5ea47a38b2a12b23cec56329051e56a3f82dc8e8f0a8c99d471987023b2238bc04b2ff9197e3b881870a5a0f92302c7092d1d17163829374871f1e141c7459183e6072a162c65d069e0b122bfc511094d0cd62d683348aef27044df80308aeb046cbf743d18236369cbf743b38ebe5ddc193437b8daa0bd21bbd6d72a620bd21a8c5b30b4e466219bc5ab0b4a16bc93d4335807e34f2186c58d0b0a17da14ad1e708d247c2137c5910b1217da122c5930b1617da11ec399051d069611197aa83434b7c94e40b7a5b2536cb224095859e0c82032d48d0395003601f82270fb24b0498d82930c0216b43ee930b100e4a9c3f19547262a08243b78065048a00340308a270fa501962bd85c5058e22a408981e680230ea41d6839f13e6347404a8e63050e0a341cc839b1c2e35d474a95a7007e1804a0693670fb21f8414a92c1100e09d41378e9b00ca004472482eb1b5a043c6a3830d047a08cc3ce893512c225cc0d083b50e2e5a7a008c601281a1f6496082750fba4c2c3ef88170fc21edc403936705260a542d6803f04a60042032c26f1d360254731828d1aea3a54a0687d90b5a0a1c70b8601007e569c4f983ab075a38dcab082e5155239f46d683d10cb6130c6ec8064802318041a883530cba0bfc16380110016044c3d181a5016e082c19a40b7816e083456e426f812a398c1438e171d2a18041468d752b4e50343ec92c104ea1f7498587df102e201c4f9936705260a542d6803f073634741cf83ad07520b9c17882ed1c6e36b4724835106a6043c12982ff058e15fc32f878f00c206940d097a0834b079c41688a9034a2faca0d861a834b1dc43b68336812b27cc1d583af012a385cac082891cee3a546ba85ff0b5a5034ad3803f28561f84389871d0f6e3a6c44380bd1b5a067c1b982ef05d22f543a38e48812b27cc1d583ad012a0d3c71b956100fe39f401f81a51d360b8c1748e491b5a094c0d381112a4e089a0d2c095069e38dc03f803f075a0eacab08e7d25c21f843e294731b5a0b8472487b31d0502561d583ad0aea38dcab0807f1cfa00fc04a82e105c62c446d68e9b0fc21f14a394095875a0eac2ba8e372ac239f41e8807f007e569c4f98d1d073e392412982270fb21f843ef92c10f6e20841378275052a0a4c3028577047a0c1c182879d012a042c16e866b1d360ddc0d281e711520ecc38c837886ef0dec05b83770e3208349cd457793e6392412983ab075a2d122bac9f315b61e54724825305fe08a42ba85768f2b2b6c1d783a90f2a22f4588803f007235d404d8d3b020a0bbc74a82bb1d36180432497e0962334b41174795900e1e542ba857d045e00141644adb93e61f644038b1115b63922588c2ff2c4200141614adb8fb21e542ba8ada8f2b201c960939504ea026c00782ef0f2a0b2256dc7d9100e15f4164810f1b5a2b6c0b88d3a95b735844f94aa987560eb4ab082e51cfa04446d64a278cbe4e6a44ec9f307560eb456d4887807a069c05e48838b5a381ca6447e586e630322f1c5c10bc51ece1d583ad2ac20ba4acd8e7d1d36196425a8e188f2b197474d474785fe38da3a0d091099a12dc914464f8d1e3b9224bc0970f1d1256b01813a87f30fe409b85a7092a1d043268f0887f355f4746840f1d5a55f474683f91dea3b142af85630aca11a466383f92afa3a3477a8ec508d2125c2af856519ae0fe4abe8e8d1dea3b142348f091a421d6c3a9855f0ac21594327864b0e8e333c14680d51dda32f439c8b1309c65a5466d4747aafa3a341fc8ef51d8a11a46544497892e16b478444978c920fe4abe8e8d1dea3b1424b87471aae00e411587dd26164c747844747aafa3a3432484970e8e1d061fc957d1d1a3bd476284630bc622c445d883f0fc608ac6c880011aae104475684691139125e24b8495826e1254131826100861ecc6ab4497aafa3a341fc86491dea3b1478485ff0c3a22f49628497082a355a24bd57d1d1a0fe477a8ec50ac6159412a8dff27ea3ab42348df10512389222eceb711a50fe62af85651b1a00fc1fc8d570e8212542098ead0f2a125c762845d08d2322a24bcd8d007e1e5474685b3092e0f8c41e87b90fca) (q (ReplayFast.packedGroup 6 0x533c0a684f3140d00be4b382df0b3200bc4e2815902f2086c50749c587020b7224cc96705e20b9c1e983d9138a272c26f8d491fca412401f97731c761f043e188670fbe56b424c49cb87a60f548b1904b008e16cca978fb11c7527161e983d91a9245924b3c3d912ce12cc26689c505e20b9c82649c592ce132c25983d307b25dec172917092cf0f4c1ec89672ef60b941e983d922ca12d48b5496787a60f6417882e7209212dc8b246ab83f21da2191c6ab0645202608d834f059220249c14841ae3a230a249c18f06c510c69608840879355f41e983d72436273c4e280252de216244b383c90fb222f4218822f007e5b0c808828d246247640b88149232a5e3413093f3245e188415993dd06ea5e4c4a7443187a610c21e4c3d3079210c62d6923087930f4c1eb921b139e0f6491183d5242e0f2421893f321d65e342e391950faa196c331923305c6459a218d2c52582273c14888cd226a0a7414490eb2022018c2e3803f0132124c218496787a60f5c90d83d5242e272c23d846912cd273e2ff9230939715dc15d943f12dd27262fa8416938b0f4c1ea82b7071a04f413749c1807216b4703822a9357095487f49958c5618a44bdc97f08f6278a49fc5ab0c3a4c34469491d8eae1d34374481b8b8e5b923e4d09b0982497a312c7570e6915de04896f0804b18944ef8025003a00bc01585770f92150c4e947c9804a0074017802b1a9e15da312c9d30c4a24fca1e89c08c4b0f4c1eb89c10c4a0824b68891c8c4b26ac6c189db0eda34bc4e0862513ae25ec1d38d5513a62714455881b27920af445681851af60f5c1ec87c9029a35d44e58151132a27244e785370a3a1d5c9f983289393275c4bd83a71b06276c6aa876d1a5e270431289d3138a22b44d581851af61f244e48d75069a067c389852d2d5127264e98d75139626ac1b98d8313b6270470e89cf0a5a347c4e449c58ab215744e78e1d138926ae6c38d8313b61db431289d712f60e9c6aa83d907ae26ac44b89cf2d2a27226bac14d1ae936263fb93729a5f0f5c1ec86f51a5d18964eb897b07aa0f5c312863308e627126c3cd47139535ee4eb897b07aa0f5c06d80e31af624726c1d79313a535eeb5e89c493af0ac44eb4d77863a093a6bac3d507b213ca6b5c2632e71357e0f483c6872f084c1cb93a693af0abc4eb4d5987ae0f64afc4d57929e14bc5074d5587aa0f6434f869d132a53d44e549d78566275a6a7c3d307ae116a29dc53b1a4d351e1ea83d92bb9275e23d89c513ae11f448e4d3b87a60f54137c26f082d11ee322847a9a5f26ac3798897139d11ee1ea83d701e611ea696d259245a12fc9364d2783225342691c63908e51cf6079873c9a43083c0a481ce82c30d0435583ad064a0c8c0ff81612e4a1da268fc6f328261db434088892d2d347633884a69a070d0ca514d01841e53a267fc52f160933f634886ea99af0cfc7934cd5ad5a59fa662c74d0ced30f6287854e966b11dc0d04ae9ad6e2cd4574837518792cd61b78b34995304b496f4ca1ab020e04a7f4c8d8cd212b2644c0a70152184a61cc75f0ea21bb2222c0ed088902fe05f926e985f52bc602cc0520c6132c8394c05899a133c8f04c0382be13d2600c77f2bc12fd68c984b523392f5684184c720f92ebe5d79099099642925d7c4cd09ae49ca592d07f099e48e2588c50f0aa121b643682c895b7382c17944a387aa10140af84a295ab1b0486c4aa98cba0b22251c4f50946167252bca59065e295a513c4b72a7526f61a7958f04e9111622287e692e716cca9449618c72174a49ac6a909e9235613b82ac913b0564b2548878d6a59ca40bc50f2dad1ed610c97a28f6709fc386836a8e6f1704b03425980ba09620d0c1a127e9096612c80848a2b183428a844e8ddf5f6c25645c3899e4df21cfc50f09590d2e35597c0847f13ec36941d186de507209ec7850695045e0e7956f039502f606a81d0801b27cc0fe820103de07dc05e8e3d2ac63b4c0068ee9047e39a408b8dc105c20ba47288efd04a621842d8959d11ad045e05e8e3d2ac63b4c0068ee9097a08fc73481ab022227cc0fe820103de07dc021813d0f861f143ef88d510c23bf41718e5104a65482006c0bd1c7a07f40f7800d1cd20b9416f8178801b0e7c77e80bd1c7a558c769800d0022170c77b871d0dde045c6e046efab36161c16241178cb6130c08b45c39b0e3bdc1cf8efd017a38f4ab18ed3001a004438e85a92a123704029959b0b0e0fb4b828ebc873f02f471e800d00220eac1d6956f0b7219ac6c382dd00320fb477b83351d79045e2d880432a6a1a1a05ec23f017a045c7348e21069e003400889f30eba0eac3aa8ef7051e4b942d686012ade16dc39a8efd1de25ec432e871d0b8226f43774117822e0e7c2e1803f1b0d045e77481ef047e39a405e8e21069e0eac0fb83af1b82073c0d581168b8708fc73480bd1c420d3c006801113e607f43ae82010eaa07bc0fb85c305de502c39c8e5101aa1eca2e1c39f0072353c11f82bd02e20bd21cfcee903de1d542b7823f1cd202f4710834f13e607f43ae83ab040207dcb108e5105de3bf439b871f187102f605e803f0512361a162c459281d02f61d783ab2b023af477b85ff047e39a42d68e35045e3ba43f087dd0f6e4c2c05e88c11df902f62d6800d002255bc6c38099110e02f46e0423f9dee) (ReplayFast.packedGroup 6 0xdd4105802b131608944c19653105a1f3c0d782f90262261c11d89770dce2614296899a847700bc4bc92270a5a25f44c28e1d130211f44f18914835f263c0178979070e24dc10589832ca620ac4658825103220b43e7882911be0dd4015898b0eee241c110838112ee06149e4946d13ae0cec1a48959048a25d44c685df057e0b0434f86cd0d0219fc30181af0c4e08ec701952a835f1f2c3e987c50ff209cc0018097027606ba301c6030c2a19424ebc02f12f2082cb29882d0f9e089417b813113ae489a4c1c387126e263c015822506560bd417b838112ee0614098802f12f20dd410589830a5e55da1c3c02b044a0e640a482f8805700bc4bc89d3131e00ac1ba8371126e0e1c4bb402b805624dc1cc89ea8057274c4c78679005e25e4015898513ee124a015c02f12f2262c4e9898f0cf21ddc37389770dea275c01549f791ee20bc9c344938a5a12621c3c22504460e1c24949d38736088c4fb89d3051d27e606a978493ef00bc15d49f5844627be065828e93d7088c14780d512f900be1128221005e335c4ba402f87920d144ac898d005e0cc415b898b048a177c1c6918a805f0d141b6802f12ee089417a8391131e0dcc49b97c50da900be112822306fa0d8c0f483650e9a00ba4f4d0e704aa3e2a373c19b0dcd279e1128223070a4f8a4f1d417131e275e297898293a70334158897c83a326440e8893893930d2436a49b58c7e0ab24d6c7570e9e0df46af836693431914b574997803a1e042fa93ee931307144b7c0a528a525569ef8b8a929f07b40fa83ed24fa07323e4d3ed25025dec3e449498ee258641db494781ae514c02495169257132c25a9224924f131c26284b124552486295852f1a2121c6105820915211b9e11282230e1e0daa351c20b04122462330c6390b331e04be54589ad9a5e122bbc5250a3e1c0c2aa453b803a07ec07680f102fa1c5c0bc44e988164d7a271d43903950f261c6813c803b00741e4447b8f0234c2137c6a304dd10ce3bc86e687b30e840c3866087af21c43fe43d58912077627481dd27c90f4e3ba88f10866224a137c4892cdd00be1a283c6805758649c3401d9a8e007401797ad0056283c1e98a391aae0f5c518853b07aa1dbc0f4826f29a228a21ebc955005d0f4e00e802f2f5a283c015894f124e0f4c1ec8d5914521224295922509961a3c93043d5803a00bcbd6853b141e00ac4a7892707ae0f646ab89210ede0d241378a2929a214740f9891d01d2274c25991fa84df007401797ad04de00ac4a7892707aa0f64244969509c648f2017c01d286e288c493402b803a00aca0a802f143d0726941907d096e4892017c149003a505469383d307b200bc9418a29091241e42649224805f0074a0a8a0e805700740158149005e50dc507402f803a16642c483d307b213ecbbd8a350ada1a52015ca1f287a27a2012c4b120f100764a38d47003a00bc4a48a31144602cc1e983d507ae25bc2bb892b004a253c104841900f611f4500847b08ea26249f980d9069603fc4d0977f0f75009629d826f0ab60f5c1ec81c9037600ac09e89a1004a1a8c3bb820d065a0ef4414882510262294a6786f1057a57b41b38a290dfa26d24cac28d027925261e983d51392251c6a38a230039251ea1f97931a75150e1ba865e803b287c00e8a14805707140e08d02803b287c017802b003a15dc4a385470a86035a4a3c02f016600ac00e8947144a252406b83750a6e197c50d497f97ea132c25991bc9013198c404497b841e072c4a0c1f302f124861b68375148116460a887a484df0e841d389d7131100be137802e8a7718a43158a0108f62622017c9ef04de25fc13789e7293e278c137943f13f200bc15e8577124227d44ca876f0a7627ac379855b0a4e13ec2a989f7140e4fc42c8899706da1a8c9ec938a8a7725ec2ad83d707b2225c29d89ad13ce25041d181850dea13ec10489f727e2532c4cb497b81ba036c4bd497f87420e9c4eb897e93c7351c493ca1f07aa0f5ca1f8a210aee249c23e89fd1aa24f0a137c3d307ae117a017cd4704de00bc4a3894893b7480425991e0928f27a42a28a1e805f09bc01789471a5e28e44f189db141d34be4a7854913dd278e4f18a23941e13ec51a49e3827a00941b8894f136a083c4f1495587a60f544e4494792aa13ec4a3854513cd2556bc989548b23086c1a481490b224f1a503c3d307b205249f6495592aa15144fb49e3829253b2137ca0713c61ae41e983d5287e09ba503c9e3140e13ec5074a079a8e00bc50f8a07293e2892503ca0713b60dd450ad3590049278e6a389e3142a5e4c5114a41827a00924edc3d307b2276c69791d722b6418c25a82e923c128564f1802f142a353c10d9793004a0dd4520877d259d355641296f49a9f0d1410f4a1593c600bc4e98d2f2f262852697c3d91a5d278e6a3802f07b2287c4f189d3141e34be4ed84b30996457483482e92401278e51a813d004a0dbc1ba89b514721c144efc7790d1e1cd24edc3d307b212dc26691d693a70f4c1ea83d923ae137c8e949cfaada5e9a4e5c3a1295620b49c3499b8416061c0d94967904a0ed224cc6f30ee21c92017c967005e0b946a38a071a920f4c1ea83d922ca137c8b1402f893200bc4cd82f6938b537c9e4499b92ce0db419583d507b20d141a4833b004a28544cd87750d3e0edc41488130626)))) (q (q (ReplayFast.packedGroup 6 0x8844b682332176439416082bf0b5a03847a1810512520e444e888b3065a18c473340e18b5a00ac1198263007208bc3ec87dd0f1e1f5498580e100be18c4350861b266220142e44911805608847e7823312d9227e49189d1129a27b41128221110e28742ad820b044600b49f189b3030a00ac14780b3019a24a406d889f105a5e9c1da877506560c8c519489f805a00ac1d3822504421f3c0f381b5029a0ca429394888dcf0dec37389d08fa724b44df46e78dce1f4c1b7894c8fa7088c1129111044242ac01582910b16164c3e982bb125a258c48f825304ae3d4c88b912b020a10542fb93371fba449435c912f007e449c32e84cb2a6d1f4e111802d0e26192489685ad0c3e2314463883b0fc608a411182212156247c12b8f5322561054ab391248dcf0894111802d27c626ca188c8250ff620b41d380db041a23a418881e68b131dc4bd39387122115c6194895a8a67213c6f84431a556187a016c02d086214cc2b8837b127627d42c445718ae20dec015829112ae27d437345718fa6088c4f786f112660884b4389530daa15c44a246f18572162c2c9889e8b131bc4015453388625e144a680d513d910c61bd802d033e24ec218858913a226cc299852f141524de34e88a48b130dec016819f127650fc2c4892d12c516262c4892d80560a4411195c1051d16262c582210b26088c2c4828f020a5c6444fd6870bed15c6340976e8a671dc40c282230a6510c61bd802d033e24ec4dd8a3708621f4c15c818506f6277411185708fa700ac1bd86f185221b9ea1f82ba8cbf1f4c2264597a87e28f22b8ca3d0eee14ce49683e48863149ca1b8a36805b0dec11282230dce0d941b189370de21d340c081e9031e00b44ee8971134e28b44ab832d041610c429985970a1914ce449882f2dea28dc2b88a3c886300ac0168971126e269c119822504460d8c0f483650e9a0d3414785330b2e25e411282230dce0d342cd858b044210c485989770cf20be416293bb215a5bfc858408981124e0a2cbc5270ade28da299c221044642ac8728431a70616b4044d2c10a6500b6112822306c6063c0f483650e9a24dc1bd802b0112197c4ac8233086224f41969785005a089411183650eb20d8c0c7837b127a1dc421186e703ea227c2cb802b12960ef441287fb1ca61f9c4a1494b841a25444884597844a088411190c12166434c4bc8601013a1c743fa910905de40d2016c02b0dce08cc0168597129500b6373834d0b3608940168221044643dc85790bf0b5a18044ba84ad21e5252e2b7894c913f227c4a5443180560dec112822306c6063c044865f126e256411986e706ea27342968431051e25e6373834d044a162c1108223218642dc883859721ee181c04e93830fea4b0481c87d9058a366487744318dce0dec1ba89cd0a5a088c38e828f12ee10c435180cd137d25de373834d0b36089401682210446429c85990b90b5a55bc8568047292212b48584597803a166c2c585970b2625da218c01d0c02088c14780b30dce0d342cd82250b16165c11085930b5a10c486090c52ade42f46cc87d925824e0c85f897788ae3992218c6e706f62734112822306c606041b286f1069a25d428588930fa206c4098843105e525d633195bf292125664c983751271197e4af8375126502261bd802b0cbe022411989588cbf08941118363031e24dc3738993133a197c49c408986f602244acc22504460d8c0c786e712be25ac499865f925a197a044c37b069a1b9c112822306c6063c11090ab030200ac044893d12961dc419683b7105a209441187fb1ca6227c3fb9432913f14a44a240898dce0224297852d141102261bd86e7044a088c1b1828f0166060444f89cd0ee2022244fc22121c20dec373822504460d8c0c7828f113e02cc0c081b50d4625460668552913f02cc32f8223044a0d8c0fa83650eb200ac3e687fb1112394c44f89c308461f9a49bc2250442088c1b283630eae599a498c1eb078d24b6059828e924708941108cd6923f0884111825521550dee09e837a922f08649d34915af1e5e421bdc225068a0e441bd4907867600be11282211e4d00ae01582b3005d23c63bd86568f1725341b789b2805f1e2c017802b034a23c44ff847d125123c60178a2e8f170ac40154545a1ae095c8e6402f80560ac4017423b841a5bd2017c23b0a8a035411293c30e9a088c110802b0ea20ab40fa836b0f161df4017454591e208949e1874d044608840158751055a07d41b5878b0efa08ec2a2802f927600ba2a2c545251d23c611d943d06da00be11293c30e9a088c110802b0ea20ab40fa836b0f061e2c3be876b0566069436a88f1120e00bc508847d13f5241e4a1847d12a100be01582b3034a00bc51e847d140900be2c9858b005608ec15985f7034a14bc017890708fa270a483c52f283a209c464890708fa280a483c2212d061a044ae9763093214dc4d848f1925a24644888931124624bc48b941d0a5e519cb4147f98a5623c2017c93b00560acc4ea8951147a00bc4db47d38a6e1142313cd6b2e69180e7e682551e4110c64e482f8870f0dc4bd3423b80560ac448f823b287e27c211dc02b034a11f44f041a581e619140d2402b930e50fc01541af81665e12017c6f5030a1dc410593872df651ac4128827103223241ab935b08624c6a015c9d3131e00bc4bc8387126e) (q (ReplayFast.packedGroup 6 0x209441189630ae200ac1d389071a96256c4b4855b0b2115c62118435286a25aa2aec7032c910c462968918829b00b41cd802d073224240a6801b122505360168381005a0db401583a7044a088400d895912ae25744998965041a1dc42c481850dea1574319882d104a377c452814d0d2e0c442b849598036257a4abc01b12e1254e11a817680e301d403849518be617b409a494d83361c3ca8584ab06cd07363e581cc9297083c9df81ca928b0c7435b493981e200c2497c33b294524b61c2827f2bb604d2494c36b040a0a9ca044919830e4f94b289654801711f453040018002002c09d490d85665602485d5a307f5164e2c985d10b9e23ee03c8030909b1c0c39a4037806e021200ec01d194120c600e8b368e2f007438b4749803a1d22383c01d0e0d1ff600e884c833300740cc4065803a01923e5c01d29191e6600e97b68bd300742f446a7803a1a9a0a0c01d02811bc600e945c8bdf00742f7467f803a5c2a33dc01d2e2518c600e95d88c370074b75459d803a5b622cbc01d291d162e00e8e328117007404540e5803a0392205c01d2a010ede00e944c86a700749cb433d803a5162191c01d27b50a0e00e8282862b00749b142c1803a4cf2136c01d254508d600e92a083c700749524031803a00c209ac01d0b39044e20593c281fb1a1c2be88fa805f010ca9c401b805a00bc17680fd005a00bc1df832b051a044c1b682250442088c191839b05d6006c8628fd9221e383c85c903b0086503408785ad0c021f643f087dd25821f149859549026a0b041a981a903c627644a48a3e83c700ac34f81e3121627743ea876d0c625a620f1c02d06da00ac1d38775076e2524412979d0c35006e07e802f005a0efc191838107320e6c195811306da00ac378801b138e284c50b89af121a25143ba83b70d3e19fc33d86f510522094b7488130ff62064087831528da078c136829b0c621f2c3e2956480371bc4016802f077e03f419182eb07020e641cd832b02260db426784c309aa006c34f868112ae2774105963f146e177c2cb401b8056162c110801b13b228fc4a989b9046a061441688251466208c3fd93e51ca628ac19e8a028de300b401783bf06460bac1cc832b051a044c110822320723ee48148601281a1f643ee92c126165524ae586f10f3227644a9969104691e66340942c8de300b41b689c7142625143ba9691076d1aa635494bc867b387496193ea86470d240174235805a0db4b0d83b51476083415c892e81fb00b4017828d0226241c17582ed046a1ff411282211f963ee407e8fd8846b089411090c32072443c07ec10f01fa22420e8d36b290e187207ec65d1b5500be0168113044203f40e8802f046a435c2d6828d1f9a00ac148940d0fba4c2c418822104461bc48544235805a0cc4196838d13b1074607e802d051a044c110822301ee0ae412281d104c23f5485a87992215074607b833c805f00bc0e840fd844a088419180fd03a308d4016828d022600ac15c82b51346264c1cc838103a220943fd8e5326ae266211ac02b0522242411a82ba92130e3401647fd8b5a00fc016940d07360e641c683810fc21f744d38939132626443db930b270e209440c946d0ffa03dcac647fd80560a4415d86f18c924c5219ec2211f9a435cb1c86f081fb00b414681130442088c07e833d21523f3486b8799807e58e4ac646f1844200fc111958d21510cf607e832d067a0ad4bc989d0867b00b41c6891881fb0cf4016828d0226088407e8fd704be098478f8fd5082a3f440d7c0472b12366207ec02b01b603ec07e81af0b660d566cc87e1107654920d7c11304420d540d78f4d21de098420a910a86ab08841118f3f215a098420a90b4835f01b40158601074e00fc2d6940d285a1f643f087dd25821edc98595492a9a187437a81850c561dbc99887fd035e5b9a19ec6b9005a0a340898221044642a47e690d7007e18042d6833d2b260d541f090c886ab104420a90cb21aa19342df94e528ca178219ec02d022608841468fcd01f63d02149c5f5069209ae61c85988227044c0158233046b241ca1f899e822724ac015823504660a44016839b07320e341c082bb067a0bac1a48245120e02444c989a7127226444d189290ee2082c9c381850c560a4c135882d0226209219ec02b052200b41c682bb0466162c2c983550bee1bc419e899e86ab00ac148802d071a24b415d41138dea00b41b6881906aa241c484802b074e08847a5927f069201b44d2952b03ce1a740898798867b0894110833d0645250e3a793c2927b04c40c081b29277095c82e492d844202447a5492b851a00b2494c2210446248eb87971e923f17d43549608922342a412b9120921f3f3412b8ffa8d5707dc355489f841a0ef21c3c771070d124e1ba84928f0b131c49541618f0a05822bfc6710afd1f4e381967c8f6b0cfc3da478b8b4e32521eec0a507b902560ae8094888b18f422240ef803a0a4401580ee8dcf14b4b3b46a18ee25a0a2e4c5ad2cad0dee33493b4861f133cb9e414583160512070c0f12d9500b601689f901c100b601689ec857f0e4415d402da93e00b2070c02d293e0dec15f87d3044a088c01693e30f16038215fc0e1044a088c01693e30f160adc4e841af900620040f3830f0e95038644f899f0dce00ac1128223005a4f8c4d9826b035e2444136890f0e26) (ReplayFast.packedGroup 6 0x130497483de858f0f8c3ad83f10826004c02283db07ea16ac9b78833258a118c16396111d4a3aec23485ff085e003c2b28d5327a90b1e2318013008a0fd49b7883307c63b4477382c712e1118e009804507ea4dbc41e87e307c6264c231940d1b39118e4c98013008a0fd49b7883d0fc65844a068d8487eb0f8c78d96111dc10b1e08783e30eb60fc42098eb908d220fc40392c52c820fd47088463058d0fd62be857b07e9118e17e93f887eb10bc00483fa87c7004c2d7804509ae0f8c41e87e31b32004a1f8c563026e095c1fa84230026011409b95c9106e4c2c2d28cd107e23c6c6ad84298c9a4c521f8c13707ea58d400980452b9220dc98585a50ac60fc421485df0d823bec98a8e228853004c02281372b9220d495885a508c617849b8864d0cba256a1fac013008a04dcae488352562169423183f51d9a19342f0842919a2562c7684429826e095c2b143f5826e158c214825707e910a60098045026e572441e87c7106620fc231964108d210a400083fa8acb3c04b088ed68ac7518c00943f1802612fc2d29403107a20e43e388af0026135c02280bd07f2157c2b092e32c625c6a12dc01307b6261c259899884830ccc635401387e202f41fc86ed08b2114c4c183f10eb61054009825b096a09043a98761026e1b943608dee84b7004c1f880bd07f21bb4229875b082209043b287530ac6159475c8f1b1da2137c2348415026e195c3268cc880270fc405e83f90dda114c22c875b082209044068eb91e3636747688ee7079a11a404c96132bd2096c6eb84151232215401e81370026018c214480d87e209043ad87530ec22034b098415026e1f5c37286c1099e37ba406c3f1017a0fe4376845308b23b8475d83351b091bb637683f10eb610543a982410ec21b9409b855f101a193478d86c11961203637683f10eb610543a982410ec21b943b28657026e10442b28cb50d823ae46f08ed11dea589cb0f84df1dcd1bb61f8875b082a04dc23187650ea6195c20882410ac215946718f011d523b5c77d83cd0cb619346f08ec12c6a112471185f90dd90fc61f88e868ddb385445e94e487e7503401f955487e309044c38e9f0ea6157c3b083f1026e1b943608cf287e31d6c20983f107e512362e387d487e709044c38e9f0ea61d8472586e90d8a37ba1f8c2411d3e39d44c3825b08d239ec74c85a9132635e4b1a8e1b012e18043ad855f0ac605c46d8803d19c239d44be82411d3e242426f83f107e64e8447a425b8abe159465e42418eb6157c2b185652c22123474082411af2264c73d825b082639d437684df08d2331a376c48d1d0d096e246880d1c9604dc668825b1d0e1d4c3b086ed12d92036b08848d1d021d6c0b88e871b6204446a980432aca1f0c3ef880d091a1d6c74381711b62354cb088e81022255943e08867082639d46b882e31c71203609b8cd104ae08b2120d611091a3a043ad81ff0ec23a1c4ce8db10482104c73a82e902e225a4192880d27f2211c4ae8dea933b123474c848d1d0e354cb088e8102224df2246c0bd07f258443ad856508220134ab785b907da105409b8cd12c56118c4ce8241007a268c4cf8ea91df63b0403185ff0b42193404c8469091a32fa4d1c75b00f6353475d8ee1084f590423484271085267e3ad80bd07f21054b0884112ade01342dc83ed026e58ac4ce807b133e3c1419a8eb4933f1d6c05e83f9082a5844208956f009a16e41f681372c562674120803d19a2257442487c71c7526762b185651b16365c6bf8d851a7e35f24c1c9831df52666b088ea4932702f41fc85610aca37324c8c7db256256f24c1cd8b066a3b02164c66305911d6e4c180bd07f21d6c0ff87530abe07c42b0817702920bac17787350a9d263e20c85cf0bed263614e828e9317161c2fb49879aa6261c74f8dd70966584c77349879aa6132c25a8d671b612616159939c930707fc0f8817c9303510c15993dc92fb0f2c1e68e7492f300e41ef934f12e925de03592f892eb00e402e8255010925c6b168e4692db157c2b1896b92aa2e8a4b4ce4b03fe1d841928e3927f236842ba49658b9e10324b1c34f12e9257eaef845092bb137c425495b8ac61584721960d1dc1255e343857d118123ce14382ac91df0ccc5fe40bd91de02f447985270eb61d4ca0c873891df07fc0f8895b02ee255c20a813719a2095c477855f17151a463488cbc92b7255c05e85270eb61d4c6b94959851a1182477c957017a149c3ad87530e7223bc25e84b105e23712477c9572c2202f4477875b0ea6149c39c82f11b7d23be4ab961111dd255e3a9875b0a4e1ccc05ec0bd12b2255c71449598abe158449089590a522cc24acc5610abe24845954957817a157c58e855f0ac234d2499c71b19e924662b18561021604442548ee6817b0e64479852703e207e405e48f38eb623cc3a985270e722462479c8f3073a2462498cc8b08fa32ba48cc55f0ac2244e6538cb30a52325a484c65b0cba23d6740962d1c7123ce2af8b050abe57dc64b464181aa074a31ec75f0ea2190431e85910dd10f5647a882311e621e41ea46a3867226b4b5383250e9a24c2323c0ab02e6191a348c47d19e11646348868b02691626a6d92d88ae319742d4871d0c021a1c46892c1100e26f20a6c01b0056244c06d814d005a0e641cd838d070224cc4b8895f12ba1a8c9c38185105a))) (q (ReplayFast.packedGroup 6 0x37666ae93091e2d375e21786ee8f3b1e741014dd58ef61ce26e7c669025d3736110875714120f7a6e5c7570f393726406933a9b8f19a417c4dc58be204d26e1c1491df1370638293d09b7f1c0c1014dbd8eb21ce24d5d74704c626aa6dcd57d1ef536deadc93149b6b097c1298f429b6736cc130825f1f0d36ce8c582631ecd36166c2826104a6438a6d8cf3104aa40b251cc757147136be0a58dad828600c269bc9f304a634da6d5c5ab2f1618726d3c8c51076559a69bc9f304aa34da6d2d3531ed1368e8e082631ee136862c192c29b3b555c1174d9984be094c7a34d97aa1612ac51a43e393e60f8a2c4c589110d365620f8d8f9a9a05da40ac2331029363638384c09b1743f493489d32459361e99d801f1345361686382572315360e2028407140935fe25587c886bf0d7c09482dc9afb1c3cb3d497d833225f26bdc0e32a9d35e67b98263238d35de1198e529aeb0b345124ca7994e325c2958b049ae72db45d18b5d159a35c63ba96fa9adb158c34a4d6b8b5e5f7409a4a1d9fea15d47f146b18d6228726b3d0c904ae46626afc26104a644326add0ad04ae44da5a4cb49065e2d920aec2cf02b935663bd86570eb25cba6abcad115860cbc5634d538eaa1d9c32b4d51a086452c26a91469a9b01d40ad840c93b31d3cb0049d3808e170412b89d884bb09744e94d478b06163c34a4d4388a2145c2324d3f815a06642284b37966e19fa69dc407006134d686b91a72362181e303809d08d256dcb204d31846a00c408e81789a5f0eb409a8a0908c65a7245bc25f1f51120e23495e9116e120a693c22302d2047402981ff00f202ac0184d118b9a1ada680c56308c60be2671c67305e9335e504832499ab2824a2a4cd183f607b40bc4cc98c4605da654c4650a6e58ba128c21907524c5c9c082509943184c09a44a3a5da128ca004c958e1a1c244a84bfd8a7e4cda5facb5d0dea2e9259bc04f02f5286e3b986d286d70dac3848a1a9483282c84f4a3fa9fa248467442518ba2094251ec75f0ea21ba2510cca925ed096e1d5820304b6288251dc76303fa13da51cc6130ff928de3ab8613141128d638796469467064c0ff812506d528c62b293a4945f10e43f34a2da0361b0c80f4a2b901a09221a3c69f068d004e16680128ef31de42b04a2982ae01e2512c33b28a9288e1f1824e94431c2409a479d8f3a1ac409a4a1f846a5e7a50ec4050bb5286e3868134817f53e405f4a17885e4e9250acff70d823fea509c555187a117a508c4cf0d8649a2507c4d709aa48b2505c4cd099e132491a4a098d661abc09a4a07846a07fa502c7070332148a501c60d04051b7e5d792308db31b6436f820282eb07b40fd892902e9280605380f493fb27f450092130d8a4812500c6c30d9248224ffc20f039527f68c7918b0d82461a219c9df0eae10ca4fdc3cd079e478a4fcc02d0ef617bc39a49f78bae35da4fad1c320be13248e449f18ef21cd24f7c1f503da073a4f6c1c1037607fa4f5c4a10a9d278e3d7803693c30b4c01842db85b604d24eec2d505e927662d294b693af05cc0b5857a93ab05cc0b581fe93a701742e095c693a340142349002939b1f2c0ff49c9824200c2083c107020207fa4e3c1f503f604ba4e1c7790e670b0439949a38e0e268a4dfc235262126ee6a195209373066429049b7807a1f143db95d09367558417b49b1835216b4b2749af8b5a16c485249ad83c613ca4d3c03f023126963b187550dd125c605680a90abd1ec634f8970892f563424b87b093471834228499f841a293a4cec7210c3d2666bc183bc93271c1c29148418b521c6c42084fc86c30d8414249878bfe0f3c2d4865b25fe4c724c1c09907e5125601e8495023115be23492d687eb066421e80b0832f065c0c98030836f013c0b3816d0af615bc06b81b707e925f6056844e82bb0574097497184660cc4968496d81ca04224b4c3ad02b207fa4add60b2dad24a60a1814b01dd24663fe873e92130cecb6a46a3859a0df435148f5a782117a2b7c14d0af6013c1db80d68a731df429c856e91d714bc0fc484786a620e607782ac901b01cc03781fe8faf3c5414747c788d211fa3cac5b327d11da6b2284aa8ecb02ac0ff47618b5a08a2009c013125101c600980708c8f004c323475b80263352377c0130ddd1d4e0098d008ddb004c3ca41db8026076a36dc0132ded16be00997d88283004c0a0457b80265ab22b2c0132fb5158e00997d284a3004c128456180265f7a2afc01325d514fe00992ac8983004c9bd4463802651fa217c01329e10fe6009948087eb004c9d842ab80260aaa1f8c01311d50f8e00993b287bf004c992435580261b6a18ac01306290b1e00992d484b7004c97a420580264b3208ec0130239080e009876883ff004c10241f98eda5a020f8c20b06de39e49134137841e3a8c0bc40bd88d2017c71884828173003c00280b8808b15e42174013802616cc1aa804500260b1c05e8d6d2c2e362a05ec04500261d6c4c98137082602f46dc8db508d2559c41992c51be20a246d140bd817a0fe42b0855f038a153c3898013008e07c477d8da5261d07c63ad82892c2604dc2098993002612cc12d8ee11d76387c23485ff013a14fa09bc0450fae584c009813707b61d6c10181ff03e207e40b8946304ae0984668897f1ca10b1e6a48012808b004c02282c70222) (q (ReplayFast.packedGroup 6 0x3bae22c84531fee3bac8d54f118b5a4c5203aca37064e07ec03a8f109b575d2477a8c1b1b4a369c3008dab0e2613142658d3723951bc60698289018e115c51b86f09f6346547b891c3127e44727a6d46323293c3615b828d0512035422b825b158a518c8bf425b857205341d5825b0eae379423183649b4f5d246d28da70c3d34ee2ca843f1a763c3260dd0a904aa3d42575caeb183534de69b8d6c9d870a2422b97491a6e3bd46d2974f1b56132c6b68ec29dd300847744f47a35e1b048d94f418c1e1c426e4c3e31b9113be2778a169e7f014c33f4f1f843219fa78dc5b92ab13c660ad92d92fba093a78bc2231db21642789c1ef03fa05f2788c7e712c93c3e0f693cc9e1b04d46888a0294af295c5324f0b880e01e2784c7070ddd3c0e7818f209e0f503c0bd4f0584a63d12781c2631ff53c06b9b84b504aa433a77fd57d23293b967729053099e467277ed7491b56369277dd64d08c13bde29f81349deb3664b8a4ef38b6e4f72762c6451de50b0e08782c29b47368c1308ec49de703cc1564ef1ac8a07ec9a586b3064d3bb6a3b81349b1b194c32a82b9029a1bbc2768d8c9dd703ec2414ee9803e06744064ee78076020209cc1a702713b9626584cd20c13b862da85f69db7254476cc60b0c1e0b1a76bc7692ac13aee96c8eba9dab2cd420f4ed383ea0ab2768c12505b93b3ea6d84189b07360c9dd4ecdac9613da765c4c72f513b1e8d484df2379386670c93f4942b28547ff4ec584be3e9a761d7371ef13b0640694429d774a74b2597ae957314b455c44f1a5be4a7427884f30bae592a75cc0b70492536c12581632fb93a2e7b9871b1eed398e2c584729c932b145748ebb0bbe306a6fccb1d18c20dbc6154c1b9d16306c1b98c8483931a3c7318df8804b4a0c0e484c9004912e683d908b09724252520ca411415308e25e92229617308c626836f1615304675c8e491822319a51aca35050e21fa75fccbd1cde2f1a75ed6dd2ac132a6654845e9d772b1457485df15d53a76903864d24093286230854f0d1a1ca46504983a3ea260c8064877a7963a7443b4eb9aaea392275bc5ef2ec13ad66238c1f06e232ca759c335240d3abe2d382571d5b1704b214eab84ae08a2754cea924ca12dc8514ea9896a133c8474ea7896a133c818487790ee4f2a620ca8908fa3102752c59d0cad345e68b8ea1957a11f466d4cab9856513c6744c219842513c655431186222e6a372c6e50aca254274fc5b124f53a76bb897749d3720fc6dd4c2786ea309a74cc257241525864b086569d2f095c8774e95899612d48eb4e91824a0a0a746d1672446486c40491349d172bac57d4e899cca08ba2e9c2ad0c8a174a743d5f308ed14260c385089d0b21fc2a74e27880210dc09a41c383e6389a0dec1c3037a07fa741c25328c53a060cc85249cff1c1c2904b35966a536a6fac75f146d04960928df4873f4bec2ca839e9cfb18243068355061936fe3bf8dbe9407182450147a38f46114249ac4a1126939ee22992a89cf3143c25442ab96ea2df423e8a5a83b7076cb0282aa944715845114e7788ea11cca7081ed03f65b12732c0471cc939d680c81a7212939ce9d287c88a8315040e94e6d86b656ac16e48f58b1a16142ca88f49cd71acca2340bb8e4206b405d4e69a45e425c26b92709ccb00fc0218fbe926324c454e4e638eae1d343724e5d9cba560272fd5f310fe560272ec87f2c5d262e2c7898a9caf12e492f4e5196ce2e441ba8aca9c9755f48ec4e4995ca2c8c1b88af09c8f07bc0e54e43aafa48b271fc47d1849002e5d0800b170d37ee34a95591bf538f62c584789c731d5c3ac85da9c6f2c1c2ef8b089c670ccca714589a5be5b5c2c44e318bbe2a82715cd49245d389e0f581ca84a3512412844298b4210a21eac52907a914ee0f6853a87b3082c1ec4065805a01920a0c20f028137363a78dcc941f133c5074d6b8b5a54fa418ce271061197e308865e93131c246b5490982b22422339c45713110d7e339835e9c530ae40a64e2785620532712c50f08a6161422780270b0e12b21f1c23107c5388e2eb82028ab7156ca6549cf8412273a4e5c52d13950f662ac83d8927f180449f4e2183264ffa68fc52b1a3d099613297ec9c3f04acbf54e1b86e64a622cbc2250b2d022e016808a88175a6c2054631805a18c270cc47729b52f765d88b6304662f7270bd143247e43f4303924e9c23312c626868118852f5607a81fe85b7064c16d4a41898a290200ec61112fa0072505ce1114162f5270ac20f27a626fa708d22d2466135483d4e0fa26a486c8758607242d379615c814d1bc923be4778be106623192323c0a70c8d382619d93289483132c520465f815e197a6a1cd4308bd373e3358dce9c070cec17a426d864a5a6c1364cd799ae08841904b158eda2c526ffd3ab0a491bc6b4d86f09bf71ab42784b4b971e2d2c5b34df98736277a16dc02d05b60da26fac12903fd35ae16a836482330464a43931c96c353741dc40e5805a039256ecafb06622b725aac14302f12b4e0ad94d30ec635aa562cad315892d3610596d32c7e1a745a64ad396aa0dd41b78b60958b2b4c5628ac69be70b4c1b142db84fe0b6c1b34def8b2a183c68882029bdb560430293c09bd7078c27a4dcb9b964e226f2c3231941378638394568bd317a49e84ddf81560a1211fc69d047d) (ReplayFast.packedGroup 6 0x28c4120825a852b0ccc630425b851e0bc440a424196220534147839b052a25a46978207087609043788b2f18fa393468789cb1a3102f603a85f508620f4c789817b0bd617c4159841929b602f412d896b0ca6195415b82b3057205342a88d2f1e4e183417282cd05d2392c9e88ac48aa30adcb9f425b856605ec789843100ea106405e94db07a64e046cc82b30be217ac5888143029617d432a82b704b60a3c1728f27052b0904baf86f118f9096e1598b11056e0ae40a6828d018e115c6da8031293a268cb6e87392d7d02f62f585f50be2194c32a82b9029a02dc0a581431a7636346e5407582f617c405e940f0be217d42f58431017a096c3298f0f0fce0adc1e98f1302f64e0432a82b30572053420c94db12ca00845f78d2f00ea596c3078dff154e329c7218c4712d60ccc658425b856e0acc05b8bee817b17d41e9817b0bd617c4329865505660ae40a68551052a02f4207805308c2180c1468289018e25ac15c814d046a1954329825b2702264c7898f0f02f60adc159864902860ddc0188079273a34bc51b85f92d3a0fc41748ac51f7e270490343d3829205ea05ec5f10aa205ec16282950572053415986550ca6103c02986031e264e047eb85f512d617ac2f886530caa0ae40a68649028628c477d86ff026a17e405e42958572053415986550ca617c42a8840f02f6014c3018431270217ac2fa82b70c920a544c98461051a0a2406a83d31b320ddc9ce8a372d3a0ba440ac25f1f7d0f4e12d82410de22cbc63e8c371a1e33cc9e2836f09120ddc8fd42958572053415986550ca617c42a8840f02f6014c30183db086204c47898f0f27020adc3248527058a0f4c0a1814914623f5c77d871307363adc33c82e91b3222dc1b382310c3e2314431847f052a37e426d886f0ff6394c3d1cad9175a0dbc5dc43d38a4e194c3f381310bd617d42f88655056e0acc15c814d028605245188fd70a4a3bec260839b27a21bfc1748ca11a220d9c134896902b20c84103823107a62f0412086f1165e31f45e88c37052e552c91346f1866613ec63042418482341a1e9caaf250a293c5418a9115762adc1b783d28c073c3c3d1817a8aa33c4c0bd85eb0be2194c32a82b30572053420c845f08b6536c146828901aa1bc412d81430dda3f5c42082f4886315445bd86030aa23c4c0bd85f50be2194c32a82b9029a192440a840f086216bc4b54815902a15440bd85f50832119406980c71e9a25ac15c814d080e36b240ac60308a610642a88f1302f64e042f585f50be20acc324814916223ec44b580b711f5180e2a88b7b0aa23c4c787817b0bea17c4329865505660ae40a686490c0624fc2078053102924fe2f585f10ca6195415c814d08be0a341448f0d0bde4f44420c5631bc92056218896b0f473ae4795455182f617ac2fa85f10ca6195415986490aa221043d18eeb281e1064a6d8daa8b5f056c56995dd0b5e10ec9dd47a39e1e192415986550ca617c42fa85eb0aa2210449f840f27263c4c0bd9381057205340a184310f46194c32a814314620acc588814908aa0adc15c814d0c920a3c172839b07020bc440a939d1b0e3b0417e8521040e30ac60d8fcd2376469c8e8915709be12c4be84c1b8572369c7fe91bb0962306a6d3c71b1d8e46f469bc4b119c130ae8d191b72396454c26f8ecb2fa120567938d3719c2318465e8bc719ea30ac5fd87710c66205269bcf011d963de260dcaaf163a33846748c6101f2272a3d1cad32bba10ec21f87a296230a1c6f6493f88321194a6d82891b55210632486550ca617c42f5855127020ae40a689930c063c1c78787e7083235340be820f1e2605ec0a186ef194e47248cb8f73237e46b48db803b0966393a301c5eb27020ae40a685f113263c4c787817b0ca6195415b82b308c2116c069828d05120354063840f0572053411a825b0c92050c1bb803100f24e746978a372d3a0fc417496bf231a46148c48841231d15460bd85eb0bea17c4329865505660ae432485510ce6180cab48eeb08323ec4a6d8da51b4e5d241478c1b0e26071c49f86011a6e2c44b848efc8c0705ec15c85510ce64e042f585f10ca61954159814d0c92114c20c94db1b4a180cba480410b564dbc41b930b0c3a4c542fc8c1b026a0a1c1fc890c91f717ac2fa85f10ca6195415c814d0296050c69d8fd70f391546787817b270217ac2f8865305661f9c47d956908323534a6d817d041e1542553c54d146215da2a8d569057205343248da70e2637842a848fb8ca63c3c3f3817b270217ac2fa85f10caa0acc15c814d0c923b0c20782c5086223ec17e80b71a5e4a4c2ca93ab1fae184c77d82870e264f4455382e91f993f5e2f585f1057205342f787070a9d2a9e7bb8ffd237646c48d380fb154d3f3630f88bd118e201c3f1940d143923ee0bd8053081e3c4c78793810bd617d42f886530caa0acc15c814d04963cac0a188fb050e37bc09a84630ac60bd247dc0b10c3623ea795c15b15a6534caee80791472048c14080309d87106422f94db1d861c4c6d340bd817a4c147d440bda60a40749298f2b248203ec05e4fbf9f523e747d28fab108312ec4204eeba7822434af9958308c628d2218cf712386468477591bf086249f47fb80fb0176461c143911d0b5a074630081d0886346fc8e1846123560a341448469230e447439084311be1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155286cc01500422f5a860c3cb079a485285fcd170d021a42058d3811e1e02c256fcadf174938fe046895285b7009c16d8284986b38fc61a50bd8d162542766c74f1d991c8e3b68722a177351caac8b4a94a7294c58247bf841a1efc07f50b982de013c0b48149116d388e12585d526ee388a500d38513fd0a9e1538a00a167259420c4a3f9e62098c8374529947e14a274cce9921c142c690491f9098641aa494c1ed03f624a40bc50afa11e002a56dcadb05f53eb612f82611f5942ae5a5854e938f0ab44e38838a153100471e4fbf815238f2593c4fb164d3eae11685a728f50b6616c8fbe8bcb169cacf85e499ef3304559847d19ed33767068cdc9d57169c7554e6d815639b26dfc06f1f5516be38685ae98030ea46df493586fe30020afc15f1269272611289c89a4f05c46934013875a004a50fc59b143d37fe3838dfe8947161c251490b879a242a51cc75f147137be3058dee9423135450849e7899a4f52496c9e71259156e1d2855aa13f5d04b9f4d7d833635f205fc32b017d14a62948b1c8d231a4455750918c8a423e5eb8a2e946f28dc5974bd788063e7a538cbd71c7e29c20f1c1f303f6078a83ed069035a06ac7dd484785aa211a83ccf4b001541a6828918903523fb2826d28d23393a1e0698054910f3a1c76244adadae129c2568887054610ba357c58f0d5e5a72825c08d00c905060b3808d02820aea818c08f203b02340184dab8e9e36aa4c7c98f084140666a4917e9f2309dc3384d999b323e427a3cf47235540468e591bf0d82471a802c0ef0575400e199833114e52a1e0ac93c694a75ac46594a45adda2914543836f14a53f967c080fb200d3f769a593f50559324665b847d192131066208c489a2711f46474d0b9a2612246854607a3d247cc894860721c124864908d2c9fb313ec64f40f188ee536c0784fd78b161f9a7e6c4b7099e48027dfd28b00613ed610d81769f63425493684c324b13eae1538248935b048c4d64e399c7204d27d1c1f508f234fa7cfc93908f128be0188939145d1d2649c874908e933760a68e590e910f061e0878c908b346c23e8cdc8903021c42284809f3b486442590f08ffb1ff4a694e77ab0239da7cccc9506cd3cae7d584bf1f3934be795823501c134666978030946f28dc68c4f6199e62cbc2978d189e8b129c3e449db9d2a276a7a0c2e110fd04fe0f6813e9e6f12ac70382f89e5b030c0678f2b841e0edc4a940f188ea11cc07897269e1b4eacb07858f13252f56406831b17a93c060fa81ed039513d69c4876309e93bf67da82552219251613182571e9d13c627889449df73cec726c2571e5927a64f48e4c8b2711f462a436386c607cc2c94eed8c5622a249cc0ed12713bae86d82551ef53b363a885da9d1b392cabe8e8c837f5c2425984cb04aa43ea0dcc1bf037207fa765cf5f04aa42f2763cf4504ae3e4a760cec10aa53b0e5458ab506ea292a760d60b1821078e05881e29d6f09547aa4ea5986e31f41b78b2e9caf0be44ad87c89ca71b046f44e4f8e06347262dc47d18b53936a3191e09c8720e415d4e078aca4eaa5c0cf9f1ec23e147ab88091f31249e564852f17011e1649387849b333e8c7c684bb1f2d1cf639e82ba924f249c70384d11b31381e4938e5724651e7615682ba89eb056c27a874f0f3934b66308b1d06ea33d2338d60b2dae19c23c2cd2d0f0a48d425992608ce30d941b186712cb92486b5f960b124214a65988529165537b6016898906c60d4c769435fab2a0d7a423c2d3108d37867cb825521e11e763ab875f0f390d7e1258a2b06be0f8a6e5d1eb04ae43726e3d0b904ae452a6d6cb2d149e11f45894dab8eae1d7c3b1879c9b4f538494e8ec48e7b3b1494e873c9b3312ec911495b92b655826c6d6d71b8e12b26c3d3f9253a105a6abc2cd1aea1d5c1b24d3b988e5d745824ad395a61872671cce312950df61be813c99ff17fc3064b4b8e0e149256ecadd1aad23be4778b4a95bf14bc5664add95ba0ccc1968ade98571b1436490248aa333fc65943f987f2154461540a780e207fc05380309a5f08d403c4d0794124ca22c9d55306c607d42c94ce3819e030c11a93ae8ecb029c3b24ca182ea0ab2615c3f91dd903465658b8f16b235c45b340c581a2031411a4c1b83c24d1a38fd65f23a21c7c8e4435d86ba3d02601cce308612eb6300860c89af3cdc26b8faa94cf0714a294a4394b2290c1ba8a6695a74c341f04ab7857205343bd8ea4954f236c3654a378a5a343a4f0d6bb13c20d92518c1f3139707d403c496fa332098c7b4493f8566536a47dc2dd2ac2300a03ac075084122de2bd80d690df0ae40a682c12ec1210605480f480eb50fc03a481592fe5f0a306c5ad1c0e08ba301caaf156e13ec55d45fba412476425f91f88b5f09fcb6e425b84b6035a2a8c27f026910c617a959905f5096e05282810c25090696c8ecc817b17ec5b040758ca6195415982b90be217ac0bd843107a601d405e8eeb12de503c20c94db0bea0adc5f78f2705ca0a3a05ec0750bea10c41e9817b02623c4c9c085eb0be2194c32a82b30572053405e840f08aa16bc588824112d61544697860d140610ecb6e8697051e0db45c58b95159a2e6c0eb8b5c84830ae40a686550ca617c40bd8f1300ea02f420785af1e1e115422982b70bea10c41e993810bd60acc32481431622) (ReplayFast.packedGroup 6 0x354996830d265e5ccc2a384ff082605021cbc74f0c490506239893081c30244070839d028216d439d828f0b0a026c01695cd031e06e41cb8279028e08d21cbc0e1073a05042da873b013657342c2828f031e06e415d8169072d063e14f87ee81c30e74070820f011e412a070c39d028216140e1828f0b06022c02a89ff031e00b40f487cb1bbe0a740708d8e828315043f6817101361fb42a08091073a00b41cb81408fdb026c3f685f70b9e022c20c47efa52e24d415d47ed81360244ae6839d005a26241ce828f005a1a2476d4799805a26222a0c39d03a607dc0e18f010a821274045809b005a151c31a87ed0bee4f743cc85cf00aa01e43e589fe8fdb0e7404d81d303ee18d41a482fa8f33104c2fb898b0b9a34e464b41f783ee391a31ac72d0e521a3c29f85f681ff00b43cc89de811716dc0e0841501fe0e5c04d839d081e0a3c04582bb04f609e4a70863512951ef639687290ac63bda31ac5b703820e74016940f00a615249958461123258bca4589a88117022c10885492ad103fe2db81c1073a03fc14741c181aa033c96140ff813610541ce82892b6603fc12e9569140103fe17781d30e5a1ca45fe409b873a00b43bd85ef0e724f44662809b2ade1054500409b81fe01d407f85f5073a00b42f785eb0be21fb431a8595198a1dec04d833b0f7a080a07fc0ff056607023f6c39d005a1bfc09a40ff998a1dec1ce802d0bde1ce49e880ff2ade103c54840ff8a8e0e743bd82b7266a2f5401685ef27a21ce42938cc5056603fc31c85f5013613042b189090f7b146468840ff8cf217d415c85dd00f6104c9c98d2301b207d40f682011e02108cbe784c101661a5c4978cd1065603fa3ddc7750d9903fe3de80ff0f76099a07fcb6301fe296a3dec7ef0fda208c4718c210d9a1dd462347bb97ba29ac07fc20d01fe1eec3de88891056384c6104cc58ef60e740168bd50bde1ce49e885f1266a503c0e2828f0ca60accaf98cc50382104c2394bd58a922f5269cd6691e89057635b84a702b93316177807497ab0e74016859d8ef616720e0c77b073a00b40e0859d8bde1ce20e0c39d05721dec99a802d0b3a2f5420a8149013607044bd4bd5882a104c1a4833b041e05240b593d300ce2f5404dc1f7013602cc4ff4bd58ea6083c4f68dd7051e57746f78284940f2f5451541c1857207040dd80cf018601d40338a06994b5534a43953e83bf077c07c81b489df13bc0ff4b55af1e1e4256fd78704c243da4f8c2771b4d21ee0c3940683bb1b2c472887b104607721c3c82f070d27a68598420938b18f423c49898f3227c213ac60104e925b6abe919692572e945ae8acd138a4e1a426c7710e4d20263a88dbc8ed32b7c5c5474382f6086c79f4127a74a4eac09381788d9f00e4a8844e38ed2256a24ec54903a50d761758f4080cf019c07a433d83ea43ca18ec31d04950a9e15381fe856b20344fb425d8a921cea122c74f1989087610e94f71ce9087683590090352480a10bc4590e75084610884e283f307e40e3c7430d9d06fe326825c82133364a3e8bd08203118c1ae820281830a04147409181220302072c1c701ca06e2060c03b029200ec065803b042e04241cc8f008077024410b803b0eaa4b3c0fe820101ee0424146963d0eaa1d7439a89f307560ea4b5f8d392e1a39c201dc2b1018200ec20a8217125605f4060803b0b6e105410b892b02ee503c0668f928077024401d40d182aa2d5201dc21702020ad41a480c10832173c15c93371d9e085c07b824513160c344c7859f125605dc0a182eb05c2052c4b680b3019a0a2419e805701c2101c99c93ab043a1274a8294370e9a0d940688e8d00763b045759707037e13ec6f0871d194900ee4f48e95007508766588e8d1fb2325a0d8cd7f05ed047e1908e6b28a9030604880c0820f154ca1b40c1842e0304080c92b02f9030610b8421083e0ad415894db125605dc098912d0166041c06680c1051a0404144811f281e502c01683490b3e16142c3833d05c2015c07084072672285c0d8819b27c6154c10e8b7b194e3d220d8c181057203dc0ce81b101a2248cb8c8e490f2e3e6c7b188091f41034607b8ac516f62624a1b852701a21e7c7c084b51f1506c6195849d0e762134293876b188e06c4582512d8842085c49581771f27014c0a182eb005a25b2495c15502ae24acb794e21896a3e320d8c20b036252541de4d9984be3662355c94d2b010f0639783c08c1f0b4c710436184c2097c7c940ab81561aac30783608aef12842bb5017a49a405c19a9262a25312ac17b51278a26116a0bfc5b302fd445e110807700614446b0589350a9d442639d93e32e413eb632691de9af33eb46bc4ee78e065992223c4470a9900ee01d8db893131e7c7c1495fa58e262201dc7a921b600eca868ee68a37094c876412b825602b428d895e9beb37d45125107a38e41740d48ffaa1ef43dcbc3492b92560cf2882c6c92bdd43fe8a1920322e649ac92c860112c526264c481349d3f08aca308e9ea1f71d7439a4e39a4b649c49bf90968f6700b41b387b31c7143de129910494ef1a7c53b50f383f604bc49c50e78a5a2e6a4e5c52513963a02767d4491d9d363e6c78418a1c317bcbcb4a758caa280a535ca75046629aa80ad139012e4052358c6370d612a467809392890303ec24045939522164c63d50dd8292)) (q (ReplayFast.packedGroup 6 0x4a3425d919281cb18fc072420186de2b72025c04b00ff0ebc1d480c28097354c02582b9082a16dc0a689f3046207f4100840f00f236bc063940e8097012c146800d0166004403f817f05ea011c6f1817126de3762025c091009627cc118876704021d541d486570a81012e048875d082628ec177828d00951d761778f128187024415d404b87520ebc15d948b005a1d743b1804f0186050c006804b003e031c05297b9287e3a044f9896b0a9a329c1298e54809700b4025901c818700b4061808d076d1c7e38f918f23121c6c8c649a98122053479649a79d5238e24d2c0911a490e3e1a480c4837b083c048814d011e02340b581bd0399073e1078091029a27fca7990312709062e1078091029a073c0e993850142062c024901c818b02440a6820f02f205ec047823527a6083c0bc817b071e1bac61c8d0301220534047823503f60e4c06182871352186c6c380c5255126260a690af16f50e3e1c786e113120e644bd498981220534107838f0dc205e40bd808f018608d21c7cdc31312083c68193f9134e02440a689a5041e02340478d31147a0e3c4d4c091057609e415649a781220534047808d0f96083c0b595cd03fd264607982ba93130d2466840c58122053406284531d4525e61198bfa92970a241b4490984c2359a2e5c2a10b95238e75b90ac9093095ca9e47ef8c024bfc98a47ed8c9a46623f2c03f1bd11eae0cb93988f4f093c2c78ed0888f10fc223479dabb628223ccc2d10d5d1e4e004805704e60a4499d47538eae1d3c1f1831c8ccf09548874643a93e311a108c2111616527c69d46258eea0cccb1d44338d1e1e6421945e9812229220e4c02d0d1e17a207fc0ff039108461088ae115d908461ba87e4837f4e3461c8a22810732c4623833316f501762d68d60806f00dc8bd81bf218a095c2e0805d1eca36448be87db25624c0202ed17d00ba00dc8bd803f1fd6010c827804722d6024472281b708aa45bc95a841122d9017601b917b037e431412b85c10b4e590c01b917b0c9a45f201bc037042245b201bc1bf218a190c7b2805d04aa00e4312916b0b6e00dc04187a70f2620fc3ed964122de49f48be94c91fd500de312916b0b6e00dc3218f6501f63fac1629177037e431412a803922fa16b4144828d045644548b087dd0c021c8498586208c4b190c3ce8f64842306fc86286431eca0954207946322d500de827803704223d9420a916b099a45d2108c1bf218a095402e87530cce06fc862805d04aa413c312916f0f5645dc22c82111fd51eae8278037099245d2312c1bf218a095422a86248ccf00dc827866722de1e748b585b72586005c00c9175099212dc8bb839f22e11e760df97f12189199e0df90c500ba09543338753a2d616cc7474667837e431402e8255209e103c8b6964113c62122108c0fb042118962298feb22fa45dc07d89b0806f00dc3128f650cce103c8b54667837e25e48624625882600da108c0430f56269a01bcd4922d608448b684151eca06fc8628063209e00dc3c987db0c4a16b48be4625a972413a108c1bf218a095420a8f64837f1d4c312917b04220acc158917d0cce3d940df8feb051a45842d688d322d616dc779840f29c21e6497291772f5a1c8468b4753a2fa199c7b280390b5a378a333c62522f6190e8be8415035e45aa0dfc625037e45ea312d17d0c4a3d94108829d222a0a446c887d92582098c2d3860104e600243674625a2fa084414e9115052218941ce8d811fd51896108829d052205c488a839d1fd6162e14682f8873b4c6c96088bd08510846108917b29b645b41ce8f65288e54b42eb8a248907169c4c894b8873b169c1c5c2632b0908461088feb0ba2092c1468e02842351247b281bfa2fa16b41089443037e015c8ac825f0c8508468be8291053a4e3c88a41bf812245f42d68211037e0efc14382bb222a1924b129314837f02cc14794db22da510c0108015012245f41108213057619240df8e5d01f6120c8b742138ba20cfc1254211a886008400a94db0ba2092c1108099012e45bc88a82871cba06fc0fbc33f057506fe3298f9e837303ec0df418f8b562b4a0a0c6010bfe4502072c70128bd032e06580e50b720702072c0e5019616e41ce802d093a074c78081c325860a3c00b804d1c8205043a9839d042207dc0e9872d051e063c24e808b005a151c0dc88f1126106e61a996b8831f19ac2b1838b05425ae20a0c5b90fce11dc2c596b90cd60e2a072c0cb0b72022c1ce802d2816014c06a85492dc65224947929505d20e2c230828f0c2202bcac0829d01ca10440a08d2f2c5d0506a0585491352199cb70948a81cb11e42ed962f0cce4f02065c39d0e764cac0a0940f0b0a014c065828f2e66022c47881b903f6080494b838b024203940c741b9873a1cec9958141281e160c065828f1c825ccc04587e70372059c6a6841e83731cec0dc929121f505061ce973301964cac1478f010e76390404585470fce23c4070c0911261032e1ce873b038a4cac065808b1ab2151cb99932d038216149978931013711cc3f384112895022e0a4839d01c2033c0a080c3005a022c37089be81170e7404d808b01c2032c0a095cd0b6a00b4186969327ba1ef44c780cf073a00b410981cf011a1f2a109c0cb03da084c2a0c2890f3905061ce809b01c2032c067873b038a00b406182350f32) (q (ReplayFast.packedGroup 6 0x7bcab58d2480bb02442a0400d801a364c03f805d13e5003603f807b001a56ca1d5c5ad13c5003603f80fb00fe01ec9a18cc5002207f43b387550ec6195c20785f5001a13dc301407f80221d9c3aa807f081e1044ada407f802201fc6938d2880ff1d9c00883ab0eaa0ebc69795811a6a105432b807e9a6b27cc6a08d45084e3572697cd2f03fa07bc789817705d60a3a697c0111a4f1054692cd5300fd33163aa93c2873f114c1cf47e58d821f92008d57d00213086300818e983711e46d643e38e521cb41f1493b927640aa5eec93908e92f5e1d2869f2bcd2f5638d8cb68af315e42f04b179f0a114c7bf4ae3a41649dc38e927486e32c5c1b88ae29617153c23044bd8afe1f221c5d2310e3a48ca187c38b061e135425e925e95c3082c7094a0f9416283c52084d324d9255e38e85a912ad2a7e54f8e3114b51ee60b992ce86c7064c1b147af81f600d43d787b9010357ac0404add8e3a16a4300953f117a26f69608807137902261a78088937b19744de448d879a1232569c4531cbd242e23485ff12150c6e18d8a2a95231fec40892dc94eb18ac14d4a6b805a4384bb04a538b1e596c127466580be1992521c6c119690e7e71292c3002e00641cf4a338b5a08ba504c005045d166e04881b68077056c2bd803a87eb0e042cd402980520fd2251c59509451eae01687aa8b97182c2e5487b8a5621ea3a3c3ab14650ad63b182b48047008c50441b7809606da2e2c06f0e8d0dfe1bf85c48327064c6f946b18bd61ac251dc1291cd9288e1e790c0928f0ebc748484786da248200ec223003912b60b78d26844b089442343ad875a12b23a4c0490e9113c62eb84f0814f088c05343f9805a0fe22cdc02d13c10fd600f83f48947166c251403b8076251a504c01517ad281eb848f2a8973009425c4a019a9652f421b8dab0be227624efc19b0e1e5b72453c135087637923a5c3a50eda1a7c3a5444f914e1b32224c44f1f7e11224d8c4bb1e6926be6da975692c341f48348ff9034e416a0e6c20f0399225614491448f031e044b045518aa2325a441c8830eee1dc465b488398921dbc62647d594a62b7a3aec2b717dd0e2e1878fb086834e3461c8612854f0cec17b41618eba058415389b11e7a103c843805f135e1b3a0b0c2a713623cf41c582a71362058218ec03904561ea43ec847d1d350a9e1538fc721460d0479e84110122421c85286e5211211541ee8289063a411239bc455112a526496146ed926222549a3431d8b4e1b94844864d063a4c5445f885d08ce0a3460d89308dcb1934234931f10ba22fa153d0a306823cf4852864d0b4e104484382a721350d061a090a48ccb026401a80fb008a58da12cc737274609621a0d0a306823f1c2e0c2631b2215d63ed92b111050d061a085c1214515be03d817a8683428c14490a5208a180413189c0863b0d04852831d1e7a0ae4324856f208a15d47e38035135e08ac3f087dd0f6e4c2ca7780fb033e187c38982b7050e290c839457593be15be852860106820c7479e864913810d0618e8f3d06820e2e12f906086830d04851831d02c33cf40b0825520750d0618e82631e790c7604689b12146169c3248341210e0c74852909b07163f1c153c2a710ba28021c5c341210e26c415990a521460a2482286012b76098412b906120760cec12443418822420ca3189b12146095c49f903a863b26c41f7841682c30584159856e82c342942e8824b062e00dca21801f0cca41cc18e838b068205841a78585050a411218ec5d104960c5c01b82fd2886008418e822113623cf46e986530caa130401c85ad045e1f643f08807107615d49b79093210616dc784466593623cf414682871f8e1994822456f9ba60a9414e904507160d343768037069e41cc852829113623cf4146938f1f8d0e2e8528a072886007c0b083410b0a0a148228a090dca3f1a1a0c161135e26c479e944300ae536c84385d1049617dc1a082bb01ee1e7c4d88f3d07163f1c3ea856f208a56048444161935e26c479e85d104960c5ca21805729b6421c1108a230eb228ec2fb8161057603dc3cf838b28720dac1438f989477421c2db89b128463cf2511c9b11e7a536c8438dd3144616dca114a238ba208842fb8c9506a928264d893911e79281e14e9045052226c479e8039214a26bc300822f26ca09c2376c31725f2550c01086ed0dc619549ee47d59362199479e42a994ea39f2153c03f08d2422423383cd07de374c2ee85bf28f21934424841f04c2006c81d8091009a41840358a01256205cc0b585e10d8e1af415394e5117a4b043ea82a9208a4c6caa486f91af50aa603581730c8e0aa414e86111f46281a153cdd30bf2180469f82a72089280601f87db045d217642e847e8adf17fc2b78f3d1362428c24794e48adf00fc07d856e871726bc01c8289208a08bc85289af0716428c3f087dd26161edc3ec92c504aa40ec6e9826926d63f1c98a86490dca39f4ae2908893c7097c36749638b6e4b92372c6e51de61d72372c5d11cc208844a886e30be61a9c8228dd3054a1b942319093006e42944d7860112c60a3483948838b4e1934957888293bf0a2482249b1882a1d76abe90828b83193485243fb8b823eaa039c23113e63834037807313d90116962883f00be11a402283fa897f34d489143a9875241348e543a9875246dc25f91968753) (ReplayFast.packedGroup 6 0x80e006820283ff00340ff456f854a5dda295c2b328911436bc9854e89a7153c22b8e808533134c14c4285801a1d9414245099c122fba270c00d13ae5b7a0f8c4c703e11346104820b092f024454444958d1a1a4c09a446b801a1d9469843cf801a083c4e6430b9c4e3f5a165c091029a38520a7c4cb099a0582086c65b2b462572066c7cb022d02e610780648013043483780cd20c600240a79067017217442db8415081e419423480f105961164836830b2ff25eb49ee430b805a32f49c2818b13262c4c2958cce8597043483780cd20c600240a780b920e2419c20a8f3101e2103c83284690b5a02445ba828904be40fc8288df10c463ed49628931117a376a0a7c10d20de033483180090b6e49f205cc10d20de0334831800920e216b481684151e6236c42079065051240fc300831d13810026086906f019a418c7de8009082a3cc2004d071281a01ec838803f019a418c086906f0b6e16b43ec87e1100e1edc07d957f10d64dac05c9067001240fc3cf8db10ade174414e93c1273a560432c82fd062e0d341659046821b053c7988d910bba053c51f90710c9a16b43ee87db26164ac498a93030bc604320a7c0cd20c641c418583cf08a611648338fbd263e22f49628411029e57a21e7c3cf019a418c208906520e21934185953d26063ef445c845510c61f1c83343cf801a41b4066906320d61044838864d009a1774048802d04c2095c828902d00d63c64a1b818b079e058423583450a5206644ea82a30b8a5ddc15d85991a8d11ae006880911e22cb46788d050a5613ec6868d150e061b621e7c6790e36131c39d8cf486170334831841120d641c432680cd20c601342d690650b7e0c2c2f086c106274aa40b0430ba0e219342d688b526160c2c98a903e86170334831804d0616095c816829d1b42511a185d0712a7a0a247de42db8c9a274a14dc02d026a0a1438482da853313440b040cd835e41c2064c5b70192033496141538b6e4b0a0a7c46920c904368169065085a40fa05ac2a528850186a1f801180220abc0304011816a0184bc9942f287a00445908b1f15e22c8c3b6847d041a2c34a1b93c31c3a11dc293874d1636108c08683bd06662b2a086cb23105a208ca19944f03025d6c5724011816a0184048814d2f26086ca17943d041200446338cf919f628643bb847d198650dc9e197b529c2387423b80f30c8a149c229874f0e9a339c1f78cef08461a740c3810d105220b4415882311961434a2787450df61bdc61682770e8e3b1484782311722023c2ef898f0ca2228c2cf88b2821b319c3bb83bd283a0cac197836d18225a9c5ff4011802204349c38c62821b004405a847d270e313c05a8011270e4f0c3a7810d0a5a1bcc0c38061043650bca1e8477084650d444988890fa223b4bda8c5d029e304413b8d751b4d053e3b7820903be06cc39381310c9624bc0a9410d802202d4086847d029e38749c38c5e802302d4104806101220534bc9821b00da20a4416882510f2204c3e78011021a11f40a794e11c3a11dc32283ef18be33b421c94372f6a43641d083750a4e337c0ef869d1b5e24bc5fc832f02a20c4c3d284eb0cc60c2c08d818510d9053e08a8cba821b04546754011904e232441688230f9e2094bc9809100da061c379852d286630fc211847719ee1db40088c63197e0e841ba849308d65364452869b130d0046243852d041211f462793c306ea266c3a7854328d2077c01e811127120f64008814f197102d6a17943d0122292c55a8115155a4d645458ec3016a024455a810d1495045629b9436821b02441e740b58a5a1bcc0c3820b105a1f3c411899b036a50cc285811109290186a17943d012202d45258ab51562249453687550c56038c9ac943715163b0c2938537270e2ab4416882507b2150c3e787fb13360a6414d803d021a018424b40b5af2650bca1e806d26b250dc9e185270a6e1dac08a80b516422c7c5788ad716462c6c23e820d0c561bcc586811316321a7456588a50666355205ac11527861d3c3b5979300da082405a8c6719f22f2c67d8cef08fa1384a0e83bd18220cbc6ba8bfe89c3330c0898ce70d3a061c31580db041220b4412882303ce1fec45293730dfa1fdc2848b9109c2177c31240b5841204549e1874d0e9e1dacbc9806d016a33ac62f8bc519da11f49c380db0c5632ec41488250226204c3fd8cdf26e61a74134952b185235d45fc832f02a20c4c3d282bd2d4502d61048115030e02d463183750a864e1ca34882d10460cd4a19411587420e9c5d940b588fa1bcc10493c30e9e1dacbc9806d016a2f245df8bb302260dd49c39469178620943258936816b1bcc0c3820901b618ac05a8c1106ea35d46278be10226156c62e40b581b6061c104811519823194089941d0a8651a44e783d919ca20b405a810d029e208c0089432822b18ac06d86f3030e082410d81150f9a20940d993870262313c089892f18ba054e2ad8be0822b18ac06d86f30ff622243d288a526e623a4a19850b0d3a1a7c6f88061022a213c0a94755a85e02445528ab51c3a2ab4379875502262aaa3aac091156229b431583a7285e2ad4bc98ab30eda50f4525806d0d3a22944129359079f4e1c54543af874e3bb20fec05103df024406b40999442445a03fc6c302c1012e38d8dfc80230f3c04c8850801b0034025801103fa)))) (q (q (ReplayFast.packedGroup 6 0x2c02485c90b127724ec576490b9216229249dd359160922964528b0881ef024452480f715fe044c582490b86662b22452d793160903de23380f7114a203ea1f8b048cfb07a44a04571992e3f64658410d9e96013449d92a9021a06de6af89e2821b04347a5804d12764aa437581b711724b0c5aa857104a6098445b890b073e326c25a90f88ae33d2c49d804d25862d54954867d13e504362d88f4b009a24ec954841113ae27b4bc882570cfa203c8d2854511720f342e38289051a44846c286010ae24554271810d2371275e362978e901f3d2c026893b255210449618b550d8a19f44eb94f913da4694407839f2bea46e24f9c6790dd624ec64d41b78cf23d2c082828d036e0bea4f6d0d51e960134bc892a913ae19f43758c9a92773d2c208845908a622e449d8545101e435486590cd091f123c98f493b916e242e1298261066a43d2407c257234a109c8d7467d93c616c47a5801b0996131c25a84cf0dd6146c56f893b0a8a0134208880f21aa46e48d28123073e171c0318bdd235e242c21384690cfa22e422c8c8e901f3d2c265851b098e2b7c02684110a8a133c49d84b500361b0412b90cf2196048c1cf90cd17ba11a4647880f08b222e24f1d789239d03f638d84c701f9275e12b8ad493ab0a1c76249d38546049246bc76511a315ec1474867843205646b14507aff217dc20f449b8b62196c430850711a2235c43387e31412126a4e6c5291af10d061a483410b2126c615c814d145d0f2e1e583cd242d269e3ef857d25f9264601c97028c634a6c2a744ef949e2ae455e44478eca06721e8c21b12d10ebe6ff961483930f443b040c1818205ec4fc8631039252243ab85b5005a1ef4a1f808f011a00c40458281088e184a0e4c631075d0306060839727a237047048c0281830724318802d0b6a1a341d794890f7a17341748f270d6e056c01684ef1e1e01d4785956f018236ba277c757082602340b695dd1b5e387c64484ee875f1dec01685ef04050c8e15c814d06450d4e95480192b5d00ae148802b06a501b603683ae8e9701b43a5498f80da2f5a227c06d089d261e036939a92e301b4b4c41e780da079a3d2c06d0f4922b603688ac915701b445548a980da22a24b3c04d255109b64e4826c926f4fe466446ef8dde093a14cca411416283c14c9094925b16d42b181349103041466e480f9dba57a23b6c39305750b2e0db80cf05951896048814d076f023c04683b7137d151e14e958083c300247e690b0839f083431241178732045a0e5c015003e38fa0ddc20f012205349e98952822f083c0a481cb0dfa353c0c5808f039e0b2c1958117041e052437e81cb011e02440a682350eda02cca1f943d01b201ec9de876b0f7e264462041178292072c04881e11a9e50fc1c7943d0376045c24b41bb8826220454d4117812250f454d8091287a05240e5820f0dfa073c0a6808f011a00c40858547033e045c2089729101e0a240c98a7e822f0244a1e943f02920e3c0c581e1041e1bf40e793bd0e9e06ec20b811725ce4d3454f89a69103151c20a898b277a15cc3a78d38901f00243e3c043101d19ee048814d01de09e433d418d93fe06340e746fd87324f4a0a3c091029a051c0b383ce8cf708d40ff45598292072e27f8157270a083c1cc89a9039515260248b36893b1274a1f8bc6893b1274061450b8736596c6ab892d1ae912769ac8bc686ff214438b4189806212844dc41098dc216dc20786790bba50bc1bf85270a921cc429e84530e521cb4016853f0f8e348c346867b026a3794101869704d20ae419582b7056609fc0848b2f16562c4c56c8af715ce15641d386330eea1bf4227410990e212740848701177231cc60b8c5528fa062437e87ff1006237c41186d10a164f8424395dc8e031dd44408ae0821321c40848c3718fa1fec1b78966893b33cc5578cbd178e31845e08df90c661dd45b0437f8b6e103c1f48415285e0bb4a44802d08c21b8440482ef051e02bc39f849d0d1a0aa409a85eb06fe0244a259385057642a424587010c06306c78e85930d2230d4a7180fb06de35c426480088e03087449b437f855e5b3c1bf8700926f0244a258c1a8e5716b4a14822a8e031c04395948492132424187908d02c124961168e9e921f4de40b089b11e7124261878fb102c212ec84548b99166243a28dcd671212146a45bc25304c2442a459c25304c23f52452ca4915fe11f4583403b9f72095c7e2400d801a00ea18dc00d0635228e00689d490db003476847a7801a1e9a0dec00d03790aa600682a890d700344eb4851801a25c2277c00d09dd1d9600687648f7b00343de4635801a18d20dfc00d037d213e00690b882030034080482b801a388a406c00d116d1fde0068e068f97003479b47c7801a2ff23b6c00d13d9029e00680a68ecf00346e44763801a3ba23adc00d1e2d1d560068ed8824b00340924747801a39f23a2c00d142d1c9e0068a02895b00342564709801a35b2381c00d1a011bee0068d308def003451546ef801a2032038c00d00e1191e00686468db700343ad46d9801a1bba349c00d0db515ee006857a8acb00342b24563801a158a331c00d1bed157e006855e8a7f003429f44c1801a13021bdc00d06f5118e0068462885f003421743f1801a0fc21aac00d06a90c560068314858f00341634205801a081208ec00d0239) (q (ReplayFast.packedGroup 6 0x4b6ca708daf0576245c56d40059b0a16e44ec94d312d60014b7c8d591c151e5602684150822182c95485b9011a02440168f190ade294c34a8391285e23c415d829d29c2032c147845508b2031ca448ee70f2336bc9a680090e1702446d693a90d21182e046802d05f60bfe6d7816d02ce235a002c01521be479c902920722be182c981947905fe15f445880051b3d182630490068d5710dc731460ba3ce4814add92068c1347fc8fe91e5091e47ba2cbcfed082a40041478e831aca3f3a2a4c3130dd5141e00b854881fb05ec016897b009226fa04ec25f1b6a0cac6d98db9013a16dc1958f06813b141c791809d08a60fcc7c4409d81fa16dc195840f013a17442e2802d08c20a3c2cb93c1272627144c5459788c20a3c14e8e5c8a0f03f42db85d1065600b402884552ade3e0c7bf80f11f0a0a24063840f1efa141c3ca809d08d232f417984b129163e0207ecf8b01fa01e479140fd9f1216c4a0687df0fba22bc98580fd1f0a114c1f9c3351efd03f607e8f8283a7074c78e80f6813b02741748009008617442da802d0cd604d42fc8f8907e6192430643f38b5a010c2da802d0cd604d477082c71f061c2c11796d70fc2289c7c0409d85d2002402185d10b6a00b433581350ebe093430580b50c123e241208f5300ae27ec7bf85ad0956027411795fb1f010d3e01694d7079d0b66046808f032d088e4388af68373221c14e8da6812f22749fb4015802a06e48df4015802a3dc477f84152382025c1469187051244748e187211ad622f446388c325821f8c45782230006010c95e827501020a441a7915102420ba48e288611d5646d486886751d724e92111c097051244748e18d6b118e1f8c51941b99dfe025c3c892e4812f024435582d90c92025c8e185ad1fee00fc1f982d9056619240dc91c304463fdc01f80151ee21e4403594472a5a163466a8597121a33fc8d543f3a3824344bc88eac85b3025c0dc8ff7007e00547b887910d560b64bc883f308223d3216cc287044601ac14e82bb288e54b42c6821902b233541e382d905091aae00a8f71009a3bfa1f9d1c1238651e48d041b9812e470488e8ff7007e470c05dc64d1759025e00a8f71012e10548ca409787b63bfa00aceff012e470403d8014812f470c2ee807b08421e442e08d911fee1f74985931f017500d601a85a1037100567b88039002a0a341449187223a470c04b91c525c21c743ee930b1ad5025e00a91c30b5a0a2488e828d230e3dc401c956f237e1c84022cd6b2a66231a00acf71002a103c3c88ff7012203ec0a691c30bce3bd42e893dd1d7617144e283f3066a025c8d5911d25920a74143962f08a61aaa00ac0151fee470c2d6840f234219247b887910512447402280bba4fa46aa022d31d013a011445e4015a38600548d58f71006a192407d85ad0231005615c8f710f2203ec2fa80bb14b63bd44c0801502a502ee8e18f7101f600d43248453237e02ec8c385ad050e36dc88e48438b5a466a415d57d2232466c9b38fee901f104c0bd47b78eea1dc468d4763808656c404246c78a3a3ac41ee431985f60be4092831905b915d60218e348a3f1d443f343638aea5322064ca5720061b1a03cc0c9029a103c2db927d00f2534c1448a3880f3014420a814d0b6e556c063836303824b94a1b828d042e49f403c85f50bda3be41a482bb1b5e4e0448e805713265d6c29496bf23123e14a89920e86c70d1478f4079829a01442db955b018e08d414481c125ca50dc146821724fa105420787b712a62cdc0a18daf05c20cec1b187630a3e07d4407898500f1147e786851e8ec714a4254884312d61d8cb5f94ac86c70d8c4af47b7851216dc0e0955b25ca50dc146821724fa053420a840f00a207a40f6880f0bd6194c32a82b307f2264c29487b7130220ac02b833b10ba46fc7d2951324d92176b5f896b1f0a097c8c447b78f6e5afca56896a908749ac93685a921fd203e2db8ef32d2615023dbce170a52264c5188a048f2b28e439f4507a5ca5eb4283472da9c239da395c161029e1e5216bc2d705f114c629885028df309ec15d46c794ca2a541968a7a828f117c07b40b9828e02e2040c72b20a60204189c41502f5020682e80811f761cac82986c70e56414c82e905f0c9a02047dd83131e5e0a2401c8bad20791b1e22a84590d8d0206396905d01023cbc82f872b20a6104482a86f90626114c37290568e5b0204797872b082a414a040d05f01f600d4a0687e10f5a1edc040472b835e417a37cd05f20b61be479785c11f760a24146903d20a200e413186010e421caa37cd05f0bba193418984110d8e415422a86f91f7615bca1b81370e5a1a14214880e8e5b416c82f905112c21c8459688f116611be67dd884920551b1e82d905f20ae116c23085ff0dca415420886c71e5e00e4131872a8d8f1c8414690508d7b5a2c66b4313a0ba104482a905f0dca415c82a809120b2210c7dd905d0b7e0f3432685a106260a1c81e84290fde212445e88bf25824ac442e931b2a92178437c86bd0d8e35ea189c04d0e5a0c4a421c28d05963372407c28720791cb633c82fa8a6714cc42146318c621552394c6d70e4e24b22f4c2b107b9179e07d85ad0bcd08ee394872d040503de40780f7160622944a088a50d722b2471b8b07121603dc581869d1436239c417893b121608ec2f4494189f6) (ReplayFast.packedGroup 6 0x24a619d840a922b045c45880d5188d0e3e1c789078bea09aa458c3990319229e7e582571fd106360a4818c90a7106403c841e909f0a8ca6d4393940e24a20e5c28705f5070e01389ac83170e640c541bb812205340e54177868a0524107839301fb4f4c07e40cf8292083c0bb81bb019e070a15ac43908bd02fea7c80bf0029076e15a81da8a17142c6ba44e18c7226c21c7c149071d058e0b18f0a820b0414270431b83e60c6a187c131061d1f562c187d48053005c01444a38d5a128a386c70d11611ede3bb87b69077011c4c845cb8ca6172a011c0210045182615c86088feb02440a6425d84ba442239bce29114d169602887368aef16947164195832a15da3b3c9071be91b5636a90ba83b7076c3b3479d805a1e722a2c8b70a891ef62da87bc83bf08240ef411f82b2047a3f6c02d12bd1f562c790a88f17024442741a5834a4242190c2cd06411db641d885307c248849cf8df122751d76040826104a640da28ec51d0a51093e110858f0eba093a3b0c26128f61e2a3aec5950cd633523a4ca530d291d0643682f88d6708646a6817c89272e8c9ac8ba3022e1acc5d1949f09251acea1f8ba28c430fe42f2c2d92701142e359850a89272e8c5d38bab16e22b441ba809114ca4e1c416882716fe1f3c41188c9286e17942938b8f173e30fc4cd84c30925179670e847d171116f6a1f85bd081e104449f8f4b16f516f615c810d0b6e105478341fb9e1e4e4a086c41f16f610441a0810d13b2534c2b8834113b200540fd856f0cae1e2404141fb802a0d04994875c821b24c420894e105760134046810d0ade511c078824908f2175c054826d10cd0436208804d029a0d0408681fb0a7613cc2b88914821b538415d83950432053423c84750df61d4422183c70eda04343ea452ba81605ea1a0c5bd0a56502c2dc834102f516f6295940b062514ae2a4805302a61baa10ec21d01ed0d06208886881470414b6f80a300921384050809f0abe4aa4aaf40a3aafa028a13ac015099a0202051c28d020a3834b6f8093013e02842af82751cb23374270919b2462028c89c921f068242048ef87f522d219d4aaf852b05ba16f41398291016e56ba2ded2c10fb21e2c91b841325b256ba295d60b19190d0684080430e8248a471d81110f8226ec960825304c209cc87792370522510a13ac10519ba1384b6f834101465d3c04f80a10abe020402182752afa1fb43064275820a1384b6f809f0142157c1a08081008616b4051809319ba104c07b957d04ea08ba1a0c1052dbe027c050855f0146024c2708cdd1c1a39640a680f70682104c3a484130b5a0414abe82750ec208bc1298043205e174444e93c70a5624c213ad2b90fb21f7496092c5261618842f2827506e60a342de45e5a262570c89945bda24a4754ae291d2868303dc2d681052dbe027c050855f0146138466e814d2afa4ae41a08043045e18343ec87dd25824c2c3269137243a0a34ae991dc868355f483f907b04c21b245bf85e50dd616f41a049299f1e38847cb47558eaa0a3a48bc185139d242e2f58dc491cf19bc26048d79dca0052461d09524da38bc91646df8dbe2ebc84084cf247522c613f8364914b194c4964861ad7a05345ee470b927200c438587e690bf21446d7485d808602023d3c0432d911e5634b89d90bba1c023c8d4432e4e195a39fd5150e1702b40ff465f873610ca305d75b04ee3b4a04cd64501321cfa083c117020d182631d86392ce912663b8885f0931168ea1e92c287c7536c2ea8478845b4b24af984710cc5070618b879081cb07b494340cd9cc611d4334866b067900160028011869210440488415009a00b4066935902e21ee40b58173011a50dc08b943f0e9e0aeca6987950062004422c880c80235384a1f8117286e527c147865f053a0a7c33186930aa607043048009096e0042066c22d0b4610440488415005a03344b595dd29a605c41a2874f0eae1d7c17c85b92ab223c415d80e50e71033604685a3082a0134016817102e60be42dc80cd07c6182c6ee856f11e2351a305c17105f205ac0168ab70f2a556401882150a52153c74c43e38b4602440b882f900120d141168411082a00b415d94e107c61a44a7184fb09923a64072846b998e180c23e8d0481cb16e4aee94d3073e55640728daa87c70244026834502e20aec01681730b460be406692a9001210446ee8f1914a60a741518d470e8a11ac147422d8b460cec2088415009a00b4116977900d637740b8856f0492160c2c793e700120be4a7082a302e61a543a280cd11e20f8c385422d882a10448f392050b4e05c40048043045a1f6c9588e9d2b79168e19d8415009a00b417082e30012023430581e10f4e47e490292090222168caa087912ef11e9e20a8411009a0cec046860b2bba25ac01682e305c207843c88dcb2ede33cc67086c109be47f23cac64710d60a3a3c8c08d02e6092415188a305b21e9a305c02d12b604b4323803088d7104420a845508b2356440484730e150706bbc96f8800b02342088091082a0134016860b0b724aa4002868b18724e342cc885b027a5e4c15d94e108d606fc14e874f051e115422c80c7038259943c8446b9b0a002a002c04d082a104430592a90b720234048802d0f2a00149ac93c3293e50fc10d82bb0ea22b6c06889291072059c23540059b0a16e401680050016))) (q (ReplayFast.packedGroup 6 0x3d442ba872101120204109c2e91eb504a6abe8f6881af16cc4214073873604a403985b701ae0ac406982130b0e088417a843105f60b3c153825c85630a3c2a3845e84bb013c88b84188427007c06387d6825317442e2873b01ae022c311954305f201cc29e816f03fe0474223828f018e0972039c12905ea01cc157821280e704a417a82f90e76035c2c2809100e60a743c5828e80e714ec00f8073290904a606b9543072a035caa185870862193c04880d70b0a04a44c8828f05665ad478a4129ae6616dc04594531c1a1e6ca2182b301d627a49b0893081af0e242e887150e0a1cec3bf82892a0e07a41b28129251616dc0458ecf0562035c06987ab222e01ac20c40d78442383406b95e30a0d1c5638283890e691a8619c87408c9f0e6cb98400d843600322ebcc952719170e678859b80c20e122cbd18905760a1c1468291223e47249b38ff8863f4f5c32742a780d636bc2e893f900d63774205831f054d14ee15d94432e4e23c2285c2bb077e0a3a27fc29907090fee80d83fb1fa511ae27d846a89f319544524427af261a421f1c2771d890ee60fa81e9023a04a417c43b382b613fa1c2cc97070a4d64621438581222a6c4f283b1041a0e1464d89dd1c26209440c8c97287e045c10d8c99057603dc23e8c870c8a03cca4f9437020e11dc3ea8c9d0a2e11040fb92f104d209dca368c1c870f0acc24e4385af26325a05cc08d011e02e21a5c3490cbd09263258715115908e610d951683ef0a8c4b486ee825f0554097406f849201bc1f14183818e118209fc7f5121503f60a4820f01f903ae0fb80eb027e4d6404881172786166c082875119a2150209fc0490122174408b821b113a2032075c1f726b2024415d813f04f203ac10d93c30e9e1d4415693f929aa264209fc18303ee4d6404882bb029a04fc03582a3011e086c37d413f83ee04fc11c811701ed04fe20981f726b2024415d94e11342113496482ad027e0c3211cc19f030607dc9ac80910576104c20a823906960e1414385972302460c8c68427218d0e16148882a86974d64bc989430a110c8613b8381051d08e61b694930421060e20981f726b2024415d94e1029a105403d85dd065605c40b587b92f26045c047808d043650dc3b5874d0ea20c340188527089a042c0a384d1055631044cc82310c1608442688c412afa060c14391d523be0cd480041839cca0cac14782df01d205fc5118999077a20b43e7957d045e383c3ec87e1100e1db40c1878f00c608e48b1957120e9060e0c1901507ca170c0d941f7812224c420994e12892023c5bd832101222dec0fb8bed1262104ca708bbd0466053403d85dd04ce1fa440895030696327caee815b0a76507a1a5c0911262104ca7089a501222dec0fb8bed1262104ca708bbd19622a4465741f7812224c420994e1070a07dca70944906964b642b88014870b2dec04884151262104ca708ecf011e0c8649894e10656053415d832117da05647938867076604847cf432186620f2465841d788aa11ca009c013159e045c5d040139742004c5af89ed172e27cc249869d171a13ec0cf93592e2e0c841958b5102b20e145ce81d702624f1a1c2c9f326b2124c5b7801316be02445318b8d09f22ea429786a1070e23da190c9f309264d645b78775033e004cb8b8b5f13da2e5c34e8b8d09f602445318209077223644168ba9104613e43fc8b9c80272e841c28ba913da2e5c4f984930d3a2e3427d821b26b22dbc46c837506562d4468f81591aea0c845ce87570bae066c009438597421df41c88b6f070a1c144f68b9713e6124c34e8b8d09f6024453182090a162d4477186790e6927cebc98ba093db2e84bc984930122298c1048ba126b22dbc4f68ba9171a14bc34089f3173a04545be49f386ea1dc437986e717e22c524f6d49f174104de0a48136818b052406249e399e60ccc5c549dd96ee0ccc64d42ff811a0bfa4edc38113b925de4a194d289ff052427f446b812211aa4aecb27165d17ee4ed85fa8e2f023c0468091029a08d438b8178908356bc89441bfa7f206fa08fc11f2a591cae37a93291e4e1a5c15e96e7115507060c286f5130d069e39f845e802325748e8817124e6004420a923b034e1cac8878977006d00464ae91d102e20584939808f011a05cc048814d24f6210491d81a7221e00440e0886b006e00c4087802f096e13249339279085e4b942c185c4908349ec4ae91d102e249cc048814d0e562ebc01b88410382443a4aec32b12ba49ec05f86eb13af0984249495d882a55f491d41a782d605c40b9808d02c2069c91d86df1082275c93d484184ae25ca0d3d2730122104420a924b24f626c412b81a70fb252e20d3c83f254e36ec425964112ba568423384dd24ae499c148812b108207fa008c17102c2275c4d8927b01220534813927313c6104492581c1006e043c0b88161007e08bc01787c70fb2132425b81a7258a004493c9267050e0e7c8a68e0124ad278e939923b082e1cac9a4803693af105491d81710dbe35224e7c0bf13771bac24949b18b5a5c8a4d6c3e909465b824cdc19d00e11dfe32a872f0efe02444c8c98d05752616130825f1e5100be2d3802e86170c2c71e47618b7e169c3b043d1a7023c3c1e8497ba70e5944a1a495f8292338a468c27911a125069c495dd081e276249dc091029a08d40468067079d) (q (ReplayFast.packedGroup 6 0x22bc985835520ee143c40b8747209219741e58c2f0e3a1a0c27d841301290f2e1df817302d60aec39f89d508a10d5607584230bfe2304602828d08bd024e28795971cf21d1c4c58027134a0d54322845080c71b7c3e48299099e010c73483fd0956104c8b383cb242e043c32e80630a761f64403878f091a579404985f90c0217fc1a6913524365604287951a87fb0ff4209921687fb171c03184dd0a760ff43ec453ba8221b7a295cf8f2e76378228fc1af0dbd135e0a784d68a1b094c7a744f98d0253aa164c5550591136e2fd838486b31324263816086232b341888b6c82031c44080835905f10ea65fd8cbd1aee2e2a164c5511e910b166cc83a8838b048c6c193a48237046c164400d88b20b140e285830aaa02440e2867314ce383404f93c3001a147c206447f80d601dc20f444788a60e121ebce852d7d0f269ce8eb90d5e4e921dbc5b90e910eae096884086bf02442854317862e0f0c1e2835e87130c5ca964315aa5a024443382ba857f0efc09e42978cba56fc4de9474852b0244a29425b8b2638cc00540e58ad203942b541c7838e23aa120c9851e0508ce00a8081096e133c8de4221a91612ac17a41bf907608ba0cac1e7100629d2071c279107103063299692816b2fdc1968c58812b41d4425902e8117022c0a4809104420a241348195281616d404a82e902121054787938100a6103c1ed8131029a19e405a81bf0e26527c14393ad02861cb42e582330a4e18d422987bd0a7a19242f580c1056617e4a98823104963ae417e8241002a0ac422384db0712038c1eb8296848304244b5860304b60904084812901f63ff2120c2950482027212dc61f117a2314403886308fe50b450e89d1052a0906752833327c108ce048814d0b3a11849ee80af1a3108860458095044202d41788233051d06560ca8221812a06fe1c880b4832b02540458091029a04242da8195037e050c0a58241018208842fb82bb0b9e0bfc07782791a3109062da93dd05663b3a119c091029a052c0a1868d0b6a0a2411085d127ba0b046f286730b39088604881090b6a0304b498e42837f0bc40454195812a02d6048814d09f1025636b86dd0bea17b40458091029a04242da809501d602d43938590816b502c20c9793029202d432f8554816b4e04bc98091029a264ca988b35016a0aec178813c816b221c49840958bea022c04880b5032a0a244ca828d057616d4048814d0bda1b5c04a804f018e08d44ca81091e1e4e04bc986dd029242f417485af1b5e1c9c31f89b5064a015c309929d04821c1c68e850d0a522e04b5f9189075648320cac08b0122053485e82f10ea902d6048814d011a105405a885f08bd02d6048814d018e36ba045c091029a04242da817b011a105404585ed0bea1b7436b80c501d606540df80b50ac21ca418a845b0e0e14320cac1090116334404883c90bea17b415d81950eb60ab20cac5b50d1600aa04ac68900560c52045c10902f6023c20a808d19a202440a685b509f2527c110808b0466195432985eb0bde158c49693c109820e4414083b700620a2404a88f51a220e145f78195194e09d42a69196846702440a684f90b6a03ac18696930f7a0e442a08464811704240bd808d044202440a684f919a216d40459693055a0afa045c10902f6023c048814d09f216d432a86530bd617bc2b1892d1bca022c1cd828f1baa115c12d42218b6a26020c5c043175904262da86e1046614ac2da86e104664f74048832b0cf2177417685f7061a5a4c2e685cf27ce0b8c6a38a2505de0d140c5856d0576088408480d928960a7c079807b011e0a3c4e380b31c9e14fc3b5859329c636b438087bf14ed0886048814d03d207cc9c281bb2ad603ac0478fa308b5042611980910dc20d142da93dd2d2615042fb8d470b9e228c11081090831088611980910dc2262c2da96930bee351c2b685cf0b9a0c3411042a792ba2c72110c14d044108ce1198091029a14ea119c08b0d1a02440a682e305da242c38686e10d1a02440a6890b05da50fc15b832b0cf217742d98c7d01220adca1f85dd0cf20cac37082ed05de1a340a6890b0bd60cec1f886b70b660a9c29386410a9a2804327832b16da315460b8c7318c22f9c1598753177208cc6bb87ff1006237c41186d10f4255f425b902e8c9f55bc08446418a7a311a2d9c3f10d2e0a9ca1f80910b6614f46588795133e19022d9c6970a4e50fc04885b3041a1904382882d0f9e208c3278b2f186e343c7528de71d66513a382cea50769193e3e7882319e62cbc61b8d0f244e12dc3d046418f764fec70945b395761e54527433d867a4e4a2a3c5ad1b3914ee37084f88a57262c31a869489f316d46a38bdb09f217da283c20d04162942224c09129c5111e5e68bcf0f4629bc2448fe4871331545c3833319b10ac64f18c60852b0a5467942a7a9120fc2110c93129c20aec2398c01089104a6110852b02510886110840f025108867bb825d1ed20fa400a82a71ee60ac47b387210442020432084c903562c74a178b2284433dcc7bb85ad071211541108f6c87133ddc2d68f731ece1c8401680150b6a3c84230828f035a1844057932312321f84a4588991ede12c429a42b185620bc404042b1826205ea153c25d1ed23dac7bb84532ade3db479084692bd221543f1956f281a3c8212ec3db0251088614682891ece) (ReplayFast.packedGroup 6 0x1ceca1b893285cf014c173434b80a60d2c1738f8486973e0c263831d81163e2a173c5b712c60fb417342b9811627620a6c2b9029a438218dc31b01162ada18dcab7051a27e218bc28d0e710c16340869d09f635a217fcf772afa193419a8f691eea3db42299568851714a42a78f488487090c02f41c5a012481c2e08f82835f19a40e2411987b602cc147842d0835017e02f8005035d017e9088f87060a017cb8c811900260c6c87185ad01220c748f5828b08aa0d54238846f16f64d642a0428b8b5a017cb8c8f87007208ac3ec92c50232004c18d90e323ea1ea423e8df10695017e18285ad02323e1c01c80910516004c17f82892256180411587d925824b1402f879f08fa37c48fa845507ba16945bd42ff8bce4032145c30502323e1c01c80911b660bfc004837d201a03ec145920b062e44ac212850a862f024414e82bb062e2b4c4c1428b8b5a0a2c480437d860a16b408c8f8700720a24895822f0fb24b04962837d012237c48fa80cf07b90df6048846706aa47d446684690522536c8f5435588aa1bb41ee43058b5a3e1c22e91dc80bf017c3c985d923d504667c38649242216b408c91dd11a620f441b930b262a44ac1448304823348442d697971f0e00e41aa837d0566484432480910512403407d811923ea24345698e5d2db628d49058dd52fee13ba1bed2110c923e1c01c8bad22550d569088f8706aa4034144912b0c9200e45d6435585660d548c5837d2e3211fc225437d81660c6a1aac0b3013a0c6a1a5c28922550d0e4fe89ba86374844806831b000a179c7c3431ba8c6477217fc2ff035f48440d791dc860b1ebc80642ff9f0e00e4b8c921105fe536c216829122564e3c8068149146617a43ec95ff23e90bfe002841e85cf0fcc79142c7829a012414489e0849b1414bf340b5816a0cc41998bde848b0e6407e42398ef61572103c0250709080e17e966a83070c6c05581fe818b1bd447540af81b622b44c38805060a23a204ac06903da02440a680950b72502c345830b02da0d2c107816f01265eb40488dad1a2e109c005852f011635e204ac06902de05b404986eb081e0244bd681e9041e24742db814d0bda270c0f68a3d08f2214c029815308c2216c098821903d602bc290843b04421fdc35e83810ed636b40058d17084e14bc04a40af80d205bc0b680930dd6103c04897ad03d2083c48e85b7029a17b44e181ed147a11e4429805302a6118442d8131043214a4b1796dd051e0b946d6800b0b26345c9f88771012901a61a48069040605ec02681bb01261054048814d0dd6334437d8183255101a6101817b009a06ec0498415271a02440a6817902b6055437595af137233442088c3908f21bec062806927e25eb421183dd015e0a3c1b6839b071a14a42cb89891836345c2c9832d12f629e45f9847d180d080e0628053040602441ee82070dd608e40a6808d10bd08e6048814d0cfe02bc178828e840f0244101805300d205342db85ed082a3c3c99f867f02a610f421f86930d4e25442c882450dd1080e02980930122053410184150cfe060c0a940b1850202c2101c6eb00a60bc4048814d2816024c0be81830cfd05f6048814d05fd01a6034805305ca0ba41a48093012205343758a3d082a16dc0a980790bda05f433f9381051e11840ac964b01c62c42034c349040619ac6818091029a05e40bd8cd100d2013443682e706fa175c4a382ba84070d242a4414f8b6226c2037d4e100dd038e013801701c5024e1a48091029a024c2fa85b7081e17b420a80c52f26216c0bd938100a60fb40458a3d123a053c9f88779095642aa0a7c093081e1054787817b0b6e014c1f6847502624e0404885f50bda216cbc980c50a4e05340a1865f0a9e1c1c2928dff058e08843fb89db071a1dac4c48dad012b164c105836d05760eec4798829105a08c440987cf244e053a049c6eb012a16e417493f11872166402983ed2f26024c0488f0f083e1f9c94e90788127025437585b900a60fb40a49793271a02440a6808d0822216ca458e810125025637585b92f2619e49c68c390a4e024433e817b19a21044026896710b611e41f68d9b012a14f429286690956049c9f882f3040e08641b682bb070223cc11883df0ed6345c2c9800b077620a4413881311921c9437a814f94e230d419695031501025661c86eb1b360314bc98093ac6610cc2a740638d3e22a2003c01b000e501420c893f0bb2581494e94db00c6098c01987c90532171404986e313165cc41e0856703fe144c1d64093849a01dc4fb929d00c6098c01987c90532080c2bf8511047214641a1854f00e64f72031c4d71f2e3ccc2678f8e8037001ca02801b0bb2377200dc0070036105a019ce69029e2c9200dc033029e006cba640338066006c9f54033a1e2006e2e88ddc800f08c412a851f11ae1b7c00d852b000e5dac0b080430066104c0318d331465018e90c87c9053208c47ce8dbb09ba4e7c25e809280671f2432486530caa159448585f902c2010c30686de800f08c412a852b00361b7c3e4817f04ae018c83d907f000e00cc32986550aca192448585f9012a30141438bad2081025638e85468067006c0198e6510d60234018812d0b15001e83d86df053205fc07580951cca104c22b907520ee11a41aa92ab000d025636f907b01d602443e4829914661f643ef87dd107e))))) (q (q (q (ReplayFast.packedGroup 6 0x40ca082c01d066e10449c98cd1082a18e4047864f021613a4478943f0cc221a495485830b3e17141fd8105033e0d9c3e3816086cf0d9c1c243fb811e4aa42088415070a15c41b383e1a03e490c0089103109249c21b3ccb10d0232ca19bc6390046007404d8337287e1984324944b272649fc1ff840f11e224fc458836708a610d42948f4912d60a0a1b3c661003a18e4011809b066e512c9c9840f116224fc47883ff287e192493f8283059225aa141c9ab07f60a0c20d433793520f72141c0fb1f4e0d8c7d441fb8c1a49aa056c6491f5e2eb47ab4041927e0c9a00ec6390292052c1f083370c72008c0fd87870ef60f8486e80410f1202b40a581490e9a1544a0781530b0e1384108819706ce0da409082cd0506007431e87e689c3402c12c805e87c3052c31c802307c101060a58639004601041f0c14309c101060fd87870ef6052c0a4863921ba010419bc79b03dd01060fd87870ef61e24056814b02921d3431c80230aee0cdc020821105d2065c1b34041a016476c906865500825d2c2d593fd00be20f48c487e31ba10cde0fd87870ef615dc3c480ad0e9e52f41f083368aef05242a843e1829208444a683852c1e1e1219bc6492016476c907920d0caa0cdc02083e127fa017c41a91890aee4ac43618578815b18e401186a701da219431c8023050e1a9c3cd82eb015a2144a1386e18b7a01d20fdc6390cae008c0fd814b02de05a431c802302861b820fdc1fb00ea104c3718d2283f7105420781fa891b17c423ac5eb10dd11be246847508ba25ec237470d88be1cfc6a1466d8cda13020f8c4cf03e11c2e61b84fb18611c1e3bd94450f210f0610683c08307010c02240918122060a382c7f5206106be3fa81ae858f024416345078122141a380c7f51cfd0cf63fa833c84b7024412d44278122109a2f2c7f50bc9070e3fa81c28df71fd44d646f98122401224ac7f509291bb63fa8d1881331fd404c46e38fea217a066c7f501990436048810c8d571fd435546e18fea1c2a310c7f50c41088e04882228dbb0244b3a42d98fea0b62363c0910d8d1b6e04886f886ff1fd41bf43af8fea0eba165c09105951b5e3fa895e83131fd40c443cf8fea0f3a185c7f50615134e3fa84d2832f1fd40cb46b7812226220e6c7f503991a9e3fa8dae8d2f1fd44e246918fea1d0a033c09100cd1a263fa87328d07024485f467f8fea272a2c9c0910b25078e3fa81e28ce71fd4847466b8fea3a02334c7f51371199e0488c408cbf1fd43fe464f8fea3e7a320c7f5145d18fe04896de8c7b1fd449c44f58fea13d231ac0910e7918760488ec28c371fd471340c9812203221b5c7f506d5180e3fa8d068bdf1fd45a545e98fea34fa2f3c0911d410aae04882aa8baf024452245d58122345a2e7c0911b5917063fa8a388b6b1fd46ff45b381221a422d2c7f51bd516763fa89a28b2f1fd44be45918fea1bea2bfc7f5132515b63fa8a0480170244005456b81222aba2b4c7f5137d159e3fa863c8ac71fd44a845618fea254a2aec09110e115363fa89968a93024436d43dd81220f722a3c7f52dc115063fa870683331fd40cc453b8fea1a9a298c7f50cfd14ae3fa861a8a3f024470642c18fea0b0211ac7f5046903d604880f48a33024448d40318fea00c2289c09114bd14360488a548a17024452d44fd81222962277c0911509135e0488a82897b024453e41358fea04d2247c09114d112360488a4a88ff024452e447581222ad2237c091155911760488a8a88970244301444781222a4a21fc091153110ce0488a9c884b0244550441b812229821fec091157d0fce0488a728797024452343c18122293a1ddc09115190eb60488a94873b0244526438381222af21bec091152d0d560488aa2869702445474339813a098c02f431d80be19349a242e7a35e19348d84073811601ca16dcf4b01165cdc2868f78857752841c1855284cb199c7db41198cea525a04ec11904ca3dec04e8f6702123e2c6a484cb1f05027604e826528c63dea132cf890232022c7c582bb023209942db940f01163e2c004889106961f8215dc2651e4616b401f81190576002444887e12afe0c7458b42bb85ce0462132c11901163e2c33c80788233017c13281190512096479141199f123dec02f82db1e86099414481191e4509967c48f5300be169c32686010c3a099445e88c725821f8c20f805f0b4e536c148936884cb017c2d386010c3a22fc95897190bc63d0a0c1c29d0ea60aec19c83c3078a36fc2ea818284b300fc2d385dd000a09641b185c10c9a36ccb8c82651efa16fc2478f7f06aa18047a9829d2b020d3411787d90fba1f6c403930b2562187c2f087130d720df47c584fd0d02111c7c2437d800a16e417195591eba046c7c043558c9a00fc3064265a9b610b4148839d1ea509662d38005195a3e22016c2ef00be169c01685b92ade49f4029841f035e09948c68f89240e00e412c8b3521c90996ab78db300be169c01685b924fa014c20f81af0c9a0eb41aa837d23e247cc8f786c904ca12c4298437d80be00b42dc956f24fa014c20f81af1b660eb41aa864d06f90eb63268f6723060df62ff89c086ab0cac7c18f851f123e04364864d0962170cbfc890719e50d2e0048f23066a3dfc18e8f8508a60e7c1c2808b03c10c7679181a9136e135418e42e785ce3e141a5808b1f16) (q (ReplayFast.packedGroup 6 0x9747b480cb1eea04a403c809d1ef23ddc2d481c51ee606ac09887211e4200f465281cb1ea1032e04e81c51ee606ac12e8f691eee1c8432680cb08aa3c84342899c819716f407b80cb196d071615d808104ba3da40e28f6d08a60e7c1c28f6f096e00520e2c25d1ed207fc0e242bb84ba3da40e285b900a60fb47b681ffaade3c8419a8f76838b09747b48f771ef2071422c955d0b7a0d0400a8f750c9a290a0e2cf21007e09747b4817b1eee3de42d48335045e0bfc7b687dd08a64c2c2de8341070a187c3408cb4837715442aa8d7882af098c87640ab931a0a3c3a985cb0155049e34786ea81db038c0614017802e50fc093851701da55a4434841f0b0a21442af82d70899049e9e1874d002e086c076956910d2014c20f8587011a05c4093866a81db50fc20b80eb0831005e9e18751002e100c0ab81bb0fce03b435341bb88861a9a0abc017286e0e1420093c30f0e1d343a78117043614e4164851708e21104221850f03fe25a411a808f02f6006420783dd07d604d40ab867705aa0b7c10881e082af0e14a1b87830436045c17682bb0dde0844b8c805f09262de427d81c48033108408487c8802f50dc9e187830f0e1d443a7876b022e03dc268821b0a72041c293838502ae0cac1de882d0f9e005c00c89e9081a05c46a3801b0555006608b80f709a2086c00c81ba802f041c08b80f709a24f0c3b5821b0a721d3c3a887870f06055c19583bd105a1f3c293874d081e104400b8d95081a006624b835d0421005e2c1858d0b1e4b0ca07801700324e14226967a892f06ec49e807082af4fd410d932902ae125c20880c301c61a420abc0eb12ca055c9fb4497870a575c2c78d4717de049c40a4107988e14546258509188a0e1427d8b63287e31242ef8643020e313408b80f70d3a384444186cb11ba23240628c0d0e1e236c3fd84968a97191407983e311e6084404e4515af26311a284cc47287e044c33344ff8152228a24bc19b092e0e0476496dd28e22ec2274d3c3090e21f2270c32b000d134e2c985cf06de0ae225dc17300d1128e36d828e8937023c49d42cb81aa0b2a0dec1bd01710ff642283fc83af0e040eb40c586e60312246c1490ad104a60848128866f161419b448380223eda231c4d30aa90c661cd8a6a83d707ac18c44458d4e287a1a7c149069d0b2e16586d68537009c14d43c18a821cda0dec1710379093e2c3824e86cf54b4a53433d8976126a04cc6b501310cde2ca86aa839b05240e643118b5a50344d3942c8323064469043078ab2042408b8149011a023c0b58415079e0c1c0a480eb07320d3a183c01d060e54541598066860f0cac64b801b16f50b5e07980c2859311dc0614063874a018a0cac3a7060e0c240ca405582960152111c55d04450ae661a84d684470f0411142998ee61942132ca15185628b210ed011220a49dc362926883c717bc2a7406fa53a01ba0ebc6050b5e04d20e1c4070b4a27ac0184153a9c2002a09dc68f07360bd203fc07f01010416324860d04c9040e1888ba4816f078c0818de481631ac414483dd01622dec05182c8816301441f380c709463792032c5f1123e0acc75c8065016e3c3c03a816300a6103c4a094d30cbe070caac874f0ebe00c40a986d900f210ec05840b7811a104c0b695dd29a6197c38b837f05021702032c2b3016e17c40bd867d08265774a69865f0eae0ae403282871d7a0bda032d4b513650076a1f801d0cc2019409d81d7043a15c4082421d82b6512ca0f41d783ae081e2f885eb011621ba082c1d700ca041403a8109027650fc00e8207019e15542a888c2840f0a341c28299116215520ebc065020a108209dc065020a1084032801d027605ea0a2c65508c504ee0848065028a17c42f5886f027505162f8801d28960c2a09dc63900460194082801d1d0e1904a1f814480cb0414a1f801d0c72023c03284132726348c3278cd1021204ec21b813f091a051616b8399051a4ee209dc01d00ca104c9c98cd1021217c42f5886f020a0074032841327263344084943f0276155427f413b803a0194209939319a2023c31c864f03da348ca1f81450212104c9c980ed051a27bc28a854b088204fc47382f880cb2764a5e863911e2023c08282b7287e0074330802300ca1c14327863d0ce6111449f88650b2e110c451854b0952081c284801480cb18e44ec94bd11e2023c08282b7287e00743308023021604ec0eb87e7043a0e64a6b857103da5e5c03294d70512539c75a9780843b18e4bcb88f1043a15549dc828d058e5ca419b96bf2f010cde4b596bf2eda279c004421d8c7223c4324845b066d075e09d8155004e2764a5e863911e2023c08282b7287e007433080230c92075c23883cf0c620874a0c83378aa215c46c5421daf2e18e44788649043a18fc16384350a52362c4b596bf1d3108769dc85710439075e08284168277009c15989d90c72023c01189292a590416a1f801d0c72026c19b808f082a104432788f113b2195c159939302aa334408283e7086a253c294813b0b8a0e242c7934d067904ee208939307ce10dc229863903ae07d408584151d9a04d46e7813b033e058484e8fc30fca40d209dc64902760fec1b39245099e48fa1fdd269099e49da1b3c48304ae5d8c26790fc8277010c588813b051e1f0c3ef82ed112228cc008419f9f82426484290971092) (ReplayFast.packedGroup 6 0x2940f740ed811a1b8a066c1290891032e76480c2817749ac8b981c924b101a60018017007a01a405d864901963fbc8cd808b233a00fca068bad0fba44649858287262645fa065c0bb0c92035c8cd841323220f3415994492192022c144828d0b8e467488c917f0c021fbc14b865b229e138c8c940bb8176022c075846508be005406580c302ee0e5461e93b912fe16ca065c08b08260234a7085b311ae0dfc40a40bba336035c07580c70092022c144828d233a44648bf86010e3a0a5c022914f0086020404689c880d300f400b8003287e022c8ce806905120a348cd911922fe087c30088c101860a443f84069a87e03ac7f7841323364d64061829129c232a49b39118807b000c00b803d0176466c8cc864d1fde00fc0348287175a4462034c03d00d202ec065828e8177028c14682ca80d346648cd864d06a2432428d85e306c622d47f7930b05123c4488c403da33600f428d80691fde02ec88c80cb885a105a05dc03f01764662034c06b233219340248289223201a40b680c7082e213c2c840698316020201ed19923360d441b18fef0c9a0a2488c8f110c02172445f95bb05224ac48c885e329b6432200bc003007a01a400a80170196115422c80cd026e50dc22c8455082210540ad81c501aa03b20e2c0d5038904de2088415026e46b2076c6b90252255423b80f101d9071622c841129a61d3c3ab83170a51056e35c804d19260f9c094815b2fba02342b640cd802e032c22c845508221054a1f979713b2091418d94d3019a04dc29485230d8e19f41468220826f471c37291a2819b1ae47a391ad1e361472065c415002e0334208810d051a032c02684151e8e16e42d180a2819b01340e54017802e16f420886b9019a105400b89d929a60914bcb943f002a0134229808d07ce255415381370e0e1d24132821d035214a4040837f0cd104de122943f054e105445c8adf0352073200bc0cd0822005420a8017038a056c279839f021a04dc0ad841109e60e7c27b86ad0ebe4b649598415011a151c1bf843708761844668800b055a03b20e2c4110d7210540948955021a047e20894e1011a013420a8453086a10dc21c83e7026e03b403794471b9a09b46688e5a81db2b7c06183950a51005e208804d286e25dc229839f1cf6527c08b943726b20e142a980170465033600a811f038a074c06693592786086c3a880d101da1c12066c1d3082210540668461021903362dc84110d7203349f38dfb07221cc42518494819b16e420886b9009a04a443081430199074e35c804d082a50fcbcb82450b7a118404681d31e3619ac2a741d3882a2ada0e2c0f100d6104478c86b9082a259c1db942f0e0e04a623585b2823f105413283351e8d01a601e8003082a04a420881c500d20b9c8d7919f1fe616b42df85e1092222ea034c069082a2764b048493048a50fc00a8cb108a60f9c679808d023e1c1c3a48f612396133c0e6c6e30101047e56f8ab71ec101a60e28415023e01a42298093035501a600a8137286e11242e786eb0d1e025421380690cf21754040885d220e258426482190c9a0db42c9860d0bfa252208fc41129c2013420a80c326b205dc10c839500d2124c6588453086a10e451b823515be05e403589c9023d071602681c508aa072e44080a5091907162088129082a0b9c8d7919f0b5a16fc2f088b526160a2498a911a835b50fc4ec97b9196104a620a841102520cd47fd86e51fe106ae2de8cb51a261092094c28d0197104420a8289019605f404040cb8bfe010c519860d0fb2193496291a52b8a4482044c71b011100f600184150822469c00a803d2362023406584830dd602fc4e785451e3204a4229839f2376137c6514129802a4724a1b95a48197023420891a7002a013420a8e7b239250dc06585451e324aa422a8ffd039a03948dd948b010227d4ab940e589be34da065c08d002a4724a1b8b8b13ea12c41bf91ba807b000c20a8015084610448d38469007a15140358f1901e2032c04080e5025246ec26f8556825301ac12785b90cfa104478c83530956129c3e9874905e6024c4ac40e5802a000c20a84830dd602fc2678cc0819710440358f19234e005420a80cb0dd602fc66584df2376294c9d540cb882a473420891a70b7e522c17491bb023e137c14e83f70a66448a01ec411234e11a420a91cd0846032c07290d7097e00f4144965881cb10544e78411234e00540358f1901e2522c5c284df2375032e20a89cf0b7210448d38469239a0054211804d010233440668043007a435c0358f19049e2e1426f91bb0e8a2e0c10d93df2cc100f62d38d2b2c81000e01e82870005022626a8310807b00f4790828d000500f67bb8f510c02071401e81291ef23a2ca16403d807e3ddc7a886011eea1934306400381123de47bb803d1eda17fc0e28f73013a1c842ba88c101020cf46fe88bd1ede000c962824d06ed02267bb803d1eda07147b9809d011215d4040408984ba3da40e2803d01963ddc0948f750b423db47b9809d0e420a247a880890425032e230940b03a500f604e81c51ee609747b48f77007a020406584551e4203947ba85a10c9a267446387e3264503960e28f731e4206b47bb8721025200547bc84c70a6a226c3f18500819707147b9825d1ed23ddc04e87210b7a502c7bc873b06aa2f546598c910c9a3dd420780e4807b))) (q (ReplayFast.packedGroup 6 0x108c228801f004e195432986d909ea27a418c84531212318458e8ce912f633d203ac047287e064400684610dfe153a032c047002a0424a1f8191003a003418c82eb05c2153c0958460802b0adc1598015033a1e642f88323008e01d403280a9287e0644072852908a60adc2f585f10caa02ec31096bf029a480a05dc04700ea0194054943f032214a4207841502f6048c22982b7002a067417e836d05ca053405d825f1f49053603a8065015250fc0c885290846103c15b8015033a4b642fa82b1044610540bd813112ba4a140c381b30f9a222448294351a110396023807500ca114c2f585f10ef6022c344406580ea103c15b8015033a4b640ac8415270205ec023943f0bd617c40c8800d08c201942a7814d0dfe04fc6f283f1050e022c1cb40658bde16d42ca86bc802b01d420a938102f6103c02385eb0be200340728461002a048c29e854100ca19b41d7401581ca01d420a8003002a103ca1f85f5003a00344a0844b01f6022c7f88fff1fe63fd423484b5197903960238075082a000c00a817b081e50fc2fa800d08a602a40918941089603ec7f88ff501ca3fe2091d60f2fd24eea054c04700ea114c159841527023c3c0bd840f07d217ac2f88701087a10ec091968b07921bb203ac2b3008e01d4046808b001a117c00e80a90632023c023800d08ca117ca1f85eb0be20644509854f087a150421d85170e0a08d4260813f0abe19bc10a419da87e17d484f419b84ae3aa20c8c00d1161051e11c804681f303e4ba1406780ce228a095c00d0566397414740f98e3a03d64a28efc81af334c2448cca814f003432486272e86248c2d681d11df5011e0238349056e041c0538775287e32c2053d43f0566011c15b8107065610cc44f88250ff60cec2198b7b177a2fb4be3801d1915020e32481fa808f0adc06b979713b21b84a1f82450446003402385bd028e01ec0838907010632c401e8e13105a1f3c20b8c97002a0234047807b01ea1334262857102da059c9139389183e048c2f280a707e9035e370943f048a088c00e8b7b00f6041c2de85dd0bea104c0958cb100d21dd470989991052237c06b9567106620f441b883f0fc64c2c07c84331916327c06e869d0f7e140436640f98be2192426e80650cbe212c38985f90c32469a023c01d008e0cec00692c9051e0db4159823d056e0caca1f8223020e0ed441287fb16f62ef45f68d771915011ea1f82b70dc2091411180f904d6020c023418f843a124a07cc6e100f650fc15b812b017b55f40344047a87e0adc62382b3177a2dec03d803d07b606b420b8775001a4b24147836d076a20b442c8047084619241f7893f1cde22e42a2843f01f2308405e818e830313fc382412b8bea020a07ac27500d102c6147800d85260a34006808d025602c400e808b05f603d4006412b851a02c4095800d011a091400e831b13b25e5c16380a3011a0124063867d088a0bcc17d840b15b623ec6a385b92d4904ae006808d003a03d6024816d02ce15ec15980670b2102c6146800d10d6007407a800d10d61c14a1f816b02e60adc046833b01625e5c4ec801d00920c6c14482c70566019c2a4952d085e198c1dc85a51a8e2f6c2318529081a17a4b5f860681eb0acc24d40b1851a0034084886b003a012411a808d02e61c141dc82b30a9101f638186a0801b0adc0064079972a2db42498305174900b66798b8b18c215ac0e7869d19c10036a1f80b100fa003401680790bd617c400e831b083203d49c2812b003206845c5818108b61c040528e930a52195414683f9182252b20c0c45703c504ae03c943f016200b400e831b0256153c288818113d2008433693a4830302c418d943f005a01e4095854f0a22060420c412b81ea01f403c8419001a00b408485eb0be2007422d80a50b3a04ac0c0c4ed098104ae255858a81eb01f403c8419001a00740b780c702861a9c203807101ea12a4095912681eb01e4006802d0bd60424058943f05d60b842f8831b05121fb407a96bf0bf503d601685f10bd600342fa8079016250fc03e84190676050c0b780c70d4e01c417082eb05121fb40ce85410982060494e832b063602cc6798b8b163a318460896c70f2a0f9449994a88163035403ec079001a00b4084832b287e1e2c5bd8007192d01e6016800d008b042403c402d816250fc016828d063601f402240b1805a1564a1f831b0aa90116022800d067652947a4407d8a4e15440c88912808b50fc5bd802da87e00b4022828d0671011606a802d2f2e003415b831b06da034c14480450bae18744ef836507ea19c42a782e105c6015c487814f0f2d01161b696bf1a5a211c4ef83650ce2153c17082e3121e01f40a7826315c635440229274805b035418d8ba5005a0c6c3b4800d056e0d2424996c717160cec0598b4f159a2db41a3854307ca25ac5cd818108424f9c22c83dd07ce15fa016cb8b001a0d242499797056e0c6c1b68ac5174a00b406982890d02066c0cb83650ce2153c02b82e105c6243c3b18160805b5e5c4a5400d920e0c6c1468289056e00340588075287e5e5c36b808308b205ec9c0836901ea5afc016834281eb36cc4908d78816302c403a400d80ea0034058c08b00f1003620f82b329b63d2c03a979702f60c6c00a800d2ff225ac1d980b0815302a407a418b8d1e0c7a0adc91515ed04de2c1955a8253) (q (ReplayFast.packedGroup 6 0x1194509801513b2351c9c496a4802306441118047002a27641f3801908a6153c01380112ab2382c44b801717162b144a08a250079005e02383e7004e064400c854f08a6004436a81f303d2556444b802d01d200a2008c1910032153c00880172c1600d40168028806b00640c8854f002e0044b058ac5006a001404e80fb083500a600a8028802f004401c8191008e00642a78453002e10aa01cc011002a00b402f8259005200d601380190a4e06446b9402d83225afa014c0050671005e0c880470032153c1f383e9002a27649f3894129a6127c0e18281026900460138191008e00642a784530a4e00544ec8029002e2894016803505660bac195804706da0f9c1f4819104460a1c1b389df007225ac15380410e16061403283b5105a1f3c0d98649099e00440a081330c19010600a80a7099e03d201cc0152f2e276400693e7016d00d60c8822306da0cac00e8c61076a20943fd83a9070d00b6195836d056600d45c5849d12f200b201ac1910032153c14389df06560db401385270446007401a83b518fe31f457b8be7182e2ee462a86812d8e1a7c3198970806b209c46488250ff620a446f832b06da009c0c880190a9e149c14389df006a00e402081f9174a35dc6054041892635dc6044039832200746128b1319b2031466d4035904e232441488df17a62b640e38bd0805b0074630856b093a399c3198cbc802f00a4023801513b2064400c8a2506da009c2a78453005a0104159974106ce5cac00b402d808e0f9c1f480152f2e276400693e7050e02da014c047002a064400c854f08a60fa4bcb89d9001a0b9416f82870a5605e40f481ed0a4a00a425581c329a5009e0498019808e0f9c00c80270d161532013c019008e0f9c1f480152f2e556401682ed05e200d4334808d004d00d600c80471a8e0acc1f38e0b0d2a00b417686af049600540c8800d0a52427c00b90d3238e3fe401a91c8805b011c006846100320f9c705801d0255009e00a9797277e148200cc2b30032011c006846107ce007401382e5051e58bc486835b03ae4f9c4a64027808e00540168027001a1184bcb89d9003a515401c8e5d06ca019cba0801700e23ff47ff8fed1fb62b747f140718e3e03ec1c1406783221da4562909f231100e60168019004e00540c8803902da0d9c7a58769031d00e600c836d02860d9c01c40418322088c0204039805a00640138047001a11840c88223002a00e4428933f1e9601065c5803da13e01e201cc04707d21c14298402d8032011c0068461003a0b84175812a804f00544ec847a803300544ec847b002a276400c832b0562009c208890929a644a2013c019065605ea00cc019005a009c00e8015083e4fd4bcb89d9032205649c2832909562424290828b171500b61ed801500f60cec01e40278032009c20892d8804f00640b2801513b2107c020833b00330064013804707d20054bcb89d91282534c243929d080e00b4a668188805b00540c8828b0205009e00a89d90822534a00cc047001a11841ed8015003a006403d803d02e6009cb1780b1001a011c0c8852908c2108c111802d121231846798e13070220b44118caa805b0074254869305661b72013c08d008e0fa400a9797003a53340cc80218566019a00cc01503220034324841f253a49fc141844b12d60a9c3138f4901ea03ec7b081a90d823cea00ac015082a01c200ac039004e195400c813f0bf217c41918015056e011c084832b287e17d42f58191001a00b4038927f040e153c2948461278201d419d8d111282121c36c8103004227dc08285b10106358481a4083801a011c00a8109004e50fc0c882070a52006409f85f90a9e0cac038802d24fe020c15b85f500720cec6888941090e040c32a85f106461b6401089f7020a042cb6b85eb08c24f0403a8423099e240c6308b1d19e611bc3e080fb100e3f9c6b88aa880eb003493f80ac80e300542f881090322009c023943f001a119423a854e805b00e40138015008e0424a1f8191001a00b4232854f05d627e201cc027003204fc0238015287e064400682a907e22c2a016c019002a009c9dd89410bea0cec6884027803204fc00a85f50bd617c4023800d0a8210ec260845f07d2103c20a802702d200b4278867e805b17ac00a85f10032195401382e1008e0f04143816f001a04fc21d845f082a103c23085410212051c2fc82b7287e06443248e1f03b60f5c04e80390c1a47dca54900f0cca47b2013c047001a006409f843b08be105420783e90be217ac2a084c10782005408486550646512c9c2802d04f60a1c14080270ea61bb2013c4a10f95006600a8047003a00342ca801902e21054046816b011e05cc22f85e90e7e228c0c08451094a18240a2812e8033005402385eb0be20074006802700320fa420780710caa194c2b2802d05d607d40cc80ab145101c601385f1003217ac2a08047270a19b40164065a7c231f2016c5410a42114c2f74019802a042401381470b2a196415b8047065650fc2fa85eb0be217740c8801d001a117c23284191426108c28b83ef09ea27a4038816f02fe00646308b1d19e600b467a9655089620a4416882519c2283465e88791026216440c869d01ba3afc236863b1fba18bc316833b04d216045fd946d1016533c0a8811b09d5009e2ca8015056e011c084943f0be2064400e806500ea) (ReplayFast.packedGroup 6 0x177c083943d0ede527c23e8519079614b40c381950532185c30a81c3111a223c44988891046222c43988570fa2207c476806307e64b6496f83ef080a101c03686990d361604450880b0fe600dc04c84232c5e11b473780df04e651b425e845d0ce20db427c409988be034c063833b013100de243852d0a0a1ae41ed8f1b08ba5b5c34080c509b20b0c01b406d8c5222ac03681e503b20e8c247846d097a108c13b81b507d20f9c0cb96d706d506d622f80b30ce20db40da41c3820e50f41e580f10de602bc2ef86b90ede30fc24392df07e603241d2869f131e113c25a845c832b1bcc46788cb10461d2c61f819507e503c6a4f80f118e2044c0e140f1a93e070ca4f8107015e319cbc98c8509f61a742ef94370a6e31e49e187510e9e1dac08b8afd004607bc46d810d0da62fac195932907a203c43718a8683df122427d88751112139c48283ef084611ca0f4c681189d078e27082fa83bf17cc2b1802b28bd02be5b68117158e2d8c0ef8b6d293e2dcc5b3868103c62dac009877309fa11f45b2811316d21a74a0984fb015d078e08a8b6c83bf124cbc98b6c8383263400c411d81e6191408e8672836f029c384406b8b72527c03597930e9101f617d83c5078601f20cac48725bd04469c6808b1239043634f83310bbe286a065c6f5030a0e8c06583090606079c40e40cb8dea0e8c45680cb103e0c049e440cb8412070205fc0c7056902be1ea888d2f9a237c32686ca81373b140af407f8a6e01fa044c47d18b101fe4a682871b2d012e31580db074e0654057403383ae026c05f807f0066013420880cb036e49c408683e70096099419a808924a20fb4934404b83ae02fc20881b724e2010c22c8455043a012c928410d83ae026c05f807f0066032c20881b7029e04440bc955f03ae02fc20881b724e21aec35f8eef04ca2244188810d0fc21c741249359136e20bca0e8106836f1b0c3268761248504460f19271066a1a0480d81831129032e0eb809b017e00cc06581df066a557c61540cb83ae026c364803308221b14924807f0086053c0659541124a042c088810f0fb2499401b92a70cea063c88682031035063e0c794e102a6018407d40cb83ae026c3628033082206dc0c794e1018500ce06586c50d9200cc6a49238819707a413086c328c648ca04dc1d70dd6026c06589d703d300cc715411f851a0a1c74487dd2afa4c2c918922f085244d2065c09b03ae1bac17d80cb13ae49bc84b927100860a34a9b901b0cb60cd4044925b24a20e7c93440cb8dd60bec146838d050e1044065841105ee02b40d5811f08a62424a8f83aa823f013429593c6813707bc0f481d70dd60bdc17d828d071a124c3ae81f5031215bc658811f013507d63ae8cd100d6294c1c0867d043625a443641ef83d2075c37581ef13ae352483f41ef83ae1bac0fa41e983ae1bac17d81e903de07d64eb803283df01ec267848306b2010c0a789d71d520fec146839f204a34f492a41e98086053c11787e1110a140a0f1d27124a22844261839f24b5077e36286c91d520d6492a839f24ed076e98d838d0389075e03d80bc826b0dcc09a41d38d72074a040c4171b0e174a03fc08102c201fc36290968187166c06141658dd628f4209847902c9074e05a8b48834f031c0d341d19f5a017a0e7c4770031073622a8459042e5224404868d0bb600520d9c1b3018504ae09580ac83970c1c1e941c984f626d20e3c17b029614c20e2c2910031070e00e8c5b06f906ce072852f01d1062e0d9979316f6002c5d2868f031603fc39781270dd217cc352853b06160cdc2098f0e83670e3cbc98b7b16da088c00586a9172a2b340d99425003106ce20d83750026507441688230f9e20bc1d0876f21ce2e6c0ef849928d20f6461f84e5049106b6b598ee28197538400c400d801a032a08fc00d023d06a600682b8833b003425d419b801a134a0a9c00d02a502460068090812b003404a4191801a141a0c7c00d06290626006825a82f300342e14165801a109a075c00d01d5057e006835e8027003400940cd801a03320a6c00d0df1051e0068cb4828b00343db413f801a1b6a09ac00d186904ce00686b680bb003402e412f801a342a095c00d0d05048e0068592823700341fe4105801a18d2081c00d1c9103ee00682aa81d300342ea40e1801a0382072c00d0b9d0376006898a818700342d9400b801a002a05dc00d061902de0068ae881630034b4640ad801a1122055c00d27b902a600685f6814f00343c64083801a13ba03cc00d187501d60068bba80e3003462b4067801a111a032c00d15f1011e0068be880830034640403d801a31ea01cc00d183100d60068c74805b003468a4029801a31b2013c00d165100860068b32803b00346414019801a030a008c0f5002226aa00bc99b006100561608613026900460cd8ea6801b005455b82b7287e0644023800d00221194509801513b24e2422f854f0a2e10f400b801d0842105cb52808d0342160c2c787810d2a00640108047002a105c1f7800d08be108c0c88223003a20546308cf31c2620b442c82b31d7d006600a89d906564ca4ba04017802e011c006801108ca117c00a81911426153c5c5843d08421f2404686a6802f011c006801108ca117c00a8191003a153c28b80170b3218dc48384212d4a057c0c04017803a011c0c8800d0022)))) (q (q (ReplayFast.packedGroup 6 0x22422b8e1881630ed4b0d819080bf02c4130832b016a02fc00e803906660cb4144828d014605f402f82f3018e1c140c982cf04022f6205fc32b006d02d6058826106560e3c0518995065604441c78127011a012400e80c7051a08d4353805f058e4f1cb7740b18656022c075804500fe557a057c9d3071102ae157801e815304d40744037871a00dc032c17d10cd012e00c801fa6b20e4400f8ba50096056419f80130ede106c06d8177159a18ac10c83a7071a1a8c1e38b5d0e9e1cac1928231057a29d4a5f93c88097106c0098ba502ee2b345bd876f0412036c3158219169e0e341a283c700962e6c0328b5d17ea0dcc0c280cb0151019620d80132516528443f82d30e0a4cfc6be843500c9012e009876f0836082406d862b0de6061c02580a98ab6075c99f8b948113116420b4075a06e095479d401f80320d1400c8219011201d4022838d078e1d3c1289329006e071c9a0801f017e27a204cc91104c2094c85a40758132006403a803784320e341e380d10e0a05f4945803680eb02a47a580748153006410c80992a5a4e0437b4099803208640448159071a1a8c1e3874f064a0c9c1679317288e1634142828f018e1c12044cbbd26b2006203acb4100ea045c560407580ea00749ac8b4080eb2d04a4f8b43270e20b4411850d00262ce423e8b3b0226387459e8b3f28261272027c04f011201d2027c089008a013c20c4077984e0dc2027c0a9022204f400c80990112022c2f98045015602bc03b898d253a013c16889c9014a077a057c121147a044400c860b1dae02bc02780ef00b902be07f828f027e14ec07396bf0bf626bc5c540ab81160bd2054c08907a502660bd8089811603ac022808908be0a340be955e811303b40458413008a216c66881b102c901fe0b6808d02ce069c3534075808a10642f6817b01160a1c51e8075071a0b9400c93f11b4d01d61468f0f2f261acc07080192832117c479929d034204649f8404580ea16dc04480ab018201fc0228415071a328400c4089808a105403e407f850e01d620a804500ea01f604a817a804f02dc57585d709f611f40138ccd06ea314203ac5b70156022c022840f082a01d40298f0f145201f44e482f480fb105402285b70156030478780bb0c060374045807304320f1c945886d05e901d61898045821216dc20a804500ea01fc1df83c5057e0a3c06080a901ba02ec2e6853f289601f449a81d5020101fe0228019064210540e5807f081e0064a708075021216dc1a480ab018202a406e88f327ce07ac7da8153019a066cbac4027873a009c23e8b0e80ff01d420a944a80eb0114207805305d60a3c048834502860534256407381c60062038c6a702f501be23b80e080db1c741bc406781f25c62032c47d170d018e14e8f4a806f00dc17d404186c225ba01cc32b0292083c02086fd0c49007600e812300720d242b3806302f6050c0a58673020d018e1a4808f00c607b4068863c80c70d2434b841319fa1bac345830b020d011e29e979480830cac1e9403d80e602aa01cc01d007a00740918c7d00820cac84f977d02b25a2400c801d18d61a74057832b02b6041c05885df0246538423b8039080610e430d86a707ce1bc43658679101e16ea020c01d02b631f405880af0bbe048c00c97b518d600e411f8c608073007409181072f6a31aca128c730c8a236c0f78c60806f5e6c179403591aa0062014d367226d0076a4f80af006e018c01a8179022e4f0cbc9874f0e9a010400e803900510076032801d0de613ec43d8d1f111a02dc43c8d7504de011a01cc11700ca05e4a4f801d006a1bcc0338113271201c424396d7187e28944478889008e200447697c7018a23ac03a803906da2382031c115020d00de08380af01e21dbc01b81131c3a018c08b93c32f261d3c0368c7718d22bd42ef86810d3a13ec36588dd1192031460a8d75015e01bc5f283e30f622eda036d4370a4e5e4c08b8063006e044c078876f015e01b45798afb0d3a13ec24485df0d020772036c0f10de6041c01b81131c3a018c08b979327861d4401194370436527c0368c6f10f62224476801901e611dc349845308721a9c49793ed13e22baca75406d81e21bcc3b78063015e041c01b81131c3a045cbc993c30ea201b43a794370a4e177c340807f0112026447680c50e46304c6ba8be3074a0cc434f864b089d026610484670ede1fec4448c3f286a12dc21186e708ee0dcc6c48bb4811303c43b7803700c64f0c3a880af0bbe1a0403f81130e9a1d3c0448889286a108c0e740898d02177c46d88ed0da2043427c80c506562f8c1b696a7182501fe34e84fb03de2a9a036c76f07760d2c1d683cb0d3a13ec0f785df0d022a9a031c061020d00de01b80f1020e02bc0318c51189e50f4577876f2f2631642ef869d09f61a04365943711ca14dc411941318a5018e01b8107287a03c4057862908fa0f2c22e80632f260eb2031c52f07761dbc2ef869d09f61a04365897111ca12f4411941300fe0d2a01bc0372f2602241d64037806e041c0318107286e14dc23e834a80c704546294037820e50f4078803715de018c03684e9187d01b65ef869f0d7202bc05a85df01e21dbc44688df03d21b32031c03701e2041ca1e8aef0a5a061c96f848727ca22244768505189e162406284f9181e0db47c840378c5203c43798505015e) (q (ReplayFast.packedGroup 6 0x358486d403b806600ec00282fb003219e49df82190dee0b6c00f403b800a1ed400c403385ca00ca01ccef10392180a01bc0051b4a4d4c782403385be00b2012c7d925820092016c00502f500a67928f9526363d52012c02504be3fbc8cd828703b64462012c0051e4a3e540ed82871ea900860028040803702ac0c54005800a008404a801b00960a440b6816702861c142bd8765011a1b8c2498013008a05c40be82f1029e273c13282290c9a00fc9b3957f227d00860028171006e00140b8801b004203ac046817d03ae062c00e84930dc60b941788287065e16ec3b38b46804301fc002c0250036012c19d8021000a00a420894e101f500a600d841702d605cc5bd80fb286e11dc6d381b9045a06042208e04800b009400d8349009602340478345003a05ac19d832b004200b4014841129c200cca4f9437278614dc4bb852708b2114c3a7874d000a0244529806b131a0fd49a6836d0162209c46484110036124c009807b031e00e4754864d011100e600d814f04521f843e2807b0f4e020c9388b4d24b64b8c84b400580664f0c3a8874d005250dc22c8025082225dc29b949f00360d2402594e102d6023c046802d068a0074249833b065600843058073158a1c140588005021620b417688f301b2006c00980c3007213ec289847d170900e60a783a10036067c1f097a10d02082c5ad8b9916a605440f340338036012c014841102a500a600d9463004a05ac047808d005a0d2402582910926004c1a2833b0042361c20b80330072527c9e180610e9a1d443058ac503a20a1c17686df0c9a0a34014403980160ffc4aa4033a45e5b0c91890eb0c9a3aba012c021006600e42dc804d004a527c00d821b1726023433e8cd127865e4c02580d10e920dec3a88e0b0cf6271a01cc0250042006c10d8b93011e023433e8cd101a224bc025867b0101009600d8b7b004a104400d81530095009600d803700f602f401c808f004200cc0c5804b0cfa5ca4a31841700160694a12864507fe10044b58b8b02aa548c253815d245e047c725860f004a08ec0814025804a12e4611922c805f35244778068805b0e641a74021803603ac02284130042012c06e8153293e50dc03089770a6e15cc7a240218692013a00dc02f0032006c010802d00f602f413080492afa0a4401d851a809301ec05e801901d6022c027841300fe0374a70818900ca2e4c73980608037008419d8d87005e05c41958021005a012414782ed0036006476280c2809300bc00c802d004205c4732829d050e017c17c808b2e5255f4744976900925d9476f87e080bf191c0178019053e05cc092870480770a74014d2370052404a017c345006d008602f838d0032017c2088045005a01ec1488021050e01dc05e8171033a0074143807706da0e641cd82ed05be02c40a28825103200ec2418099005e442c81190a1248e45e401f9744805f095c81c90c32202043c267802e8133452412b90b68077053c049803b0146371c01f8099033e40a472990428147429c12b9112813350343f087c50fb2201c01f95e5034606141ab946d0bfa50b201dc03b2ece3f7c7e48fe10086394a049c01d0c024d9c01d9767114e2244087865d0fb21f7c3e392c1115e09c447f96fa80ef0cac45988b726ce0262010c41129c20a441ed8045005a01ec14e8021033a024c093979300d20e3c13081b3228e40849b39274804302342088f1929c2007402f8045005a00841958261066601940c481ab14a6086c9e1943700c2114c29b84af0e9e405ca6a80d7025e11f4064402185460a74016804d00be1044a708231011a3c6400e836d00f602f40b888a3037a0664058807705da209c46480a314a612bc01040a3803a017c1b6802d00f602f40de80b1104e232445182ed046201dc0b98171085e008203cd49f01990086026808d03320b6403d80bd003a017c1b6802d0736377419d814526ee16341ef85e9014e50dc29380830112193401081610282010c30640218d8201e40a3802103e20182044c4830d82046c619884c81071e9c041909909064dfc92e40838b4e08bc3ee930b0c9a4c7c5d6913c80ef099c3f580b080cb0cac0c4821b01a1017e016805f03822634032836680bf017c1c88045082200b402f9359055e0a3c002807704fa1c1416c818d027a020c1f385b919661544658855515c65d8c12b871d2ba9020e13f829b0b1e0b4c3d94077851e09a49ac818d027a560439680e1015a03942308527072204ac054807701d2386c0414077815202b42f38e1b09ad017e0028411005a00641478277053e538405c805f293e066a02fc01d0bae02dc23e807680930014bb6402d80be01ec05e8049011a05ac051805f00f602f44358705021605c4016808b0cf20a2414680d52afa0d141a4833b0326007404480af08b210441f38005039a50dcb5f40afae525da405a8d5b2eda1f1c1ba81828113006400e807b017a05ac959929d01125384a1b8223019a06b4056402d817e035402f807b017a21ac382810b02e205cc144828d016655f41a283490772064c17c801d0032228c057812d1d8a036406280c10f7e1dac3ba8777278600b2062c04503c6030a060c14f0182010c11787e10f8a559443b8459061d03060049769042e175a05fc05f00f602f40b5808d0092028e0518177022e0f3c00c80f301c102d674b92368113) (ReplayFast.packedGroup 6 0xbc1e89332805f4ee4005402780023c9c76281d3219100560228287002e00541c681c5000500561438005009600540bd83e9008a00140a181a500164d846b740159d8a005401540178692005a00fc005005d005e00b801f051e0004002834500aa006409f829f04f208d4013810905f205bc08e870d0409009e0028421002f0fa4022801f051e02440028345003204fc13b829f054209e411a8559002e5c64ba18627281a00fc3f087df0fba3b7c457930b0082050c17789ab0df6069407a895700f2009a00bc3e9068a08d41f38005002e0bbc7da81b70d1a0c2c0054017868a0fa40228001000a0be40a781430d4e05bc2568057002e1b3c04e80471589007e002801f2afa0a1c0af829105d649fc176817f045e1f649608029077e00741b6832b073202c44148813104a0e0419d8d61006a5874021c00511c643bc98d8fd0806b35841d084930d9e543c02c805b041a53ec3d28b45030a2b0a00fc045003e00ce19d929d000a107a00fc2eb05da0a1c0af83bf0136007a017c9232e864c6c313401f800a01140a78291003a0e6c0a28001003e248c0499742803f0014a2582ad002b1d449e1800a802300040028f5f1f2a3d5456e8f96800700141208035005e000a007c0052702086402f400d8d1a5c0400a4009a2324c6c8cd400180020d140298001803e00440198045000a006400e82910512003417082e300020124007934900c10006008800d003e0014170938500320144000934902a6086c2b081f7018e04da000c01f0022011400682e3029e08a43f087ad0f8a0b84002944b270a00cc067833b051201743ac97332dba0024ab0804300010186022841e801f001407a80412e8626ac49184cf0086224430087d90fc24b043e292bb04e2003c242400d80220a2400c801f0066011400283d302f604841748061054a0194033800d042e0a543cd80e080cf01141e894a4801b0114002804903765afc22c800d1399019600c804505120184152805100ca527c0994065803200141e9804506860a2403083dd158a19c476a4061800a4e041e98f4b19420d0c3ac97332dba2b12008c011068a0044029c2af04320014029938100bf4c5c37b4053803e01140028f4b00950046019801f008a001400c805305c20b8c0e0828f029e49fc14f8277045e1f843ef87c50f5a22bc19d85592ac2017ca4f821b001221b432c800101ea019c008868680032b1404e81e10002021202fc0190066014c14782770676558400282e30ab20b8493f801f008a053c11787e10f8a070402f80490082189c008813880bf5c440f08b8a801300240208ac480a70064019801f000a00b4029812100be086c147867b03e64fda02fc02d05d2007c029801d003200cc02282bd000a0a3c4c6814f027e018c13b8279139202540a4805709260184367809d2eaa000a01ec243013900d6002826104be3d649b38fb2805f00141208263239a4d9c890402b800a328200fc035000a007c9a48418803f00ac045803505c200bc01981e31a9200f4002817f037e1f7c45787d92582007c14880371bc200ec47e857d0cb6017cab0834d04ee09c4471405f800a3e3412a90e8807b0cec01ac0330056022c17d802f003e0014157817502924e0401e804f01ba10c4006975b09160ddc3ac80350ba2025c294854f058a23bc4b6403d8056022c019804f00be0e5c01e8e0880bf00ac0178033003e022c17d8005055e0b341e8814900be091c4c686a7018e0294037405f800a5afc4d7402f8056022c00f8033000a00bc170817f037e0d1419d8349060e1f7c00e80dd115e4e14a25806504ee5d6c1478e570eae1d6402e8973269224dc31184f70436017a032c0332ac20b743e4810b16b22b2caa0836f001100be015808b003e00cc00282fb02ea05240329381055e01a406e843102fe1c6413b975b06ee0a3c3ac805d005e147cbeb4069855e062a032c0330056022c17d81490296048400f82bd000a0b3498b83d1031602ec03082a502650186704879d00c10126002833880830014024402b800a00ac17082e3006601040f18d49009a4d2420e4041803e0abc00e802b05c60b84b948033000a004c19d80cf00ca1f2423f8acb083a4d2423e804117060dbc1f18b5880cb04b46c68ec92ac100ae002802b05d205ea030c92b003900ae00f82af0066001417d802b01fa052c030806500c600846d1895b099612cc40a826124c9019637582af003a124c1a185bb083a4a7403295612ea60cbc40a406584ee0892030c005270203f4375801d1a92018447780210916394480c402b80660bec090801f05a20b3407e814b0b7600ac01cd57d004100ae01582af000a0d0c562841d0072176488b829d131a029400a40619a9200841a180fd2ea1017e171896b095648cc8ec922307165c6a026c04d04aa055a026c0051d8d012603a82631c990106002809d2e3225cc020401f803e0d1400c403b800a3e5412a90ee806f0014775401f803e00cc07e401f8066006410f803b000a0ba4024804d0512017c9ce813d01ba10c400f895b222200dc1628d4880bf0064abe8021003d0136024801900760ba40bf83b100660014a18828f045e28ec3ef8821009a4e7409e80dd08620d3400f80052e920b6c03689ae809b012400c800504321bdc7a5801e809300640029316805f0014063807100ae1b3c1c9802e8083))) (q (ReplayFast.packedGroup 5 0x502c17880050639005e1478005000e4e04b948001055e23e413c807100ae1b3c04e8ac502765c0400d40158022001c001800b281600e2008c0070059000e000800705ea002c17b828d001e0a440018013071a00743bb8381073605241b686eb139e124c28582652f4e4d9c412881928dd003e1c68018800f00540088007001e002c000801f0042042400b4021aafa013200fc0050ab2004400a800b0a3e001419d9332802f1e2c17c40158022001c0078349000a15641478091002a0374000810905f20a3c048800b000a0d140b7816900aa050c00c8765006203bc13b8163274a084426d4015800a5d0c313823700990046003800f0022002c00a8001029236a417c4015801600040fe809f014236a410282f88023002c1478045009200140678345003209dc108400785d60044022832b001e0bb40038005051a49fc0bf822f0fb24b041df801905220a1c6a4802904aa010c022800506765872008c2eb000a0a3400783bf00320a44143927f05da053c11787d9258200cc00f400f8016003c3c5816f02d20bac1a2801911a20a3c35382a1004603ea007c01306560004002800f008a042441d817f04560cec1a4834505f21f6400e8019060e0db414683812582586c148828728c620a441280110051003e002800f084100464098034801f0d1400c8001000a4e1400782ed11f215640058da90016001493f898d044e1f649538291000a2dec07d949f08ce2b142a58481007a3f3a007c34500320cec00082f9050e002c6d380fa80070a1c001400b80020014007828d01a6002c17982f5011600447a5957d0042116422a83e7083e06bc59a40118002003c146800b05e6034c0638005046a012c9fb81430049002e00a800f051a0a2400580112afa042400b800506764a74429401780020014471803b1d9600dc56e8de08023002c00780c705120a34000800528c6005408482f902fe1a9c02b86cf0022027200ac00b000a1082005c00f000a011422c845507ce107c005828d008a012422a845901aa0a24000943706760d1494e801d003204146f680e506de06a2005d437009611dc005400f8002001400b801505ea022c0078420804b0694005400f802e001403e83e707d2000400b801505ea022c14780050036018c002800105ea022c0078f4a8037000417a82f3051e001402582af131a0a7c150827904f608d49fb81b7092a050c35384090dd9005600b8015004a013c01c801a804b001400a9431002e009cabe8021011605fc012822e801f003c00c4027800a0054a188287002e004ca31849300960a44157822707320e6c3ec87e125821eb40148975010e021402b847d004e) (q (ReplayFast.packedGroup 2 0x4c3bb850b070a03dc5ab8927122d00160028003008a001c000808b05ea0a34a18817f045e1f649608287001e0a44abe8007000a00a412f80091fdd000e00880150292052c005800328160bc40038001000a4e0402582af11f2005c144812900322b14418800d083a17640154019802a004c00580030022) (ReplayFast.packedGroup 0 0x380010006022c17b813105ea0db4005839b07020e641c6801d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38785 : (runProg 6 (evenMask 217) (s38785,get4 s38785 0) p38785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h40 h48 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z6982,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4636 u48 48),Z7722,(R u79 Z754 79)⟩,⟨(R u100 Z1797 100),Z5638,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2707 49),Z6282,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3727,(R Z7135 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨(R u86 Z1059 86),Z4843,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z5750,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z2977,Z6548,Z2977,Z2977⟩⟩,⟨⟨(R u88 Z382 88),Z3884,(R (R Z7390 u108 108) u118 118),(R u88 Z382 88)⟩,⟨Z1344,(R (R Z5158 u38 38) u106 106),Z1344,Z1344⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z5855,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3152 127),(R Z6688 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4338,Z7634,Z618⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5284 u38 38) u84 84),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6078,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3295 127),Z6833,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3602,Z7031,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4684,Z7747,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5678 u38 38),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6330 u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R Z7170 u118 118),(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z4874 u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,(R Z5804 u38 38),Z2122,Z2122⟩,⟨(R u63 Z3036 63),Z6571,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4016 u38 38),Z7431,(R u65 Z440 65)⟩,⟨Z1388,(R Z5176 u106 106),Z1388,Z1388⟩,⟨Z2344,Z5938,Z2344,Z2344⟩,⟨Z3197,Z6719,Z3197,Z3197⟩⟩,⟨⟨Z682,(R Z4456 u48 48),(R Z7655 u108 108),Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5307 u48 48) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z6871,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,Z7072,(R u1 Z42 1)⟩,⟨Z936,Z4732,(R (R Z7789 u108 108) u118 118),Z936⟩,⟨Z1911,(R Z5717 u38 38),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6440,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3813,Z7328,(R u86 Z276 86)⟩,⟨Z1248,(R Z5058 u84 84),Z1248,Z1248⟩,⟨Z2145,(R Z5821 u106 106),Z2145,Z2145⟩,⟨Z3085,(R Z6612 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z486 76),(R Z4156 u38 38),Z7467,(R u76 Z486 76)⟩,⟨Z1427,(R (R Z5218 u48 48) u84 84),Z1427,Z1427⟩,⟨Z2384,Z5994,Z2384,Z2384⟩,⟨(R u63 Z3235 63),Z6767,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z712,(R Z4520 u38 38),(R Z7679 u108 108),Z712⟩,⟨Z1645,(R Z5484 u48 48),Z1645,Z1645⟩,⟨(R u49 Z2598 49),(R Z6150 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6896 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3692,Z7117,(R u1 Z102 1)⟩,⟨(R u18 Z985 18),(R (R Z4780 u48 48) u84 84),Z7839,(R u18 Z985 18)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5734 u48 48) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2930 49),Z6492,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3861,Z7349,(R u15 Z317 15)⟩,⟨(R u90 Z1317 90),(R Z5129 u38 38),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2193,(R (R Z5839 u48 48) u106 106),Z2193,Z2193⟩,⟨Z3112,(R Z6668 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4211 u84 84),Z7587,(R u79 Z555 79)⟩,⟨Z1493,(R Z5257 u84 84),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),Z6814,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4590 u38 38),Z7696,(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5601 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),Z6248,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,Z6943,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3557,(R Z6987 u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4654 u106 106),(R Z7726 u108 108),(R u15 Z760 15)⟩,⟨(R u100 Z1801 100),(R Z5648 u48 48),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2738 113),(R Z6287 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3733,Z7151,(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4850 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2084,(R Z5791 u38 38),Z2084,Z2084⟩,⟨Z2992,Z6554,Z2992,Z2992⟩⟩,⟨⟨(R Z401 u104 104),Z3923,Z7394,(R Z401 u104 104)⟩,⟨Z1351,(R Z5163 u38 38),Z1351,Z1351⟩,⟨Z2317,(R Z5859 u48 48),Z2317,Z2317⟩,⟨(R u127 Z3163 127),(R Z6696 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4356 u48 48),Z7639,(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R Z5290 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2528 113),(R Z6083 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),(R Z6837 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,Z7053,(R u65 Z29 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R Z4696 u48 48),(R Z7757 u118 118),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1887,(R Z5688 u106 106),Z1887,Z1887⟩,⟨(R u63 Z2814 63),Z6340,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7295,(R u65 Z233 65)⟩,⟨Z1168,(R Z4879 u48 48),Z1168,Z1168⟩,⟨(R Z2131 u106 106),(R Z5808 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),(R Z6584 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4034 u48 48),Z7440,(R u65 Z449 65)⟩,⟨Z1393,Z5180,Z1393,Z1393⟩,⟨Z2354,Z5954,Z2354,Z2354⟩,⟨Z3209,Z6728,Z3209,Z3209⟩⟩,⟨⟨Z689,Z4470,Z7659,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2546 49),Z6124,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R (R Z6876 u108 108) u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,Z7097,(R u65 Z62 65)⟩,⟨(R Z964 u84 84),(R Z4759 u38 38),Z7795,(R Z964 u84 84)⟩,⟨Z1918,(R Z5722 u38 38),Z1918,Z1918⟩,⟨Z2859,Z6454,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z285 86),Z3823,Z7333,(R u86 Z285 86)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5064 u38 38) u84 84),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2149,Z5825,Z2149,Z2149⟩,⟨Z3091,Z6620,Z3091,Z3091⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4168,(R Z7486 u118 118),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5239 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2394,Z6006,Z2394,Z2394⟩,⟨(R u63 Z3242 63),Z6775,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z717,(R Z4528 u106 106),(R Z7683 u118 118),Z717⟩,⟨Z1659,(R Z5492 u106 106),Z1659,Z1659⟩,⟨Z2619,Z6156,Z2619,Z2619⟩,⟨Z3425,Z6917,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,Z7122,(R u65 Z116 65)⟩,⟨Z1023,Z4802,(R Z7843 u108 108),Z1023⟩,⟨(R u40 Z1978 40),Z5738,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),(R Z6514 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3866,Z7356,(R u79 Z335 79)⟩,⟨(R u90 Z1324 90),Z5135,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2212,(R (R Z5843 u48 48) u106 106),Z2212,Z2212⟩,⟨(R Z3120 u108 108),(R Z6674 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4230 u84 84),(R Z7595 u118 118),(R u76 Z594 76)⟩,⟨Z1497,(R Z5262 u84 84),Z1497,Z1497⟩,⟨(R (R Z2501 u104 104) u108 108),Z6030,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),Z6819,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4600 u38 38),Z7701,(R u79 Z742 79)⟩,⟨(R u100 Z1751 100),Z5605,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2678,Z6254,Z2678,Z2678⟩,⟨Z3508,Z6968,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R Z6996 u108 108),(R u1 Z16 1)⟩,⟨(R u79 Z786 79),(R Z4662 u106 106),(R Z7730 u118 118),(R u79 Z786 79)⟩,⟨(R u100 Z1848 100),(R Z5656 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),Z6292,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3739,(R Z7161 u118 118),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1129,(R Z4855 u48 48),Z1129,Z1129⟩,⟨Z2096,(R Z5795 u38 38),Z2096,Z2096⟩,⟨(R u90 Z3006 90),Z6559,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z415 1),Z3978,Z7412,(R u1 Z415 1)⟩,⟨Z1361,Z5167,Z1361,Z1361⟩,⟨Z2327,(R Z5865 u48 48),Z2327,Z2327⟩,⟨Z3175,(R Z6704 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z648 79),Z4422,Z7643,(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),(R (R Z5297 u84 84) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2532 113),Z6092,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,Z6844,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7062,(R u65 Z34 65)⟩,⟨Z917,(R Z4712 u48 48),(R (R Z7761 u108 108) u118 118),Z917⟩,⟨(R Z1896 u38 38),(R Z5694 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),Z6347,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z244,Z3793,Z7301,Z244⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4886 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2137,(R (R Z5812 u38 38) u48 48),Z2137,Z2137⟩,⟨(R u127 Z3061 127),Z6592,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4046,Z7444,Z459⟩,⟨Z1403,(R Z5189 u48 48),Z1403,Z1403⟩,⟨(R (R Z2369 u38 38) u48 48),Z5966,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3222,Z6737,Z3222,Z3222⟩⟩,⟨⟨Z693,Z4494,(R Z7665 u118 118),Z693⟩,⟨Z1606,(R Z5455 u38 38),Z1606,Z1606⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6132,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3372,Z6880,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z7107,(R u65 Z68 65)⟩,⟨Z969,Z4765,(R Z7809 u108 108),Z969⟩,⟨Z1923,Z5726,Z1923,Z1923⟩,⟨(R Z2881 u24 24),(R Z6474 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z291,Z3842,(R Z7338 u108 108),Z291⟩,⟨(R u90 Z1265 90),(R Z5071 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,Z5829,Z2153,Z2153⟩,⟨Z3095,Z6628,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R Z7573 u108 108),(R u15 Z531 15)⟩,⟨Z1464,(R Z5244 u84 84),Z1464,Z1464⟩,⟨Z2398,(R Z6011 u108 108),Z2398,Z2398⟩,⟨(R u127 Z3250 127),Z6781,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R Z4538 u48 48),(R Z7687 u118 118),Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5504 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6164 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z6922,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3708,(R Z7126 u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4826,(R Z7847 u108 108),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2016,Z5742,Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R Z6526 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3875,Z7361,(R u79 Z344 79)⟩,⟨(R u90 Z1333 90),(R Z5141 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2236 u108 108),(R (R Z5847 u48 48) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,(R Z6678 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z605 76),(R Z4250 u84 84),Z7622,(R u76 Z605 76)⟩,⟨Z1504,(R Z5266 u84 84),Z1504,Z1504⟩,⟨(R (R Z2505 u104 104) u108 108),Z6040,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3268 63),(R Z6824 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4610 u38 38),(R Z7707 u108 108),(R u79 Z746 79)⟩,⟨Z1782,Z5626,Z1782,Z1782⟩,⟨(R u100 Z2685 100),Z6262,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7027 u108 108),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4671 u106 106),Z7740,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5660,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2774 u38 38),Z6311,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3747,(R (R Z7165 u108 108) u118 118),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R Z4868 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,(R (R Z5799 u38 38) u106 106),Z2107,Z2107⟩,⟨(R u63 Z3019 63),(R Z6564 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4006,Z7424,(R u1 Z424 1)⟩,⟨Z1370,(R Z5172 u106 106),Z1370,Z1370⟩,⟨Z2338,(R Z5871 u48 48),Z2338,Z2338⟩,⟨Z3190,(R Z6711 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),Z4438,Z7649,(R u79 Z659 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5302 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2537 113),Z6098,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3323,Z6859,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3637,(R Z7066 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z925,(R Z4720 u48 48),Z7767,Z925⟩,⟨Z1901,(R Z5704 u48 48),Z1901,Z1901⟩,⟨(R u127 Z2840 127),Z6412,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3799,Z7306,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4894 u48 48),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2141,(R Z5817 u106 106),Z2141,Z2141⟩,⟨Z3071,Z6600,Z3071,Z3071⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4138,(R Z7451 u118 118),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5213 u38 38) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2377,Z5986,Z2377,Z2377⟩,⟨(R Z3227 u118 118),Z6744,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z704,Z4506,Z7675,Z704⟩,⟨Z1629,(R Z5460 u48 48),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6140,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z6885,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7113 u108 108),(R u1 Z89 1)⟩,⟨Z978,(R Z4773 u84 84),(R Z7833 u108 108),Z978⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨Z2912,(R Z6486 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z300,Z3854,Z7342,Z300⟩,⟨Z1273,(R Z5098 u48 48),Z1273,Z1273⟩,⟨Z2161,(R Z5833 u48 48),Z2161,Z2161⟩,⟨Z3101,Z6660,Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4194 u84 84),Z7577,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1482,(R (R Z5251 u84 84) u106 106),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6019,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z6790,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4546,(R Z7692 u108 108),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6234,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,Z6931,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z7131,Z139⟩,⟨(R u86 Z1052 86),Z4833,(R Z7851 u118 118),(R u86 Z1052 86)⟩,⟨(R Z2028 u104 104),Z5746,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6539,Z2965,Z2965⟩⟩,⟨⟨(R u40 Z357 40),Z3880,Z7385,(R u40 Z357 40)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5145,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2241,(R Z5851 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3137 63),(R (R Z6683 u108 108) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4326,(R Z7630 u118 118),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5279 u38 38) u84 84),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2514 49),Z6064,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z6828,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4620 u38 38),(R Z7718 u108 108),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R Z5633 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2700,(R Z6274 u108 108),Z2700,Z2700⟩,⟨Z3525,Z6978,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3542,Z6983,(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4642,(R Z7723 u108 108),(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),(R Z5639 u48 48),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2713 49),Z6283,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z164 u36 36),Z3729,Z7136,(R Z164 u36 36)⟩,⟨Z1063,(R Z4845 u48 48),Z1063,Z1063⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5751,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R Z2987 u26 26),(R Z6550 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z390,Z3885,(R Z7391 u108 108),Z390⟩,⟨Z1345,(R Z5159 u38 38),Z1345,Z1345⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z5856,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3153 127),Z6691,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4342 u106 106),Z7635,(R u15 Z620 15)⟩,⟨(R u90 Z1532 90),(R (R Z5285 u84 84) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2525 113),Z6079,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),(R Z6834 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R Z7034 u118 118),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4688,(R Z7754 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z5679 u38 38),Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6332 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z7171,(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z4875 u38 38),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2125,(R Z5805 u38 38),Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6572,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4022 u106 106),(R Z7432 u118 118),(R u65 Z441 65)⟩,⟨Z1389,(R Z5177 u106 106),Z1389,Z1389⟩,⟨Z2345,Z5939,Z2345,Z2345⟩,⟨Z3198,Z6720,Z3198,Z3198⟩⟩,⟨⟨Z683,Z4458,Z7656,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5308 u48 48) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),Z6112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z6873,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3645,Z7079,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z940 u17 17),(R Z4751 u84 84),(R Z7790 u108 108),(R Z940 u17 17)⟩,⟨Z1912,(R (R Z5718 u38 38) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z6444 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3814,(R Z7330 u118 118),(R u86 Z281 86)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5060 u84 84),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2146,(R Z5822 u106 106),Z2146,Z2146⟩,⟨Z3086,Z6615,Z3086,Z3086⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4158,(R Z7479 u108 108),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u76 Z1430 76),(R Z5221 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2388,Z5996,Z2388,Z2388⟩,⟨(R u63 Z3237 63),Z6768,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z713,Z4522,(R (R Z7680 u108 108) u118 118),Z713⟩,⟨(R u88 Z1649 88),(R Z5488 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2607 49),(R Z6151 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3417,Z6897,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,Z7118,(R u1 Z104 1)⟩,⟨(R u18 Z986 18),(R Z4781 u84 84),(R Z7840 u118 118),(R u18 Z986 18)⟩,⟨(R Z1975 u118 118),(R Z5735 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u49 Z2932 49),Z6494,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3862,Z7350,(R u15 Z320 15)⟩,⟨(R u90 Z1318 90),Z5130,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2197,(R Z5840 u106 106),Z2197,Z2197⟩,⟨Z3115,Z6670,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4218 u38 38) u84 84),Z7588,(R u79 Z556 79)⟩,⟨Z1494,(R (R Z5259 u38 38) u84 84),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6026,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),Z6815,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4592 u38 38),Z7697,(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5602,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2670 u36 36),Z6250,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3496,Z6959,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3559,Z6988,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R (R Z4658 u48 48) u106 106),Z7727,(R u15 Z761 15)⟩,⟨Z1808,(R Z5649 u48 48),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6288 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3735,(R Z7158 u108 108),(R u100 Z174 100)⟩,⟨(R u86 Z1110 86),(R Z4852 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2086,(R (R Z5792 u38 38) u48 48),Z2086,Z2086⟩,⟨(R u90 Z2995 90),Z6555,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z406,Z3931,(R Z7395 u118 118),Z406⟩,⟨Z1355,(R Z5164 u38 38),Z1355,Z1355⟩,⟨Z2318,Z5860,Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z6699,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4358,Z7640,(R u79 Z645 79)⟩,⟨Z1536,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2529 113),(R Z6084 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3300 127),Z6838,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,Z7056,(R u65 Z30 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4702,Z7758,(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1892 u38 38),(R (R Z5689 u48 48) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6343 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7296,(R u65 Z237 65)⟩,⟨Z1174,(R Z4883 u106 106),Z1174,Z1174⟩,⟨(R Z2133 u106 106),(R Z5809 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),Z6587,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4036 u48 48),Z7441,(R u65 Z450 65)⟩,⟨Z1394,(R Z5183 u48 48),Z1394,Z1394⟩,⟨Z2355,Z5955,Z2355,Z2355⟩,⟨Z3210,(R Z6729 u118 118),Z3210,Z3210⟩⟩,⟨⟨Z690,Z4472,(R Z7662 u108 108),Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),Z6126,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3353,(R Z6877 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,Z7098,(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R Z4761 u106 106),(R Z7796 u118 118),(R Z965 u84 84)⟩,⟨Z1919,(R Z5723 u38 38),Z1919,Z1919⟩,⟨(R u40 Z2862 40),Z6456,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u86 Z287 86),Z3829,Z7334,(R u86 Z287 86)⟩,⟨(R Z1261 u17 17),(R (R Z5066 u84 84) u106 106),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2150,Z5826,Z2150,Z2150⟩,⟨Z3092,(R Z6623 u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4170,Z7487,(R u90 (R u76 Z499 76) 90)⟩,⟨(R u76 Z1439 76),(R (R Z5240 u84 84) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2395 u106 106),Z6007,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3247 63),Z6776,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,Z4532,Z7684,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6159,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R Z7123 u108 108),(R u65 Z117 65)⟩,⟨Z1037,(R Z4804 u38 38),(R (R Z7844 u108 108) u118 118),Z1037⟩,⟨(R u40 Z1980 40),(R Z5739 u48 48),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2947 113),Z6519,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3868,(R Z7357 u108 108),(R u79 Z340 79)⟩,⟨(R u90 Z1326 90),Z5136,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2215,(R Z5844 u106 106),Z2215,Z2215⟩,⟨(R Z3121 u108 108),(R Z6675 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4234 u84 84),Z7596,(R u76 Z599 76)⟩,⟨Z1499,(R Z5263 u84 84),Z1499,Z1499⟩,⟨(R (R Z2502 u104 104) u108 108),Z6031,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3264,Z6820,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4604 u38 38),Z7702,(R u79 Z743 79)⟩,⟨(R u100 Z1754 100),Z5607,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2679 100),Z6256,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3510,Z6970,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3575,Z6998,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z787 79),(R Z4666 u106 106),Z7731,(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),Z5657,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2750 u118 118),Z6302,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z194,Z3741,Z7162,Z194⟩,⟨Z1141,Z4856,Z1141,Z1141⟩,⟨Z2102,(R (R Z5796 u38 38) u106 106),Z2102,Z2102⟩,⟨(R u90 Z3009 90),Z6560,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3982 u84 84),Z7420,(R u1 Z420 1)⟩,⟨Z1364,(R Z5168 u48 48),Z1364,Z1364⟩,⟨Z2328,Z5866,Z2328,Z2328⟩,⟨Z3177,Z6707,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z656 79),Z4426,Z7646,(R u79 Z656 79)⟩,⟨(R u86 Z1540 86),(R Z5298 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2533 113),(R Z6094 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z6845,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7063 u108 108),Z35⟩,⟨Z922,(R Z4714 u48 48),(R Z7762 u108 108),Z922⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6348,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3794,Z7303,Z247⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4887 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2138,(R (R Z5813 u38 38) u48 48),Z2138,Z2138⟩,⟨(R u127 Z3062 127),(R Z6595 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z477,(R Z4122 u84 84),Z7445,Z477⟩,⟨Z1412,Z5190,Z1412,Z1412⟩,⟨(R (R Z2372 u38 38) u48 48),Z5968,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R Z3224 u118 118),Z6738,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z694,(R Z4498 u48 48),Z7666,Z694⟩,⟨Z1619,(R Z5457 u106 106),Z1619,Z1619⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6135,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3375,(R Z6881 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,Z7108,(R u65 Z70 65)⟩,⟨(R u18 Z972 18),Z4767,(R (R Z7810 u108 108) u118 118),(R u18 Z972 18)⟩,⟨Z1955,Z5727,Z1955,Z1955⟩,⟨(R u88 Z2892 88),(R Z6476 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z292 86),Z3847,Z7339,(R u86 Z292 86)⟩,⟨(R u90 Z1267 90),(R Z5072 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2154,Z5830,Z2154,Z2154⟩,⟨Z3096,(R Z6654 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z536 u12 12),Z4182,Z7574,(R Z536 u12 12)⟩,⟨Z1465,(R Z5246 u84 84),Z1465,Z1465⟩,⟨(R Z2399 u106 106),(R Z6012 u108 108),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3251 127),Z6782,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,(R Z4540 u48 48),Z7688,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5505 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6166,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z6927 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3710,Z7127,(R u65 Z128 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4827,(R (R Z7848 u108 108) u118 118),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z5743 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6535,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3876,Z7371,(R u79 Z346 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5142,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2237 u108 108),(R (R Z5848 u48 48) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6679 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4251 u84 84),(R Z7623 u108 108),(R u76 Z608 76)⟩,⟨Z1510,(R Z5267 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6054,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6825,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4611 u38 38),Z7708,(R u79 Z747 79)⟩,⟨Z1783,Z5627,Z1783,Z1783⟩,⟨(R u100 Z2687 100),Z6264,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3521,Z6974,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7028 u108 108),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4676,(R Z7743 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5661,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2775 u22 22),Z6312,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3749,(R Z7166 u108 108),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),(R (R Z4869 u38 38) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,(R (R Z5800 u38 38) u106 106),Z2108,Z2108⟩,⟨(R u63 Z3023 63),Z6566,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4007,Z7426,(R u1 Z426 1)⟩,⟨Z1375,(R Z5173 u106 106),Z1375,Z1375⟩,⟨Z2339,Z5872,Z2339,Z2339⟩,⟨Z3194,(R Z6712 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z660 79),(R Z4444 u106 106),(R Z7650 u118 118),(R u79 Z660 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5303 u48 48) u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2538 113),Z6099,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z6860,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7067,(R u1 Z39 1)⟩,⟨Z926,Z4722,(R Z7768 u118 118),Z926⟩,⟨Z1905,Z5705,Z1905,Z1905⟩,⟨(R u127 Z2841 127),Z6416,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3800,Z7321,(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4899 u48 48),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2142,(R Z5818 u106 106),Z2142,Z2142⟩,⟨Z3075,Z6608,Z3075,Z3075⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4142,Z7452,(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5214 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2378,Z5990,Z2378,Z2378⟩,⟨(R Z3228 u118 118),Z6745,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z706,Z4510,(R Z7676 u118 118),Z706⟩,⟨(R Z1630 u24 24),Z5461,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6146,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3392,Z6889,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,Z7114,(R u1 Z90 1)⟩,⟨Z979,(R (R Z4775 u38 38) u84 84),(R Z7834 u108 108),Z979⟩,⟨(R (R Z1971 u104 104) u118 118),Z5731,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6488 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,Z7343,(R u15 Z308 15)⟩,⟨Z1280,Z5115,Z1280,Z1280⟩,⟨Z2162,(R Z5834 u48 48),Z2162,Z2162⟩,⟨Z3106,Z6663,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4202 u84 84),Z7578,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1490,(R Z5253 u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6020,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),Z6806,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4548,Z7693,(R u15 Z730 15)⟩,⟨Z1712,Z5597,Z1712,Z1712⟩,⟨Z2645,Z6242,Z2645,Z2645⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R Z7132 u108 108),Z141⟩,⟨(R u86 Z1053 86),Z4836,(R Z7852 u118 118),(R u86 Z1053 86)⟩,⟨Z2029,(R Z5747 u48 48),Z2029,Z2029⟩,⟨Z2966,Z6540,Z2966,Z2966⟩⟩,⟨⟨(R u40 Z366 40),Z3881,Z7387,(R u40 Z366 40)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5146,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2245,(R Z5852 u106 106),Z2245,Z2245⟩,⟨(R u63 Z3138 63),(R (R Z6684 u108 108) u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4328,Z7631,(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5281 u38 38) u48 48) u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),Z6067,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z6829,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4622 u106 106),Z7719,(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R (R Z5634 u48 48) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6276 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,Z6979,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z6984,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4646,(R Z7724 u108 108),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),(R Z5643 u48 48),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2718 49),Z6284,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3730,(R Z7140 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨Z1075,Z4846,Z1075,Z1075⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z5752,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R Z2989 u26 26),(R Z6551 u108 108),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u88 Z391 88),Z3886,Z7392,(R u88 Z391 88)⟩,⟨Z1349,(R (R Z5161 u38 38) u48 48),Z1349,Z1349⟩,⟨Z2295,(R Z5857 u48 48),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6692,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4350,Z7637,(R u15 Z621 15)⟩,⟨(R u90 Z1533 90),(R Z5286 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2526 113),Z6080,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3297 127),Z6835,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,Z7035,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4692,Z7755,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,(R Z5683 u48 48),Z1885,Z1885⟩,⟨Z2806,Z6336,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R Z7172 u118 118),(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R Z4876 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2128,(R Z5806 u38 38),Z2128,Z2128⟩,⟨(R u127 Z3045 127),Z6580,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4023 u106 106),Z7434,(R u65 Z446 65)⟩,⟨Z1390,Z5178,Z1390,Z1390⟩,⟨Z2347,(R Z5947 u118 118),Z2347,Z2347⟩,⟨Z3200,Z6721,Z3200,Z3200⟩⟩,⟨⟨Z685,Z4462,Z7657,Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5309 u48 48) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2544 49),Z6120,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3342,(R Z6874 u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,Z7081,(R u1 Z44 1)⟩,⟨(R Z941 u17 17),Z4756,Z7793,(R Z941 u17 17)⟩,⟨Z1913,(R Z5719 u38 38),Z1913,Z1913⟩,⟨(R u127 Z2852 127),Z6446,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z282,Z3816,Z7331,Z282⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z5061 u84 84),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2147,Z5823,Z2147,Z2147⟩,⟨Z3087,Z6616,Z3087,Z3087⟩⟩,⟨⟨(R u90 Z491 90),(R Z4162 u106 106),(R Z7480 u108 108),(R u90 Z491 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5235 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2389,Z5998,Z2389,Z2389⟩,⟨(R u63 Z3238 63),Z6769,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,Z4524,(R Z7681 u108 108),Z715⟩,⟨(R u88 Z1650 88),(R Z5489 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2609 49),(R Z6152 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,Z6898,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z113,Z3696,Z7119,Z113⟩,⟨Z990,(R Z4782 u84 84),Z7841,Z990⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5736 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2940 113),Z6495,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R Z7351 u118 118),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),(R Z5131 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2205,(R Z5841 u106 106),Z2205,Z2205⟩,⟨(R Z3118 u108 108),Z6671,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4222 u84 84),Z7591,(R u79 Z557 79)⟩,⟨Z1495,(R Z5260 u84 84),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6027,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z6817,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4594 u38 38) u106 106),Z7699,(R u15 Z738 15)⟩,⟨(R Z1737 u38 38),Z5603,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2671 u36 36),Z6251,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3498,Z6961,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3560,Z6989,(R u1 Z11 1)⟩,⟨(R u15 Z766 15),(R (R Z4659 u48 48) u106 106),(R Z7728 u118 118),(R u15 Z766 15)⟩,⟨Z1817,(R Z5654 u38 38),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6290,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3737,Z7159,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4853,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2093,(R Z5793 u38 38),Z2093,Z2093⟩,⟨(R u90 Z2998 90),Z6556,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3947 u106 106),Z7396,(R u1 Z408 1)⟩,⟨Z1356,(R Z5165 u106 106),Z1356,Z1356⟩,⟨Z2319,(R Z5863 u48 48),Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6700,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4362,(R Z7641 u118 118),(R u79 Z646 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5295 u84 84) u106 106),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2530 113),Z6088,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3316,Z6842,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,Z7057,(R u65 Z31 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z4706,(R Z7759 u108 108),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R Z1893 u38 38),(R Z5692 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6344 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3787,Z7297,(R u65 Z238 65)⟩,⟨Z1181,(R Z4884 u106 106),Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R Z5810 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R Z7442 u118 118),(R u65 Z452 65)⟩,⟨Z1399,(R Z5187 u48 48),Z1399,Z1399⟩,⟨Z2358,Z5958,Z2358,Z2358⟩,⟨Z3215,Z6732,Z3215,Z3215⟩⟩,⟨⟨Z691,(R Z4480 u38 38),Z7663,Z691⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5450 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6130,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3357,Z6878,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3663,Z7101,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),Z4762,Z7805,(R Z966 u84 84)⟩,⟨Z1920,(R Z5724 u38 38),Z1920,Z1920⟩,⟨(R u40 Z2871 40),Z6460,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u86 Z289 86),Z3830,Z7335,(R u86 Z289 86)⟩,⟨(R u90 Z1262 90),(R (R Z5069 u48 48) u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2151,Z5827,Z2151,Z2151⟩,⟨Z3093,(R Z6624 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z512,(R Z4174 u48 48),(R Z7488 u118 118),Z512⟩,⟨Z1447,(R Z5241 u84 84),Z1447,Z1447⟩,⟨(R Z2396 u106 106),Z6008,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6777 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,Z4534,(R Z7685 u118 118),Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5495 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6160,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,Z6920,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,Z7124,(R u65 Z118 65)⟩,⟨Z1038,(R Z4806 u106 106),(R Z7845 u108 108),Z1038⟩,⟨Z2003,Z5740,Z2003,Z2003⟩,⟨(R u113 Z2952 113),Z6523,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3873,Z7359,(R u79 Z341 79)⟩,⟨(R u90 Z1327 90),(R Z5139 u38 38),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2229,(R Z5845 u106 106),Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R Z6676 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4238 u48 48) u84 84),Z7604,(R u76 Z602 76)⟩,⟨Z1500,(R (R Z5264 u48 48) u84 84),Z1500,Z1500⟩,⟨(R Z2503 u108 108),Z6032,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3265 63),Z6821,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4606 u38 38) u48 48),(R Z7703 u118 118),(R u79 Z744 79)⟩,⟨(R Z1763 u106 106),(R (R Z5621 u38 38) u48 48),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u100 Z2681 100),Z6258,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3512,Z6971,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z6999 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z788 79),(R Z4668 u106 106),Z7733,(R u79 Z788 79)⟩,⟨(R u100 Z1860 100),Z5658,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2755,Z6304,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z199 1),Z3745,(R Z7163 u108 108),(R u1 Z199 1)⟩,⟨Z1142,Z4857,Z1142,Z1142⟩,⟨Z2104,(R (R Z5797 u38 38) u106 106),Z2104,Z2104⟩,⟨(R Z3012 u106 106),(R Z6562 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z421 1),Z3990,Z7422,(R u1 Z421 1)⟩,⟨Z1366,Z5170,Z1366,Z1366⟩,⟨Z2329,(R Z5869 u48 48),Z2329,Z2329⟩,⟨Z3182,Z6708,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z657 79),Z4428,(R Z7647 u108 108),(R u79 Z657 79)⟩,⟨(R u86 Z1541 86),(R (R Z5299 u48 48) u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2534 113),(R Z6095 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,(R Z6846 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7064,(R u1 Z36 1)⟩,⟨Z923,(R Z4716 u48 48),Z7765,Z923⟩,⟨Z1899,(R Z5702 u48 48),Z1899,Z1899⟩,⟨(R u127 Z2834 127),Z6402,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3795,Z7304,Z258⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4888 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2139,(R Z5814 u38 38),Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R Z6596 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4123 u84 84),(R Z7448 u108 108),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5191,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R (R Z2374 u38 38) u48 48),Z5972,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R Z3225 u118 118),Z6742,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z695,(R Z4500 u48 48),(R Z7673 u108 108),Z695⟩,⟨(R Z1627 u24 24),Z5458,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),Z6136,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,Z6882,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3670,Z7109,(R Z87 u82 82)⟩,⟨(R u18 Z973 18),(R Z4769 u84 84),Z7816,(R u18 Z973 18)⟩,⟨Z1957,(R Z5728 u48 48),Z1957,Z1957⟩,⟨(R u88 Z2903 88),Z6478,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z293 86),Z3848,Z7340,(R u86 Z293 86)⟩,⟨(R u90 Z1268 90),Z5090,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,Z5831,Z2155,Z2155⟩,⟨Z3097,(R Z6655 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4184,Z7575,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,(R Z5247 u84 84),Z1470,Z1470⟩,⟨(R Z2400 u106 106),Z6015,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3252 127),Z6783,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,Z4542,Z7689,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5587,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6167,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z6929,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7128,(R u65 Z129 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4829 u38 38),(R Z7849 u118 118),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),Z5744,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),Z6536,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3878,Z7374,Z349⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5143,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2238 u108 108),(R (R Z5849 u48 48) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6680 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4318,(R Z7626 u108 108),(R u76 Z612 76)⟩,⟨Z1516,(R (R Z5277 u38 38) u84 84),Z1516,Z1516⟩,⟨(R u49 Z2510 49),Z6062,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4612 u38 38),Z7709,(R u79 Z748 79)⟩,⟨Z1785,(R Z5628 u48 48),Z1785,Z1785⟩,⟨(R u100 Z2690 100),Z6270,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3522,Z6976,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7029 u108 108) u118 118),(R u65 Z23 65)⟩,⟨(R u79 Z793 79),(R Z4678 u48 48),Z7745,(R u79 Z793 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5673 u38 38) u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6316,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7167,(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R (R Z4872 u38 38) u48 48),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,(R (R Z5801 u38 38) u106 106),Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6567,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4008,(R Z7429 u108 108),(R u65 Z434 65)⟩,⟨Z1376,(R (R Z5174 u48 48) u106 106),Z1376,Z1376⟩,⟨Z2342,Z5915,Z2342,Z2342⟩,⟨Z3195,Z6713,Z3195,Z3195⟩⟩,⟨⟨Z669,Z4450,Z7651,Z669⟩,⟨(R u86 Z1546 86),(R Z5304 u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2540 113),Z6100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z6869 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7070,(R u1 Z40 1)⟩,⟨Z934,Z4726,Z7783,Z934⟩,⟨Z1906,Z5706,Z1906,Z1906⟩,⟨(R u127 Z2846 127),(R Z6430 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3810,Z7322,(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R Z4900 u48 48),Z1235,Z1235⟩,⟨Z2143,(R (R Z5819 u48 48) u106 106),Z2143,Z2143⟩,⟨Z3079,(R Z6610 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R Z484 u26 26),Z4146,(R Z7463 u108 108),(R Z484 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5216 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2382,Z5991,Z2382,Z2382⟩,⟨(R Z3229 u118 118),Z6747,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z707,Z4511,Z7677,Z707⟩,⟨(R Z1631 u24 24),(R (R Z5477 u38 38) u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6147,Z2594,Z2594⟩,⟨Z3395,Z6890,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7115,(R u1 Z91 1)⟩,⟨Z980,(R (R Z4777 u84 84) u106 106),(R (R Z7835 u108 108) u118 118),Z980⟩,⟨(R Z1972 u104 104),(R Z5732 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),Z6490,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3859,Z7344,(R u15 Z309 15)⟩,⟨Z1287,Z5116,Z1287,Z1287⟩,⟨Z2189,Z5837,Z2189,Z2189⟩,⟨Z3108,Z6664,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),(R Z4206 u84 84),Z7582,(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5254 u48 48) u84 84),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),Z6807,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4550,Z7694,(R u15 Z731 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5599 u38 38),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,Z6244,Z2647,Z2647⟩,⟨Z3491,Z6935,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z153,Z3725,Z7133,Z153⟩,⟨(R u86 Z1057 86),Z4838,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2040 40),(R Z5748 u48 48),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2968,Z6546,Z2968,Z2968⟩⟩,⟨⟨(R u40 Z368 40),Z3882,(R Z7388 u108 108),(R u40 Z368 40)⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5853 u48 48),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u63 Z3140 63),(R Z6686 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4334 u38 38),(R Z7632 u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨(R u90 Z1527 90),(R (R Z5282 u38 38) u84 84),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2518 49),Z6068,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),Z6830,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4628,Z7720,(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R Z5636 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6278,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3538,(R Z6980 u118 118),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3553,Z6986,(R u1 Z7 1)⟩,⟨Z758,(R Z4652 u106 106),(R (R Z7725 u108 108) u118 118),Z758⟩,⟨(R u100 Z1800 100),Z5644,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2719 49),(R Z6286 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3732,Z7144,(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4848,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2083,(R (R Z5789 u38 38) u106 106),Z2083,Z2083⟩,⟨(R Z2990 u26 26),(R Z6552 u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u88 Z393 88),Z3915,(R Z7393 u118 118),(R u88 Z393 88)⟩,⟨Z1350,(R Z5162 u38 38),Z1350,Z1350⟩,⟨Z2300,(R Z5858 u48 48),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6695 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4354 u48 48),(R Z7638 u108 108),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R (R Z5288 u48 48) u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2527 113),(R Z6082 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3298 127),Z6836,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R Z7036 u118 118),(R u65 Z28 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z4694 u48 48),Z7756,(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1886,Z5686,Z1886,Z1886⟩,⟨(R u63 Z2811 63),Z6339,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7294,(R u65 Z232 65)⟩,⟨Z1167,Z4877,Z1167,Z1167⟩,⟨(R Z2130 u106 106),(R (R Z5807 u38 38) u48 48),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),(R Z6583 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,(R Z7439 u108 108),(R u65 Z447 65)⟩,⟨Z1392,(R Z5179 u48 48),Z1392,Z1392⟩,⟨Z2348,Z5951,Z2348,Z2348⟩,⟨Z3201,Z6727,Z3201,Z3201⟩⟩,⟨⟨Z688,Z4466,(R Z7658 u118 118),Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6122,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3351,(R Z6875 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3649,Z7096,(R u18 (R u1 Z45 1) 18)⟩,⟨Z960,Z4757,(R Z7794 u118 118),Z960⟩,⟨Z1917,(R (R Z5721 u38 38) u48 48),Z1917,Z1917⟩,⟨Z2855,Z6448,Z2855,Z2855⟩⟩,⟨⟨(R u86 Z283 86),Z3817,Z7332,(R u86 Z283 86)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5062 u84 84),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2148,(R Z5824 u48 48),Z2148,Z2148⟩,⟨Z3088,Z6619,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z496 76),(R Z4164 u106 106),Z7483,(R u76 Z496 76)⟩,⟨(R u90 Z1433 90),(R (R Z5238 u38 38) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2390,Z6000,Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R Z6774 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z716,(R Z4526 u106 106),Z7682,Z716⟩,⟨Z1655,(R (R Z5490 u48 48) u106 106),Z1655,Z1655⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z6900,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,Z7120,(R u65 Z115 65)⟩,⟨(R Z995 u24 24),(R Z4783 u84 84),(R Z7842 u118 118),(R Z995 u24 24)⟩,⟨Z1977,(R Z5737 u106 106),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6500,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,Z7352,(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),(R Z5134 u48 48),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2210,(R Z5842 u106 106),Z2210,Z2210⟩,⟨Z3119,Z6672,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z593 76),(R Z4224 u84 84),(R Z7592 u108 108),(R u76 Z593 76)⟩,⟨Z1496,(R (R Z5261 u84 84) u106 106),Z1496,Z1496⟩,⟨Z2496,Z6028,Z2496,Z2496⟩,⟨(R u127 Z3261 127),Z6818,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4596 u38 38) u106 106),(R Z7700 u108 108),(R u15 Z741 15)⟩,⟨(R u100 Z1750 100),(R Z5604 u48 48),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2673 u36 36),Z6252,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,Z6967,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R Z6990 u118 118),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z4660 u48 48) u106 106),Z7729,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1847 100),Z5655,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2744 113),Z6291,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3738,Z7160,(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4854,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2095,(R Z5794 u38 38),Z2095,Z2095⟩,⟨(R u90 Z3004 90),Z6558,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3959 u48 48),(R Z7397 u118 118),(R u1 Z414 1)⟩,⟨Z1357,Z5166,Z1357,Z1357⟩,⟨Z2326,(R Z5864 u48 48),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R Z6703 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4366,Z7642,(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),(R (R Z5296 u84 84) u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2531 113),Z6091,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z6843 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7058,(R u65 Z32 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z4710 u48 48),(R Z7760 u108 108),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z5693,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2823 63),Z6346,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3792,Z7299,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4885 u48 48) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2135,(R (R Z5811 u38 38) u48 48),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6591,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4042,Z7443,Z455⟩,⟨Z1401,(R Z5188 u48 48),Z1401,Z1401⟩,⟨Z2367,Z5959,Z2367,Z2367⟩,⟨Z3219,Z6736,Z3219,Z3219⟩⟩,⟨⟨Z692,(R Z4486 u106 106),Z7664,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5453,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6131,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z6879 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,Z7106,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4764 u48 48),(R Z7808 u108 108),(R Z967 u84 84)⟩,⟨Z1922,(R Z5725 u106 106),Z1922,Z1922⟩,⟨(R u40 Z2873 40),Z6470,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u86 Z290 86),Z3831,Z7337,(R u86 Z290 86)⟩,⟨(R u90 Z1264 90),(R Z5070 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2152,(R Z5828 u48 48),Z2152,Z2152⟩,⟨Z3094,Z6627,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z530 15),(R Z4176 u48 48),Z7568,(R u15 Z530 15)⟩,⟨Z1452,(R (R Z5243 u48 48) u84 84),Z1452,Z1452⟩,⟨(R Z2397 u106 106),(R Z6010 u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3249 127),Z6778,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4536,Z7686,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5499 u48 48),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6163 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z6921,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,Z7125,(R u65 Z126 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z4809 u48 48),(R (R Z7846 u108 108) u118 118),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2015,Z5741,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6524,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3874,(R Z7360 u118 118),(R u79 Z343 79)⟩,⟨(R u90 Z1330 90),Z5140,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2231,(R Z5846 u106 106),Z2231,Z2231⟩,⟨(R Z3123 u108 108),(R Z6677 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4240 u48 48) u84 84),Z7611,(R u76 Z603 76)⟩,⟨Z1503,(R Z5265 u84 84),Z1503,Z1503⟩,⟨(R Z2504 u104 104),Z6038,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3266 63),Z6823,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4608 u38 38) u48 48),Z7706,(R u79 Z745 79)⟩,⟨Z1765,(R Z5623 u38 38),Z1765,Z1765⟩,⟨Z2684,Z6260,Z2684,Z2684⟩,⟨Z3514,Z6972,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7024,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4670 u106 106),(R Z7736 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5659 u48 48),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2764,Z6310,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R Z7164 u108 108),(R u1 Z200 1)⟩,⟨(R Z1150 u24 24),Z4858,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,(R (R (R Z5798 u38 38) u48 48) u106 106),Z2105,Z2105⟩,⟨Z3018,(R Z6563 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),Z4002,Z7423,(R u1 Z423 1)⟩,⟨Z1369,Z5171,Z1369,Z1369⟩,⟨Z2330,(R Z5870 u48 48),Z2330,Z2330⟩,⟨Z3188,(R Z6710 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),(R Z4436 u38 38),Z7648,(R u79 Z658 79)⟩,⟨Z1542,(R Z5300 u84 84),Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R Z6096 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3322,Z6847,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7065,(R u1 Z37 1)⟩,⟨Z924,(R Z4718 u48 48),(R Z7766 u118 118),Z924⟩,⟨Z1900,(R Z5703 u48 48),Z1900,Z1900⟩,⟨(R u127 Z2837 127),Z6410,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3797,(R Z7305 u118 118),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4890 u48 48),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2140,(R Z5815 u38 38),Z2140,Z2140⟩,⟨Z3068,Z6599,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u12 12),Z4130,Z7450,(R Z481 u12 12)⟩,⟨(R Z1416 u26 26),Z5192,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2376,Z5982,Z2376,Z2376⟩,⟨Z3226,(R Z6743 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z702,Z4502,Z7674,Z702⟩,⟨(R Z1628 u24 24),Z5459,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),Z6139,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R Z6883 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7110,Z88⟩,⟨(R u18 Z974 18),(R Z4771 u84 84),(R Z7817 u118 118),(R u18 Z974 18)⟩,⟨Z1959,Z5729,Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u118 118),Z6480,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z295,Z3849,(R Z7341 u118 118),Z295⟩,⟨(R u90 Z1271 90),(R Z5095 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2156,(R Z5832 u48 48),Z2156,Z2156⟩,⟨Z3099,(R Z6656 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4186,(R Z7576 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R Z5249 u38 38) u84 84),Z1471,Z1471⟩,⟨Z2401,Z6016,Z2401,Z2401⟩,⟨(R u127 Z3253 127),Z6789,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4544,Z7691,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5595,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6168,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z6930 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7129,(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),Z4832,Z7850,(R u86 Z1051 86)⟩,⟨(R Z2027 u104 104),Z5745,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,Z6538,Z2961,Z2961⟩⟩,⟨⟨Z353,Z3879,(R Z7375 u118 118),Z353⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5144 u48 48),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2240 u108 108),(R Z5850 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3136 63),(R (R Z6682 u108 108) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4322,Z7629,(R (R u76 Z613 76) u108 108)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5278 u38 38) u84 84) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2511 49),Z6063,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z6827 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4616 u38 38),(R Z7710 u118 118),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5630,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u84 84),Z6272,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3524,(R Z6977 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R Z7030 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z4680 u48 48),(R Z7746 u118 118),(R u79 Z794 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z5676 u38 38) u48 48),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6328,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7169,(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z4873 u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,(R (R Z5803 u38 38) u48 48),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z6568,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4014 u38 38),Z7430,(R u65 Z437 65)⟩,⟨Z1382,(R Z5175 u106 106),Z1382,Z1382⟩,⟨Z2343,(R Z5935 u108 108),Z2343,Z2343⟩,⟨Z3196,Z6715,Z3196,Z3196⟩⟩,⟨⟨Z671,(R Z4454 u48 48),Z7652,Z671⟩,⟨Z1553,(R Z5305 u84 84),Z1553,Z1553⟩,⟨Z2541,Z6106,Z2541,Z2541⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3642,Z7071,(R u18 (R u1 Z41 1) 18)⟩,⟨Z935,Z4730,(R Z7787 u108 108),Z935⟩,⟨Z1907,Z5707,Z1907,Z1907⟩,⟨(R u127 Z2847 127),Z6436,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3811,Z7324,(R (R Z273 u22 22) u38 38)⟩,⟨Z1247,Z4903,Z1247,Z1247⟩,⟨Z2144,(R Z5820 u106 106),Z2144,Z2144⟩,⟨Z3084,(R Z6611 u108 108),Z3084,Z3084⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4148,Z7465,(R (R Z485 u12 12) u26 26)⟩,⟨(R u76 Z1426 76),(R Z5217 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2383,Z5992,Z2383,Z2383⟩,⟨(R u63 Z3233 63),Z6764,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z710,(R Z4518 u38 38),(R Z7678 u108 108),Z710⟩,⟨(R u88 Z1643 88),(R Z5481 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2597 49),Z6148,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z6891,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,(R Z7116 u118 118),(R u1 Z92 1)⟩,⟨(R u18 Z984 18),(R Z4778 u84 84),(R Z7836 u108 108),(R u18 Z984 18)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5733 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2927 49),Z6491,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R Z7348 u108 108),(R u15 Z315 15)⟩,⟨(R u90 Z1315 90),Z5125,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2191,(R Z5838 u106 106),Z2191,Z2191⟩,⟨Z3110,(R Z6667 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),(R Z4210 u84 84),(R Z7583 u108 108),(R u79 Z551 79)⟩,⟨Z1492,(R Z5255 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),Z6808,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4552,(R Z7695 u118 118),(R u15 Z732 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5600,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2665,Z6246,Z2665,Z2665⟩,⟨Z3493,(R Z6941 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3726,Z7134,(R Z162 u12 12)⟩,⟨(R u86 Z1058 86),(R Z4840 u38 38),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5749 u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z2976,Z6547,Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),Z3883,(R Z7389 u108 108),(R Z374 u24 24)⟩,⟨Z1343,(R Z5157 u38 38),Z1343,Z1343⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z5854,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3151 127),(R Z6687 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4336 u38 38),Z7633,(R (R u76 Z617 76) u108 108)⟩,⟨Z1530,(R (R Z5283 u38 38) u84 84),Z1530,Z1530⟩,⟨(R u49 Z2521 49),Z6072,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3294 127),Z6831,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4634 u48 48),(R Z7721 u118 118),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),(R Z5637 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2706 49),Z6280,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,Z6981,Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38785 ok38785)
