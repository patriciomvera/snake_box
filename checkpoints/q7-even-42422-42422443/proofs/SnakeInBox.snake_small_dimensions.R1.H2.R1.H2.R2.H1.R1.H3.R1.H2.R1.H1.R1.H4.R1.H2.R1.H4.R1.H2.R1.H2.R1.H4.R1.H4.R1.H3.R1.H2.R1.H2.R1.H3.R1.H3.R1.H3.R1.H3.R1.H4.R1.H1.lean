import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s29754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162451) (lf 1044936275868319800) (lf 57349)) (node (lf 10805813393) (lf 8043645193033766928412) (lf 10805813393) (lf 10805813393)) (node (lf 1712209) (lf 1004400584578973734) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7674692288364302270476) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 102816619585683) (lf 8855256906177794457646) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 860290894866645042) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 909808495837659156) (lf 2056315) (lf 2056315))) (node (node (lf 720655664502898824) (lf 878307492130979886) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949035) (lf 860277697908342792) (lf 67623924949035) (lf 67623924949035)) (node (lf 1013431976714698912) (lf 1098992666073096272) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445859000902036996286) (lf 909817291930681380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1135039058432458864) (lf 10537361555) (lf 10537361555)) (node (lf 1468229559387799623) (lf 81370236190740) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1621361844068098150) (lf 74772696662024) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227941) (lf 846777889042399280) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3277149) (lf 990895279363031100) (lf 1204363)) (node (lf 1315106069256880132) (lf 123156980039726) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1974481) (lf 14965669930) (lf 1974481) (lf 1974481)) (node (lf 139104933028083) (lf 6936714443421567451156) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7852154917) (lf 8265069186607118663734) (lf 7852154917) (lf 7852154917)) (node (lf 104576584825607806998102042) (lf 1004413779926663224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 747687704002871332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013723795) (lf 878307492936286266) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 122604674023432) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 7248535640) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 801731996492890150) (lf 17249018097) (lf 17249018097))) (node (node (lf 51131384569877) (lf 123154966773776) (lf 51131384569877) (lf 51131384569877)) (node (lf 127557309087880) (lf 122605479329812) (lf 127557309087880) (lf 127557309087880)) (node (lf 137454927306954) (lf 9002839845076273135624) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506479) (lf 114356457701424) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 134148204101720) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 131953878499386) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309215443) (lf 134155384815658) (lf 16309215443) (lf 16309215443)) (node (lf 16712130791) (lf 1098959680723828756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 878307490923020316) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 9298167925027583557696) (lf 1499191) (lf 1499191)) (node (lf 1567320846287716380) (lf 1044957721713770556) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067049149) (lf 936838887815643172) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312389) (lf 1008913531800387648) (lf 10537312389) (lf 10537312389)) (node (lf 516155) (lf 105012756086796) (lf 516155) (lf 516155)) (node (lf 893029) (lf 134155384815724) (lf 893029) (lf 893029)) (node (lf 3350935) (lf 101158828245034) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 7896071233846752313360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129207314800843) (lf 860285396368900132) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 6936642381429482881036) (lf 16175194343) (lf 16175194343)) (node (lf 3375425) (lf 8117414167024857743410) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 119861129461846) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376365204) (lf 120952655151152) (lf 16376365204) (lf 16376365204)) (node (lf 70926621024345) (lf 9002812830075578630164) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7600842263877932630150) (lf 13825761358) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 9150666042126304673878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 990902975072010314) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 7674674287159932289060) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805747849) (lf 1008923975214694486) (lf 10805747849) (lf 10805747849)) (node (lf 869299194305118368) (lf 1044940126306500620) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6912794663) (lf 6936714436824497684488) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 114356457701418) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 90166329540644) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 828739301008605196) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3260743) (lf 846777890921480248) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3342675) (lf 8560181066288524214332) (lf 90119)) (node (lf 1843361) (lf 9298023790048298139676) (lf 1843361) (lf 1843361)) (node (lf 62128917192721) (lf 1004406082137194534) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 8560226075896518934540) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885902347) (lf 3473791) (lf 2885902347) (lf 2885902347)) (node (lf 1089973376620322978) (lf 7896071250339426730030) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 189122443157590) (lf 105015306551346) (lf 189122443157590) (lf 189122443157590)) (node (lf 8255332443) (lf 990873288056700948) (lf 8255332443) (lf 8255332443))) (node (node (lf 936836693155217544) (lf 878307492667850806) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393267) (lf 105012487651336) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 1004423677276291154) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 936838889694953508) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 6420169578360718196752) (lf 12550627475) (lf 12550627475)) (node (lf 14430101703) (lf 860288693830090772) (lf 14430101703) (lf 14430101703)) (node (lf 16175145189) (lf 6936777487219280986120) (lf 16175145189) (lf 16175145189)) (node (lf 3211559) (lf 101162317971504) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3408225) (lf 990900775847395398) (lf 1089541)) (node (lf 30239724199943) (lf 102266795671606) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174948497) (lf 122608163455018) (lf 16174948497) (lf 16174948497)) (node (lf 16980582645) (lf 738671709997269012) (lf 16980582645) (lf 16980582645))) (node (node (lf 1206980094371930116) (lf 981891930814890000) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852236857) (lf 8855419042361449857082) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675210) (lf 122607895248952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889558125) (lf 828752495148089380) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161436819) (lf 981891933633462330) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 1044957718224109576) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 1044957723861254236) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 91266713255974) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 6715398548333900709904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 58829979639883) (lf 1044916484390510612) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 8560136001704948105224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 7248478256) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11074183301) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 117660629778496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309182611) (lf 105015708942384) (lf 16309182611) (lf 16309182611)) (node (lf 16577880247) (lf 891794094777827348) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239499) (lf 981891931620196380) (lf 3154239499) (lf 3154239499)) (node (lf 65424633258023) (lf 8265105228598277226574) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 1099000917242314812) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 1044925280483147812) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237139) (lf 1135012670153392192) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 1004406080392364044) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 7674476113383164837896) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 127550328537130) (lf 3260681) (lf 3260681))) (node (node (lf 778273) (lf 9298023783451228373008) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 1004403882979688484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791)) (node (lf 3506497) (lf 891810590002561074) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 138552827412566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 127550328922160) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775554793) (lf 7674674278363839266836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44533509398543) (lf 14631329882) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543159) (lf 9150666047623862812768) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 111057922941002) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 8560118002699601379364) (lf 2105567) (lf 2105567))) (node (node (lf 828750302433935496) (lf 1135024766928781398) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027620231119008) (lf 76973062479884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 9002749773083725561864) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 127550597431338) (lf 3375389) (lf 3375389))) (node (node (lf 1826967) (lf 117658213859356) (lf 1826967) (lf 1826967)) (node (lf 100948774286038799349235726) (lf 1004423674189283364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1153054011731804368) (lf 76971719917580) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3195211) (lf 891813887195267128) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 936852083834486844) (lf 1106053)) (node (lf 303139) (lf 8855446047466539712540) (lf 303139) (lf 303139)) (node (lf 1712335) (lf 1004418176765280294) (lf 1712335) (lf 1712335)) (node (lf 16309182643) (lf 76973062422540) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 878287698908119056) (lf 13624254603) (lf 13624254603)) (node (lf 4094107699) (lf 8265069182209072152622) (lf 4094107699) (lf 4094107699)) (node (lf 51133398278219) (lf 1044940128856637490) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 990873289130475540) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 963877534855512118) (lf 5570207763) (lf 5570207763)) (node (lf 1126004373065261210) (lf 828737102455177224) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 942183) (lf 122609640243282) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 1098968476817227812) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 8855139796094808195088) (lf 14698373275) (lf 14698373275)) (node (lf 14430036103) (lf 1004411578487455764) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 7305739390291907379208) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 1044938474622779440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73733) (lf 3514795) (lf 990902975944425546) (lf 73733)) (node (lf 10847144907794593103878) (lf 123157516910646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033618214931) (lf 14965997610) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 747678909252026388) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 1134996725959720976) (lf 10537279629) (lf 10537279629)) (node (lf 4093943829) (lf 9298239979323086733370) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956382669815962) (lf 1099000916973879352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 1044925280483098660) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946329093) (lf 1116999922454822970) (lf 1946329093) (lf 1946329093)) (node (lf 16980091067) (lf 1099000913752653832) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 1099000919389798492) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 8560136018197622521894) (lf 3195139) (lf 3195139))) (node (node (lf 121508719763613) (lf 8043564121643404345360) (lf 121508719763613) (lf 121508719763613)) (node (lf 1486246156383641610) (lf 1099000914557960212) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1639378441600868452) (lf 936823496532164616) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506487) (lf 127550597431344) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 1343628) (lf 136352327729216) (lf 1343628) (lf 1343628)) (node (lf 16443482323) (lf 122608834625584) (lf 16443482323) (lf 16443482323)) (node (lf 9150697582724241866934) (lf 990873288056373268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 9150593980134220103758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843421) (lf 1044957722384859206) (lf 1843421) (lf 1843421)) (node (lf 1153060609606779068) (lf 6936777502612443775012) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12282159251) (lf 1008919577168183374) (lf 12282159251) (lf 12282159251)) (node (lf 35738222010417) (lf 936825694683004940) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 6567707497755597504520) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 97863783039018) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 8265105194513416765456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14832771213) (lf 1004411579561197604) (lf 14832771213) (lf 14832771213)) (node (lf 8855513644349823500462) (lf 7674584201973245181964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195205) (lf 9002947954557074407474) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 138553095848026) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003847) (lf 7248535600) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 8560117993903508357140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 44533509398541) (lf 16107462768) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526455) (lf 122606687084582) (lf 12953526455) (lf 12953526455)) (node (lf 1827023) (lf 1004418179583852624) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 8560136017098110894116) (lf 2056415) (lf 2056415))) (node (node (lf 101165808402568) (lf 1080983770423492698) (lf 101165808402568) (lf 101165808402568)) (node (lf 2654308) (lf 860277698713649172) (lf 2654308) (lf 2654308)) (node (lf 15503777959) (lf 828737101985300488) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 846774590507466800) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 114912858300615) (lf 90167202013220) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011731804368) (lf 1098955282677366796) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3342667) (lf 8560226100085774745656) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1044938474623008828) (lf 1138823)) (node (lf 1351843) (lf 105564793733166) (lf 1351843) (lf 1351843)) (node (lf 15101206735) (lf 122606687453222) (lf 15101206735) (lf 15101206735)) (node (lf 8389566579) (lf 738671705568083988) (lf 8389566579) (lf 8389566579))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 4094058533) (lf 9150666020136072118318) (lf 4094058533) (lf 4094058533)) (node (lf 50033349713947) (lf 1099000916571226162) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 1098959680724369428) (lf 16846315707) (lf 16846315707))) (node (node (lf 10134659219) (lf 1080963977066709046) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 909801897895477256) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 122610311200856) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 9003056033251550101540) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237069837) (lf 105562780467216) (lf 51129237069837) (lf 51129237069837)) (node (lf 15637995657) (lf 945837291984273428) (lf 15637995657) (lf 15637995657)) (node (lf 7315742763) (lf 828737104132898824) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 1098987168514752560) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3228003) (lf 9003056057440805912656) (lf 2483200005)) (node (lf 819750800901554310) (lf 105565599039546) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1522279351986053138) (lf 12818677802) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 7986896983) (lf 828743699055067156) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246853) (lf 13087506460) (lf 10537246853) (lf 10537246853)) (node (lf 11363464596172407341076) (lf 8265123235300205346880) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 68725718605853) (lf 122608163684412) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 828752495148138532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537312403) (lf 963877535526600768) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472861) (lf 738667311078342668) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 1099005860212703327) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1098969576328855590) (lf 3285391) (lf 3285391))) (node (node (lf 6936696433977169445004) (lf 7084369458605781860368) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13893197963) (lf 122606552694820) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 1098953083654602760) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 7674674294856513683506) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (node (lf 26941189349415) (lf 123159127523406) (lf 26941189349415) (lf 26941189349415)) (node (lf 16376365266) (lf 122609505796144) (lf 16376365266) (lf 16376365266)) (node (lf 70926621122649) (lf 6789203541226405904404) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13892706443) (lf 12483584058) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 8265123247394833252438) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1099000917913403462) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056863) (lf 9002812838871671652388) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 1117005970372755534) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288176160) (lf 76972190007308) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 936852081955274794) (lf 3326221) (lf 3326221))) (node (node (lf 1564833) (lf 9298167898639304491024) (lf 1564833) (lf 1564833)) (node (lf 120960239353996) (lf 1004417077119418404) (lf 120960239353996) (lf 120960239353996)) (node (lf 62129722695761) (lf 7674593209172499939340) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342661) (lf 990889781804892210) (lf 3342661) (lf 3342661)))) (node (node (node (lf 145136608681990) (lf 3416479) (lf 145136608681990) (lf 145136608681990)) (node (lf 3959873587) (lf 136355548954736) (lf 3959873587) (lf 3959873587)) (node (lf 135804116164807) (lf 134148203995184) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 846758099712180244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849072140) (lf 16644595832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 136352328261814) (lf 860264503768612872) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095537184) (lf 1044949469739343952) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 8117459195324550135844) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 1117015863829921888) (lf 3959660571) (lf 3959660571)) (node (lf 21744091140) (lf 1004393986301149204) (lf 21744091140) (lf 21744091140)) (node (lf 13282196226605860044900) (lf 801715503818473480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 990889780730806320) (lf 3473695) (lf 3473695))) (node (node (lf 4362346513) (lf 7084387479601361141788) (lf 4362346513) (lf 4362346513)) (node (lf 8191291231262545068174) (lf 1099000915631702052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 7674674273965792755724) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 990893079266000952) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 9003056044246666379320) (lf 90117)) (node (lf 12953329821) (lf 8265006121918684200988) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192783) (lf 860288695038050342) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846332147) (lf 846753701665669132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 9150404811357684154414) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1004406082942500914) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 8560226080294565445652) (lf 8389615731) (lf 8389615731))) (node (node (lf 7674566190327676371080) (lf 1080971124630487086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 94905178124558541550665754) (lf 738665112055087112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 115461539430482) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 7748569349845961801764) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 1135039060579942512) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849094) (lf 122605479002132) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1621361844068098148) (lf 1044909887320358920) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3309861) (lf 936849882931986480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3342685) (lf 1044938474891575356) (lf 1335443)) (node (lf 15369281669) (lf 131953073193006) (lf 15369281669) (lf 15369281669)) (node (lf 1712273) (lf 105015306240042) (lf 1712273) (lf 1712273)) (node (lf 16712114419) (lf 7674584206371291693076) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206973497100812292) (lf 963859940119330832) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852154901) (lf 8855301948771138011194) (lf 7852154901) (lf 7852154901)) (node (lf 121510733439179) (lf 1004417078461595704) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 747687705345048612) (lf 2072701) (lf 2072701))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 990866691188293640) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 14966161496) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 846767993437683750) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569869) (lf 131951059927056) (lf 51131384569869) (lf 51131384569869)) (node (lf 15570878600) (lf 990873288258060308) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930667) (lf 7453331357280361742344) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 1098992666072973360) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 1044956067077619804) (lf 11074084997)) (node (lf 32438747488267) (lf 136351925076026) (lf 32438747488267) (lf 32438747488267)) (node (lf 14430134419) (lf 97860763140144) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 801722100888240148) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 927831143905607708) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 9150666030031676768320) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 105015977803836) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719069) (lf 945846087204601892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 122604942131212) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 111055640854570) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 8043645186436697161744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120410416439435) (lf 801730900001177636) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 7674512144379207122956) (lf 16175194319) (lf 16175194319)) (node (lf 3408193) (lf 8560136024794692288562) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 104465350049934) (lf 123159664394326) (lf 104465350049934) (lf 104465350049934)) (node (lf 1761367) (lf 122610311200816) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 6936804515414115024916) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 13826023502) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9298239994716249522262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1004423676739420234) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 7748461263454904713252) (lf 2105595) (lf 2105595))) (node (node (lf 12416458901) (lf 1008923977362178134) (lf 12416458901) (lf 12416458901)) (node (lf 1153027620231151800) (lf 1044912086343999500) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 7674584199774221926408) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 1098992666072973354) (lf 3522833) (lf 3522833))) (node (node (lf 1826971) (lf 102265050841116) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 122606553071652) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991730552880) (lf 846753699786522636) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3293511) (lf 8560136028093227171896) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 8117477222917199183932) (lf 155655)) (node (lf 15100813457) (lf 8265069172313467502620) (lf 15100813457) (lf 15100813457)) (node (lf 1513271053890756686) (lf 1004411579695415334) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880243) (lf 936825695555420172) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 1089971177395601554) (lf 8265006131814288850990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 189124053770326) (lf 122607492595762) (lf 189124053770326) (lf 189124053770326)) (node (lf 8255332411) (lf 1044916484390453268) (lf 8255332411) (lf 8255332411))) (node (node (lf 1204243) (lf 927841589735833654) (lf 1204243) (lf 1204243)) (node (lf 855787295844221082) (lf 860285394489851912) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 876645) (lf 1044950569250971730) (lf 876645) (lf 876645)) (node (lf 8658067521) (lf 9002947946860493013028) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 6862891436130552741904) (lf 14698111123) (lf 14698111123)) (node (lf 15503843527) (lf 1004403881905946644) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 801715507710803976) (lf 16712016101) (lf 16712016101)) (node (lf 3227943) (lf 1098979471933243440) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3440993) (lf 1098987168514900038) (lf 872488965)) (node (lf 56628540203047) (lf 105565330604086) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079633) (lf 122608834625578) (lf 16175079633) (lf 16175079633)) (node (lf 16712114405) (lf 9002749779680795328532) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246859) (lf 1008895936393117712) (lf 10537246859) (lf 10537246859)) (node (lf 3825508373) (lf 9150566947541339553850) (lf 3825508373) (lf 3825508373)) (node (lf 8191345281055680184474) (lf 1004423675531460664) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 909817289648717860) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7748434236364146507923) (lf 1008908582051905594) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559227) (lf 105012488142856) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 120953527591004) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 1098969576328527910) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663780156267462668) (lf 6862972500923845558288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 50033081278475) (lf 1044957719029415956) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639371844329750628) (lf 846751503984590856) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359031) (lf 134148203937840) (lf 3359031) (lf 3359031)))) (node (node (node (lf 738671712145571973) (lf 3178861) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 90068884532267569981440010) (lf 119859653066816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410953375891) (lf 122607894986800) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 936830091722620948) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723147) (lf 1008895937198424092) (lf 5301723147) (lf 5301723147)) (node (lf 65424633159703) (lf 8855401038958056620110) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853149) (lf 108858027212870) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975708) (lf 90167201628196) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237127) (lf 1135014321366990912) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 15638241445) (lf 630578721870413832) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 7248150570) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 7896134284241535614992) (lf 221207) (lf 221207)) (node (lf 14832771275) (lf 860290893927120932) (lf 14832771275) (lf 14832771275)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055)) (node (lf 3522881) (lf 9002902918560800620594) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622097) (lf 123159932829786) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254343) (lf 127558314950704) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554745) (lf 7748461254658811691028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143082815497) (lf 15033172003) (lf 18143082815497) (lf 18143082815497)) (node (lf 8120639543) (lf 9298240000213807661152) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 122609103372362) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 828752498637864996) (lf 2105535) (lf 2105535))) (node (node (lf 87970997764232) (lf 1008926174237950042) (lf 87970997764232) (lf 87970997764232)) (node (lf 1630403) (lf 122604942622732) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 747672308155727880) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 1099005860212703274) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 1044925280483532836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 990868890009862156) (lf 140753663541480) (lf 140753663541480)) (node (lf 3244363) (lf 909828285704781880) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 9002947960054632546364) (lf 1138821)) (node (lf 319523) (lf 9298239962830412316700) (lf 319523) (lf 319523)) (node (lf 15101206735) (lf 122606687289382) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 990868891083964428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (node (lf 3825623077) (lf 8855401021365870575662) (lf 3825623077) (lf 3825623077)) (node (lf 67626206978123) (lf 1044957721042681906) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 9003001981259928535060) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570224147) (lf 981891933365026870) (lf 5570224147) (lf 5570224147)) (node (lf 1126004372998078618) (lf 1004403881100640264) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942187) (lf 1099000918718709842) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 8560280132286187012132) (lf 8657969249) (lf 8657969249))) (node (node (lf 8043618171440365453450) (lf 95667175669776) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1004413777510744084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 7453313342881852227592) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 103361341259824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1098989367538319434) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 131953610063926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 122610311200810) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147507) (lf 9002758786880050085908) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537279629) (lf 1135014318145765392) (lf 10537279629) (lf 10537279629)) (node (lf 7852236837) (lf 8265069192104676802624) (lf 7852236837) (lf 7852236837)) (node (lf 1810525) (lf 1004411581171810364) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 90167201579044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891726479364) (lf 1135014320964337722) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 139100906021021) (lf 666609717040283660) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 127556167499880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560226090190170095654) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 8264925050528321617936) (lf 103914386137229) (lf 103914386137229)) (node (lf 1486246157188947978) (lf 860278799299035172) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 1099005860212703280) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 1540236) (lf 138551351017536) (lf 1540236) (lf 1540236)) (node (lf 14832787605) (lf 111063492804656) (lf 14832787605) (lf 14832787605)) (node (lf 2039929) (lf 1044916484390125588) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 11677319203) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 9298167932724164952142) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386013) (lf 108858899685446) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 7674647265562168016932) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429642899) (lf 1008919579315667022) (lf 14429642899) (lf 14429642899)) (node (lf 96716463925156082222497824) (lf 945832893937762316) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449944167) (lf 6789068426640514777096) (lf 7449944167) (lf 7449944167)) (node (lf 3244301) (lf 1098976173398310954) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 8855401004873196158992) (lf 1319067) (lf 1319067)) (node (lf 14765654218) (lf 909817291058266148) (lf 14765654218) (lf 14765654218)) (node (lf 1974385) (lf 8560027917512914272268) (lf 1974385) (lf 1974385)) (node (lf 3227973) (lf 945853785531105330) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369155863667154990) (lf 131956428636256) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 47834326425623) (lf 14966161456) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238713) (lf 828743702544842772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 44533509398537) (lf 16107724912) (lf 44533509398537) (lf 44533509398537)) (node (lf 136902151184567) (lf 14965792816) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 114355585351760) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 846766897147379748) (lf 2056383) (lf 2056383))) (node (node (lf 101165808386184) (lf 1135026963804553306) (lf 101165808386184) (lf 101165808386184)) (node (lf 2654212) (lf 738671709124853780) (lf 2654212) (lf 2654212)) (node (lf 1908841) (lf 846751500763217928) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 909824986230177840) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 131405666967751) (lf 122606553235492) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663492304) (lf 7674647252368028483596) (lf 140753663492304) (lf 140753663492304)) (node (lf 3359055) (lf 936849884811231288) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 103361341489212) (lf 1204359)) (node (lf 1368227) (lf 113261375242286) (lf 1368227) (lf 1368227)) (node (lf 16174948559) (lf 1098983323579875366) (lf 16174948559) (lf 16174948559)) (node (lf 8389599349) (lf 738671705970737172) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944059559947) (lf 837759150552727568) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094058517) (lf 9298239972726016966702) (lf 4094058517) (lf 4094058517)) (node (lf 104575551798932480008470554) (lf 860290895269298232) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 747687701318516772) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403094675) (lf 1116999922186387510) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 936823495659749384) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 127550328922200) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 1098968476817391652) (lf 17249050865) (lf 17249050865))) (node (node (lf 18143888187405) (lf 113259361976336) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638077577) (lf 1004418175557320724) (lf 15638077577) (lf 15638077577)) (node (lf 7181262891) (lf 8117396129536604045320) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 1098989367538040880) (lf 3359023) (lf 3359023)))) (node (node (node (lf 172037) (lf 3260771) (lf 1098992666073202768) (lf 172037)) (node (lf 1035927981531652258) (lf 117660227125306) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1522279352254488594) (lf 7248535594) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 7986896951) (lf 846758097832984596) (lf 7986896951) (lf 7986896951))) (node (node (lf 1155205) (lf 819744752848519196) (lf 1155205) (lf 1155205)) (node (lf 11363716799950966112292) (lf 9298140903429819285568) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 68725987057693) (lf 990896933999181884) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 846766893926055972) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537312389) (lf 981890282822516800) (lf 10537312389) (lf 10537312389)) (node (lf 16980091037) (lf 1004392886252634124) (lf 16980091037) (lf 16980091037)) (node (lf 860261) (lf 1099005867393450088) (lf 860261) (lf 860261)) (node (lf 3293443) (lf 1044926380263669798) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 8855256889685120040976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772377291) (lf 105014366699556) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 6051198665889813790732) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 828760193877082162) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 131955220676686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14765670548) (lf 122609640030256) (lf 14765670548) (lf 14765670548)) (node (lf 66528306077785) (lf 6936777493816350752788) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 9150566962934502342742) (lf 100617327796375) (lf 100617327796375)) (node (lf 2072797) (lf 936859779543466058) (lf 2072797) (lf 2072797)) (node (lf 1007735) (lf 6936804524210208047140) (lf 1007735) (lf 1007735))) (node (node (lf 10134659209) (lf 1135020366734786638) (lf 10134659209) (lf 10134659209)) (node (lf 96718788228421268019740704) (lf 122604942458892) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927751) (lf 738665108900970504) (lf 7449927751) (lf 7449927751)) (node (lf 3375377) (lf 1044938474622779434) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 9150666003643397701648) (lf 1826977) (lf 1826977)) (node (lf 14765605004) (lf 945846088077295652) (lf 14765605004) (lf 14765605004)) (node (lf 62129722695729) (lf 747674511205515276) (lf 62129722695729) (lf 62129722695729)) (node (lf 3162439) (lf 9003056040948131495986) (lf 3162439) (lf 3162439)))) (node (node (node (lf 145136608681988) (lf 3441021) (lf 145136608681988) (lf 145136608681988)) (node (lf 3959840787) (lf 138554572243056) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568553951430) (lf 134155384815664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 8560136008302017871892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 82209907429036952849072136) (lf 16912449571) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 630578720997998600) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 1044957723055947856) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 891802893421166628) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1117015865977405536) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 105013292908564) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 828737101985349640) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 1044932977064558640) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 8855274910680699322396) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297806) (lf 122606686912550) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986896979) (lf 828739303156154380) (lf 7986896979) (lf 7986896979)) (node (lf 3539279) (lf 1044936275599753272) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 1098979471933669432) (lf 155653)) (node (lf 15100813469) (lf 8855301932278463594524) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 1004403883113906214) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 8560136003903971360780) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 133602945163411) (lf 7084387489496965791790) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769431) (lf 1004411580500721714) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 936830093601931284) (lf 8389615707) (lf 8389615707))) (node (node (lf 936828446616682632) (lf 1116999921649516590) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550600218) (lf 1004392885984198664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 115455096979538) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 936838888352776228) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550643867) (lf 1135043458626453624) (lf 12550643867) (lf 12550643867)) (node (lf 1468229558850871302) (lf 860285395295158292) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16175145191) (lf 74774038839304) (lf 16175145191) (lf 16175145191)) (node (lf 3326245) (lf 101160975794224) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3318163) (lf 9003056046445689634876) (lf 1597587)) (node (lf 125355399856260) (lf 136351119769646) (lf 125355399856260) (lf 125355399856260)) (node (lf 16175079633) (lf 122607492284458) (lf 16175079633) (lf 16175079633)) (node (lf 16980549875) (lf 738671708655091732) (lf 16980549875) (lf 16980549875))) (node (node (lf 1206980094371930122) (lf 963877532305375248) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 4094107685) (lf 8265069188806141919290) (lf 4094107685) (lf 4094107685)) (node (lf 121510733439131) (lf 1004418177973239864) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 90163175047204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 12013756563) (lf 12013756563)) (node (lf 8389140541) (lf 1004423672310235144) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 134153237332056) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 936839987327270950) (lf 17249018049) (lf 17249018049))) (node (node (lf 85835946946058649289785356) (lf 136349106503696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15570960520) (lf 1004423673115541524) (lf 15570960520) (lf 15570960520)) (node (lf 68727060930661) (lf 7674692286165279014920) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326257) (lf 115455969345584) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3260777) (lf 1098999263142969436) (lf 10000375941)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (node (lf 16309248211) (lf 105015306240048) (lf 16309248211) (lf 16309248211)) (node (lf 16712130743) (lf 828743699055116308) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 9298239982621621616704) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305051) (lf 122608163848252) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 90165859450916) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3691175955) (lf 1080971125838446656) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 1004400582834143244) (lf 516143) (lf 516143)) (node (lf 958565) (lf 6789032397843495747592) (lf 958565) (lf 958565)) (node (lf 3211529) (lf 114354578391082) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 8265006115321614434320) (lf 270363) (lf 270363)) (node (lf 129206509461643) (lf 1004400584444756004) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 666609716570521612) (lf 16175194287) (lf 16175194287)) (node (lf 3440961) (lf 846774593728774194) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 130854635823270) (lf 131955757547606) (lf 130854635823270) (lf 130854635823270)) (node (lf 48934106587207) (lf 127550328660016) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 7305739396888977145876) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 14362632278) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 8855446081551400173658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1044946171204460618) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 828752497295687716) (lf 2105591) (lf 2105591))) (node (node (lf 12416360585) (lf 1117010363385823267) (lf 12416360585) (lf 12416360585)) (node (lf 9445602264933595545760) (lf 1044957718492545036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577798375) (lf 738665111585325064) (lf 16577798375) (lf 16577798375)) (node (lf 3277077) (lf 1044956066809085994) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 105563585773596) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 990896932388569124) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 936825693676109836) (lf 132507192074449) (lf 132507192074449)) (node (lf 3342663) (lf 846777892263657528) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 8560199080687033729084) (lf 155659)) (node (lf 15101075617) (lf 8855401011470265925660) (lf 15101075617) (lf 15101075617)) (node (lf 1513262256791076880) (lf 1004413778718703654) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846315731) (lf 9002947933666353479692) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376418857106) (lf 9150449847353957941294) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 189124053827673) (lf 990896933328093234) (lf 189124053827673) (lf 189124053827673)) (node (lf 8255135803) (lf 81371108933652) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 927848737836482614) (lf 1543675923) (lf 1543675923)) (node (lf 1126004373065261234) (lf 801715506838388744) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 942181) (lf 1044957723190165586) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 1044925280483475492) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 7084252365015470014480) (lf 12550627467) (lf 12550627467)) (node (lf 13893165191) (lf 1004406080929234964) (lf 13893165191) (lf 13893165191)) (node (lf 16712081641) (lf 9002812823478508863496) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 936852081955274800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1098987168515063878) (lf 1409359877)) (node (lf 56628003266567) (lf 113261912113206) (lf 56628003266567) (lf 56628003266567)) (node (lf 1728595) (lf 122609505796138) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 747678905225494548) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537246859) (lf 1080953530431176720) (lf 10537246859) (lf 10537246859)) (node (lf 7852204069) (lf 9298140900131284402234) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956933029675162) (lf 1044957721445335096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 936838887815594020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1220629) (lf 1080966176089964602) (lf 1220629) (lf 1220629)) (node (lf 106115557187741) (lf 74774039224328) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 122610311331932) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 6936804525309719674918) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 7084333429808762830864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1486246157188972619) (lf 81371108990996) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1639378441600868458) (lf 9002857859474782650376) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408183) (lf 120953527566384) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 12684927117) (lf 123158187999296) (lf 12684927117) (lf 12684927117)) (node (lf 133605092909203) (lf 105015977410608) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 945837291111579668) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 1008913529384468508) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 8265123242996786741326) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 122608834773062) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975676) (lf 1098968476816900132) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1499287) (lf 963883583041880142) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 1004411577950584844) (lf 1564847) (lf 1564847)) (node (lf 16443547813) (lf 6051198663690790535176) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 134148203610154) (lf 3326217) (lf 3326217))) (node (node (lf 778267) (lf 9150512881256066826256) (lf 778267) (lf 778267)) (node (lf 14027415693) (lf 1004406082002976804) (lf 14027415693) (lf 14027415693)) (node (lf 16040911023) (lf 6567779557548658819084) (lf 16040911023) (lf 16040911023)) (node (lf 3547567) (lf 909824988512075826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106488855) (lf 7248273456) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 828743701202665492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524816023607) (lf 9298276037806919712880) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 1099000918181838922) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 9002839860469435924516) (lf 2056439) (lf 2056439))) (node (node (lf 101165808402580) (lf 1008926176385433690) (lf 101165808402580) (lf 101165808402580)) (node (lf 1663171) (lf 1098955282677751820) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 134148204101674) (lf 3440925) (lf 3440925))) (node (node (lf 1826959) (lf 123155772080156) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 1044957720103157796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507124957392) (lf 1044912086343614476) (lf 132507124957392) (lf 132507124957392)) (node (lf 3260747) (lf 8560199078488010473528) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 8560235109484052758588) (lf 1204357)) (node (lf 352291) (lf 100067235512366) (lf 352291) (lf 352291)) (node (lf 16174948559) (lf 1004423674323501094) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 9003056020057410568204) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 13087408144) (lf 13624369291) (lf 13624369291)) (node (lf 3825623061) (lf 9298140893534214635566) (lf 3825623061) (lf 3825623061)) (node (lf 51133398212635) (lf 105015306715186) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 1044916484659019796) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570256915) (lf 1008906383028650038) (lf 5570256915) (lf 5570256915)) (node (lf 1548349) (lf 1004406080123928584) (lf 1548349) (lf 1548349)) (node (lf 942115) (lf 120959097602136) (lf 942115) (lf 942115)) (node (lf 8657969217) (lf 990882085223497764) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 15638077639) (lf 936830092729516052) (lf 15638077639) (lf 15638077639)) (node (lf 8255283307) (lf 7674674271766769500168) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 1098981670956531760) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 1044949469739286608) (lf 2483134469)) (node (lf 100617059360903) (lf 136351656640566) (lf 100617059360903) (lf 100617059360903)) (node (lf 1522279352254513235) (lf 127556167467050) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8121147479) (lf 81367082024980) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187981) (lf 10469269532) (lf 1187981) (lf 1187981)) (node (lf 7852236821) (lf 8265105220901695832128) (lf 7852236821) (lf 7852236821)) (node (lf 68725987057755) (lf 1004418178241675324) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 1098968476816850980) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537312403) (lf 927847087293972544) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 1004384090159480844) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 127550597431391) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 936839989206581286) (lf 3227907) (lf 3227907))) (node (node (lf 121506572181645) (lf 9150368766067990708240) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698537163) (lf 1004393987374891044) (lf 14698537163) (lf 14698537163)) (node (lf 7584211051) (lf 74774039166984) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 134148204101680) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 12617810060) (lf 117661569302606) (lf 12617810060) (lf 12617810060)) (node (lf 16443400341) (lf 122609103093808) (lf 16443400341) (lf 16443400341)) (node (lf 66528440295513) (lf 81371108605972) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 13892722831) (lf 11678277678) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669491) (lf 9150666037728258162766) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 122608834936902) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204125884) (lf 801730899531415588) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12282159239) (lf 1080977171206242382) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241712) (lf 1004418175020449804) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986815079) (lf 6936642379230459625480) (lf 7986815079) (lf 7986815079)) (node (lf 3260685) (lf 101160975794218) (lf 3260685) (lf 3260685))) (node (node (lf 1319063) (lf 8855446040869469945872) (lf 1319063) (lf 1319063)) (node (lf 120960239353996) (lf 1004413778584485924) (lf 120960239353996) (lf 120960239353996)) (node (lf 62129856946281) (lf 9002749775282748817420) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260741) (lf 97863783350322) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188959098322862084) (lf 3375485) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369155862660497424) (lf 136354475212896) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151126) (lf 134148203733040) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956185273) (lf 9002839851673342902292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 44533509529617) (lf 16643981347) (lf 44533509529617) (lf 44533509529617)) (node (lf 16711622839) (lf 122607492390962) (lf 16711622839) (lf 16711622839)) (node (lf 53332555800657) (lf 990906273606893648) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023663) (lf 9002857874867945439268) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 1135026965952036954) (lf 1269787) (lf 1269787)) (node (lf 21744091140) (lf 1004392886789505044) (lf 21744091140) (lf 21744091140)) (node (lf 66528037642343) (lf 936823494652805128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 936846584397054000) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 7084333436405832597532) (lf 4362346525) (lf 4362346525)) (node (lf 113813078204559) (lf 1098983323445657636) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 801717706734059532) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 9002947957855609290808) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 1098981670956761148) (lf 1335431)) (node (lf 1466531) (lf 117659421818926) (lf 1466531) (lf 1466531)) (node (lf 132506252353743) (lf 1099000915765919782) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389566565) (lf 6567779561946705330196) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944059559941) (lf 864780748316999696) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852236851) (lf 8855301946572114755638) (lf 7852236851) (lf 7852236851)) (node (lf 104576584825608357357961242) (lf 1004406083345154104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 6567788577942053109796) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 1135014320695902262) (lf 12013707411) (lf 12013707411)) (node (lf 4094124061) (lf 945830694914506760) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 127558314950744) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 936839987327221798) (lf 17249050849) (lf 17249050849))) (node (node (lf 33537050976269) (lf 117657408552976) (lf 33537050976269) (lf 33537050976269)) (node (lf 15570960582) (lf 105013293285396) (lf 15570960582) (lf 15570960582)) (node (lf 16040943819) (lf 8560117987306438590472) (lf 16040943819) (lf 16040943819)) (node (lf 3440943) (lf 114355115524144) (lf 3440943) (lf 3440943)))) (node (node (node (lf 303109) (lf 3309923) (lf 120953527566424) (lf 303109)) (node (lf 1035923583015338118) (lf 119859250413626) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512453668972421138) (lf 14966161450) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7986667575) (lf 936830091722571796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286285) (lf 837759151358033948) (lf 1286285) (lf 1286285)) (node (lf 11363716799950966112276) (lf 8855446067257749012544) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846489067610) (lf 1004423675799896124) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245789) (lf 891802890870849572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286293) (lf 981891934036115520) (lf 1286293) (lf 1286293)) (node (lf 1135012671898730652) (lf 1004393985764278284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 134153237332076) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1098969576329019430) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615939732) (lf 8855274904083629555728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698504331) (lf 90166329212964) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 666609713886167052) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 9002839868166017318962) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 136353267253326) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16376283284) (lf 12818513968) (lf 16376283284) (lf 16376283284)) (node (lf 66528306077753) (lf 7674647256766074994708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 12885426211) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 8855446079352376918102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 111057050468426) (lf 1810589) (lf 1810589)) (node (lf 1007727) (lf 7305739405685070168100) (lf 1007727) (lf 1007727))) (node (node (lf 12416376981) (lf 1135020368882270286) (lf 12416376981) (lf 12416376981)) (node (lf 106115557171361) (lf 990868890211549196) (lf 106115557171361) (lf 106115557171361)) (node (lf 7986798663) (lf 6567779555349635563528) (lf 7986798663) (lf 7986798663)) (node (lf 3408145) (lf 1098981670956531754) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 1269911) (lf 1269911)) (node (lf 14765654156) (lf 1004418176631062564) (lf 14765654156) (lf 14765654156)) (node (lf 62129722499121) (lf 936825693676060684) (lf 62129722499121) (lf 62129722499121)) (node (lf 3211591) (lf 1098976173398786098) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 7718002739) (lf 138555109113976) (lf 7718002739) (lf 7718002739)) (node (lf 999917328870719638) (lf 860288695843356722) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 846758101054357524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 82209907429036952849055752) (lf 16912769148) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 33539064487979) (lf 666607518017028104) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471083827036192) (lf 114356457824336) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 909817290588504100) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 1135030262339436640) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 122605478952980) (lf 47834057990151) (lf 47834057990151)) (node (lf 1621357445551800420) (lf 846751500763267080) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522847) (lf 97863783039024) (lf 3522847) (lf 3522847))) (node (node (lf 6510092321) (lf 9297996768450533867548) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125265038) (lf 122606686961702) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896947) (lf 8560117989505461846028) (lf 7986896947) (lf 7986896947)) (node (lf 3211601) (lf 101162318233656) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 8117459208518689669180) (lf 286725)) (node (lf 1581217) (lf 9150449837458353291292) (lf 1581217) (lf 1581217)) (node (lf 62127843434513) (lf 860290894061338662) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 846753703007846412) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 837769598262853778) (lf 8855274920576303972398) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248956297302) (lf 1004418177570586674) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615675) (lf 9002947938064399990804) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155233932) (lf 878304194132918326) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648923) (lf 1004393985495842824) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564843680) (lf 122609640079442) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067569) (lf 8560226089090658467876) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698127515) (lf 85771570872336) (lf 14698127515) (lf 14698127515)) (node (lf 1468229559387742214) (lf 1004400583371014164) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16712016103) (lf 1098953083654111240) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 1044936275599491120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 1098981670956924988) (lf 7158066364012550996100)) (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 15101206673) (lf 122607894986794) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028069) (lf 8560027921910960783380) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1206980094170578948) (lf 981874338628845584) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094107669) (lf 8855401027962940342330) (lf 4094107669) (lf 4094107669)) (node (lf 120410684874907) (lf 105015709204536) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019293) (lf 801730896981213220) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14161240211) (lf 963877535123947578) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 1044909887320743944) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 134155384815704) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 91265371078694) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280084) (lf 138548129792016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 1044940126843371540) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 846751502642413576) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 127550328864816) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 1099005860212736104) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 113262583201856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569875) (lf 122607492284464) (lf 14698569875) (lf 14698569875)) (node (lf 16577880279) (lf 846758097833033748) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 8043744299713359953998) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810651) (lf 1098983325056270396) (lf 1810651) (lf 1810651)) (node (lf 141304224522429) (lf 990882084149395492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838921751) (lf 1116999922857476160) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1004403881369075724) (lf 1581247) (lf 1581247)) (node (lf 827429) (lf 6936606350433440595976) (lf 827429) (lf 827429)) (node (lf 3227913) (lf 5905973290) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 9150449830861283524624) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 860288694903832612) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 666609717912698892) (lf 16040943823) (lf 16040943823)) (node (lf 3473729) (lf 9002857882564526833714) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 130854635823246) (lf 136353804124246) (lf 130854635823246) (lf 130854635823246)) (node (lf 65426915254355) (lf 127556167467056) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 7453313349478921994260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 44531361898509) (lf 14362894422) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 9298239996915272777818) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1044957722653294666) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 8117396144929766834212) (lf 2105583) (lf 2105583))) (node (node (lf 12416458889) (lf 1117010368419266646) (lf 12416458889) (lf 12416458889)) (node (lf 1153027620231151776) (lf 105012756578316) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257863) (lf 8117306057544056471560) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 120953527566378) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 113260167282716) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465414) (lf 990882084351082532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419314385) (lf 945832893065068556) (lf 141303419314385) (lf 141303419314385)) (node (lf 3162443) (lf 9002857885863061717048) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9518673074317735018500) (lf 3539287) (lf 8560226102284798001212) (lf 9518673074317735018500)) (node (lf 1335331) (lf 8855419025868775440412) (lf 1335331) (lf 1335331)) (node (lf 1513271052884099088) (lf 1004417077253636134) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315699) (lf 990868890010189836) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 734172510832263184) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 9298023799943902789678) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 1004423675128807474) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 8560280123490093989908) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 963870386754863158) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 1004400582565707784) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 115455969452114) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 90167201955876) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 8264843985735028801552) (lf 14698111115) (lf 14698111115)) (node (lf 15503909063) (lf 891794096455729172) (lf 15503909063) (lf 15503909063)) (node (lf 1117024664621465828) (lf 6936804508817045258248) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 990895278289027120) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 8560280153176907939914) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 117659958689846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 63228026216531) (lf 12818513962) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 6789149498030877360148) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155211) (lf 1080971122617221136) (lf 1155211) (lf 1155211)) (node (lf 7852204053) (lf 9298167921729048674362) (lf 7852204053) (lf 7852204053)) (node (lf 9224371956933029609626) (lf 122607895412792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 90165859401764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946329107) (lf 1080971125435793466) (lf 1946329107) (lf 1946329107)) (node (lf 12685107357) (lf 1098953083654496264) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 1098999268176199772) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 828753596807315494) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 7895990169053459496976) (lf 121508719730843) (lf 121508719730843)) (node (lf 1486237360290619402) (lf 122605479493652) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441399517284) (lf 909801898767892488) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424567) (lf 1098999263142838320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 1543577607) (lf 1543577607)) (node (lf 1540260) (lf 131954281152576) (lf 1540260) (lf 1540260)) (node (lf 8929206034056095482002) (lf 122608163455024) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 81369766428692) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301723143) (lf 1080953531236483100) (lf 5301723143) (lf 5301723143)) (node (lf 93696104730989123407855638) (lf 8855446074954330406990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853149) (lf 1004423676470984774) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 6789203550022498926628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1761431) (lf 981897979403911246) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 909804096918732812) (lf 1581121) (lf 1581121)) (node (lf 134155989721252) (lf 666607514862911496) (lf 134155989721252) (lf 134155989721252)) (node (lf 3178765) (lf 936846584397053994) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 9298086833846011674640) (lf 778263) (lf 778263)) (node (lf 14832722061) (lf 891802892548751396) (lf 14832722061) (lf 14832722061)) (node (lf 16040714415) (lf 6789140486433576091660) (lf 16040714415) (lf 16040714415)) (node (lf 3178821) (lf 936846586276347954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 136354072559706) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426915254295) (lf 12818677808) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303956283625) (lf 8117396136133673811988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120705081) (lf 122606552866852) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 945870277333106768) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 8117414159328276348964) (lf 2056431) (lf 2056431))) (node (node (lf 101165137297544) (lf 1080983768276009050) (lf 101165137297544) (lf 101165137297544)) (node (lf 1728707) (lf 1099000914021089292) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 747672312182259720) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 828760191729549360) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627507527822) (lf 131951865233436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644899552838074382) (lf 105014367191076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541456) (lf 76973062094860) (lf 140753663541456) (lf 140753663541456)) (node (lf 3293515) (lf 936849883469054008) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 990895278289256508) (lf 1597573)) (node (lf 417827) (lf 102266258800686) (lf 417827) (lf 417827)) (node (lf 14027448465) (lf 1044957720237375526) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867123) (lf 1098955282677858316) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 909811796654784651) (lf 878297594512916496) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 7852204083) (lf 8855446057362144362542) (lf 7852204083) (lf 7852204083)) (node (lf 67626072694859) (lf 122607492759602) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 9003056024455457079316) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570453523) (lf 1008913531129298998) (lf 5570453523) (lf 5570453523)) (node (lf 4362575931) (lf 1004411577682149384) (lf 4362575931) (lf 4362575931)) (node (lf 13060808272824844976162) (lf 120952655151192) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8657838145) (lf 1044925280752042020) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944730714125) (lf 102264245534736) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027382921) (lf 1004417076045676564) (lf 14027382921) (lf 14027382921)) (node (lf 7315742795) (lf 7748461248061741924360) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 108858899480624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 106501) (lf 3195235) (lf 114356457766992) (lf 106501)) (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (node (lf 1522266157846519826) (lf 127558314950698) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8121147447) (lf 801722100888190996) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 10940022812) (lf 10537246853) (lf 10537246853)) (node (lf 7852040213) (lf 8855401031261475225664) (lf 7852040213) (lf 7852040213)) (node (lf 53332555816989) (lf 105015977639996) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 801730896981262372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220755) (lf 927848738507571264) (lf 1220755) (lf 1220755)) (node (lf 16980123837) (lf 860277698176778252) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 127558314983528) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 91266713583654) (lf 3252619) (lf 3252619))) (node (node (lf 121508719730829) (lf 9297942718657935556624) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772278987) (lf 105014366650404) (lf 15772278987) (lf 15772278987)) (node (lf 7584211047) (lf 990866692060708872) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 6936804531906789441586) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 119860592590926) (lf 1433647) (lf 1433647)) (node (lf 16443482261) (lf 114354578513968) (lf 16443482261) (lf 16443482261)) (node (lf 66528440295481) (lf 1098959680723877908) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 9298239990318203011150) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1098987168514957382) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 801730900873592868) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1117005968225271886) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 105012756414476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 666607518889443336) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1044936275599491114) (lf 3293453) (lf 3293453))) (node (node (lf 1319055) (lf 9150593946049359642640) (lf 1319055) (lf 1319055)) (node (lf 13960298636) (lf 936838888822538276) (lf 13960298636) (lf 13960298636)) (node (lf 70926084186217) (lf 747674507178983436) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293509) (lf 8560280139982768406578) (lf 3293509) (lf 3293509)))) (node (node (node (lf 145136138895364) (lf 3391869) (lf 145136138895364) (lf 145136138895364)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 134153237332016) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284712) (lf 7674692292762348781588) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 82209907356971112272592904) (lf 16644333688) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711688377) (lf 122610311200831) (lf 16711688377) (lf 16711688377)) (node (lf 106390194929471084095537232) (lf 1004423677142073424) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 7674737337554715590692) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 1080987066810892384) (lf 1946378259) (lf 1946378259)) (node (lf 21744091140) (lf 860278798225293332) (lf 21744091140) (lf 21744091140)) (node (lf 66528037642341) (lf 74774038790152) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 97862440861744) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 7600842270470639566876) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092566125297862) (lf 1098968476817285156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 9002812825677532119052) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 945857082723811384) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 8560280145480326545468) (lf 1597575)) (node (lf 1351717) (lf 119858445107246) (lf 1351717) (lf 1351717)) (node (lf 1843409) (lf 12818186282) (lf 1843409) (lf 1843409)) (node (lf 13724936103172250681444) (lf 6789140490831622602772) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887580933094851559428) (lf 878307490117713936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3422855189) (lf 9298023804341949300790) (lf 3422855189) (lf 3422855189)) (node (lf 104576584825608357357895706) (lf 1004411580903374904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 7674593222366639472676) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161191059) (lf 864793393975787578) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 1004418174752014344) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 12818677848) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 91266713206822) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129237020685) (lf 119856431841296) (lf 51129237020685) (lf 51129237020685)) (node (lf 13960265864) (lf 81370236518420) (lf 13960265864) (lf 13960265864)) (node (lf 16846250187) (lf 828737105475076104) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 1044949469739221040) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 3342691) (lf 127550597431384) (lf 9463472261)) (node (lf 1035927981061849222) (lf 123157785346106) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698602707) (lf 134148203995178) (lf 14698602707) (lf 14698602707)) (node (lf 16712130803) (lf 81371108556820) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 11363716799950965997588) (lf 9150593972437638709312) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1567305453124927516) (lf 1044940129527726140) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067245757) (lf 909817289648767012) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1220741) (lf 1008911880586788928) (lf 1220741) (lf 1220741)) (node (lf 532543) (lf 122604942082060) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 134148204101727) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 97859890708522) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939724) (lf 7600923328666862616592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15772246155) (lf 122606552743972) (lf 15772246155) (lf 15772246155)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347)) (node (lf 3350935) (lf 7674692309255023198258) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 138552290541646) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134155184259220) (lf 6376063024) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528305946681) (lf 801722104780570644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892968591) (lf 12886237248) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 9150593984532266614870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 122609103208522) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 7453313358275015016484) (lf 1007711) (lf 1007711))) (node (node (lf 12416376969) (lf 981902379597906006) (lf 12416376969) (lf 12416376969)) (node (lf 141300197728441) (lf 1004423672578670604) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 6789140484234552836104) (lf 7986798631) (lf 7986798631)) (node (lf 3457297) (lf 1044949469739221034) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 95667980976156) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 105014367027236) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 801717702841729036) (lf 62129454063665) (lf 62129454063665)) (node (lf 3227975) (lf 7674692312553558081592) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (node (lf 63225878437907) (lf 7084369475098456277038) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951382) (lf 1004403883919212594) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 9002857866071852417044) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 114908697043081) (lf 16913031292) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439015923739) (lf 1004384089891045384) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564942032) (lf 122609506025552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1827007) (lf 8560199067492894195748) (lf 1827007) (lf 1827007))) (node (node (lf 6107389979) (lf 1117024659922944112) (lf 6107389979) (lf 6107389979)) (node (lf 56630687883271) (lf 105013292957716) (lf 56630687883271) (lf 56630687883271)) (node (lf 1621361843598311524) (lf 936823494652854280) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195173) (lf 1098976173398310960) (lf 3195173) (lf 3195173))) (node (node (lf 1319069) (lf 7896071240443822080028) (lf 1319069) (lf 1319069)) (node (lf 8781650092016033906830) (lf 860285396503117862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 9002839847275296391180) (lf 7718199347) (lf 7718199347)) (node (lf 3244369) (lf 1098979471933505592) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p29754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43f2880c66d0cea1c02084c08b048d041608481d7020943fe10c8049044943f6275820d0a0d05ce2a08545207505be0b781d502e543ee094844e859f0d0c16750f980620dd403987378e6e1f42427c33f109d43de0188374a1eb0dac03380df072542661b584f12132303a879c2d320bd43c63e090ef91061e6a871c82921bf21e43b550d18d221a3c29950cf843608f282fc21b20bd43361a38368a1971524339858ea18305ec24f43fb89e2037c1fd509980da0e4a7fdc697088a12b27fbc4e303fa213c27d8feb8f9220be418882e9cdb0cdc366484f83fa0d6a421c14d040e0bc40b847db8d1a05fc18147918b7e1c023c0c4ed06921a7c38041c38c2204a414541c18382074c0e147458a2e438c2d7473d8ac2016c1c3473790e61d1233fc5c50bdd088633f82211ff61e0c39e87d70a963b9401e90d08cff08847fd854b2199145603683a2844308846cc80310a2a3fac29a8ffd06ea1f4c39b884f0b2e43847c2467b8cfe1b9433d47338e361b2a397d0d70f01145628a82211b32433c7ff85350a3e146c86887cf0fa21f4c39787330e6e1f6c421884f0f223fe473683c921963fbc7fe86ad0bb242642d3454f8ae6153a736c791219e088486887d30e6e207c7fb8e6d091e3fe47ff85731ffa1ab4260819f1bf60f341d24ff7891e433c7ff851521a21f4439987450f9e1cbc40085730a9e430408590df023e10ec7fb50c184423664290851f0092009c02680768f2343443e887330ffa131c28a82211b32147c28d83c907960f3c1ef8ffd1fde37ec07785d9081d145629a83711ffa1f4c39b87530f9e1cbc41a87db0f2208846cc80911bf63d5410a80830042433c7ff859921d614547f78fbb21964302876c6ad0b5d43ae01580ef01453fa684787ce8a2b148428e90ea8443433c7ff8fe90bf23eec28a85130442020c01085350a4214741b887cf0e5e1e447aa90eb84920bec1464fe99fd23ff2874c37121cf1f5c39e878312053fa629a83710f9e1f4c3978737106a213c7aa82150b32145c2d585570bb23fa41cb8feea1cb213c39b87d306e1438e4258871106943862ed85aaa1bf17dc2fc8ff702523eea86ac5d9216f165c2d54221a16e3b948678fff0442010415b8e6c844342dc7728221219e3ffc290851f004e0adc15090df1cd942de11090cf1ffe148428f80431ffa009c85b8ffd0a6a43546fd824d1fc23d5435785990b52213c39b87d3216239b414e90df823a3eea86ac03706f21f4c39b884f0b5616647aa50d38b3216aa797c20702d91e4e2ed857c84433d5411080611e5e3ff410980631fd2155c0268f8504b21e4c84242219eaa434c0308f2f04423b947fe80631fd2084c2ab804d219e3ffc29a859921aa1664109824d1fc23e1435785db04b216a4118906d109543761ba90db8b5e43663e990d790ca213a86acdfb010a0dd43e7872f0f224354123422180c23cbc10985350441435612c8f84a1a71e0c39e87d721a314d41bb50cf8a6a1534772803d218a1534866cee5007a14d448150bba1761e42865c3df07e23fa42ab80530709432612490c78f221cbc3e78378a18b1e0c861c73d0fae0de2860c277042e14d4290851f0a32329c2fc85170aae15647f48f2f00da0e4c11f90bf8c9e056417050bd81da028a3f3c7e7217721c43e750b99b3203b47c250b78bb63e1285ac037042a151c11050b382c2056c0f750b18a8a42be01d8378a15b183c34f828ca157193c0ac847ea15307dc0e884f90eea220c413476590aa1d923bbc1d1103221e43bb50a7814e1f9c438874e8cdf19a43378700a14b067c05450a3882a42862e185eea13f1714134509d89d6141a2d8c56905ae01a411f45ad8b62142c2d645f382c605740f745ed8bda1b9c2f9509b8b2e16ba84cc50f0af9046608d811903dd422e2bf8787a1161e1a1fdc5cf07f5425e1a685cf04d11b561a682668da71b4c37186d4a0a30874828478f89e20fea3a0c7410f1d1f8e41287e2a0e341c43c850958dc2178c44090939106215a848c8710fcd423e39787daa11b001c00085590461422e43888409d5716642cb8eaaa11321c43c850878fba1fa283bc59920ed421600380030b32091a841c6af0b5d201e0a781ee8e731ce440350818afe41fe3998842a0fb15fc288861e8fbb1ccc3ee507b8cb637c283cc597076141de42585aea0eb0ec43f78796a0e71f9c838c871109541be38385e28f271e4c118478990e61e22131c34d04c51fbe39e87ee8f271e244398792a0db21c43c3506b90ca1e52834c5590afd03f607e9067905a419642d875e82af054c0ab802682a305540a88026a0c7052c0a4802686cf0d1c1b35061818a09ac07d505f80da08fa82ec4ed082a0ed41fd505b8f6a220c43a4359867e0d6282cc11d0515415e37586e704cd28d682b82ef05d228d282bca5105d628aa82ac4110725414e2ef85dd2001414608e86070515413e0ea81dd037d3ede0eb81df037d240e1088220915f240c7db88af1dea0a4c7e34fbd8dd61b8c18849039f7a0aa414882a51db122be14b82ad1da1225e44b8945113e09bc4804897912e240c13588ae9f6f3edc7decfbd053a0acc7674fbd9dda0a647de49ab84e226aa7dbcedb1f6e0a847f3504da09a17742ec8f90a09b3e4c2ef9022912f09b41388896a0971bac374806500d207ba4dac26d04e226d2824c1fd06ad) (ReplayFast.packedGroup 6 0x99e10d82669fef086c8bf423d843608f22fec2130bf922361a6912a9117086c8b5488980664292443c53f21d9220e19f8ff689a713ac269487980620dda3c8c6910f2121de045907490e70d1489b430d869a0c32438c33f221121ae27790988213166c08448658e5217ba42dc4e5218120c629e890286b70cfc1ad425d868a0972124c2150491092e10a824a848f0854123482583f2418227dc4e309f50b461a182d08467084c1194231842608c2117c213045d097e1a2825e859b0d0c166425b868a096a40dc33f20910d5e19f835686ab0cfc1aa4353867e0d4a3e6c03b06e5126e272849a893f139424f43eb89d20faa3bac7cd0ee91f2e3e687ca8f7b1f343de47b38f9a1eca3d1c7cd0f451d8e3e6876283a320c40e8477190621dc23fcc8310ff11efe418881a8ec320c43b0400f8f7e003a3d2c7bf0f491e163df87848eb31efc3ac474d8f7e1d3239dc8250e751d5e412875690b3216c42c47f790b61fda3cfc85b0f3d1ea643587a890c321e443b481990f220623dbc8790f6d20ee441883a8e7f220c39f48179106205a405c88310151fce44187f28f6b220c3da47ab91061eaa42ac85510c1208642a8820902b215440a481f90ca207a3ffc8650ffd1fae43287ea8ea721943a9481390e6204a3fec8730ff920d643888348e5b21c4396480190e22002370c8890dc1221644686e091032214370483f91161b8241ec8870dc120ee44086e08a2f20ec28b4837906e145a41ac8350a2d1df641f85168ef720f428b41d18ef607423bcc77903a11dd63be81d08e7f1dd40e8400f8e7e003a39dc73b001d1cd639a800e8e631cc4007472d8e5a003a3b5c1f709c613ec41488790ed605e40d388770d0e1adc41388830f6a0a8c181c34106050c161a0830489431394250449d89ca127223ac4e708e911de273847687d313a41f443ef89d20fba1f3c4e907cd0fb627483ec89f3138c27c44f789c613da728c1fd1ca1456e1a4915a8a0f13ac2834369841a0da28a1c4eb2285450610d9140a23b13bc88e513d869244f2879c57121e5441e0fd9106909f1c5c42751158b36445287dc61121f542b610e90ac8fb70d043ed4ffb89da3fea84fc34d213d09961a68264844b086411243ff89e20ffa254c4ed09510f261b683c8a0b3087482c43f989e20fe21fbc4f107ed0ff627883fc85bf0d2c16f42e386960b8a172c34b05c90c4e1a48312a30f0d24186430b86920c2a11fc21b047d08ee10d823a8483086c1204287843a0a1a145c21d0515113e1b7844e8473086c11c448389de120a240c4ef090111fe277847e85bb0d2c16e42e186960b82147c21d051d0a2610e8288851b0874146439386d60e4a23dc4ef08f511f6277847c86c70d1c1b14365868e0d921b0c34706c1140e2758502a0bb170c82e44b189da12c2256c4ed095912ae27684aa895f13b4257450189d6140227fc4eb09fd14162758504a2cf0dac8b34f8f85ea3e3a8c2c54d21fd442e101910aa15713bc85541c3843a070a85fc34b217d16c610d85b0a30713ac2689142a30315243174267847208fc2b68266a2ff1e5411f8569074545f609e816aa2f7108433f423d8a32152c28a823ca2f3047c08c911d21e945de2a4858f22eb1494317480d906220323d7c86b0f5d45ce2e285eaa2e308e411d80110a320892431c7d710c545be17c916d840e0d9a8b5c06522ca433a8b4c20902e114560308514a2cf01b42b88392a2cb036c06b8026a2c7149c00f90ce9f1f0d2c322814d05c13946271871709f1134e26985029bd739447c7819d1bd5452e0a7914aa2c307d418c915f82f2069a8aec1f71066069c3b9c7cd0ee545160fe9144a2b71a5418644fd89c613f28acc5c10b7e14ca8abc34b029a0b728aac82b10d321ac43451538ad2163a8a8c6e50dda1b2a8a7c36f08b945360c180ab0371452e277864b071e12028a4c20902d9451e38d8791227e14ca8a2c4e30e2e13e47f58358861f0d2418751438412140a3ccc7bf0f314506030823ea27f15bc2b68700951b09bc546513d8d2a0c3a3c8c71b0f2144ee2ab80530afe01dc89cc8470e9720943a55093843615a411d479ba1261e6a89bc0c504bd17f62af85fd0592145c1198741107d0c461a48310a26b0d2434a8310a26706140df51318e0a186c35b4269869a09a2897c34704060d82896c53b0afd44ae13291298b9a1724299512788ca122a892c215010a0922283c42b0e4e141a1f9c3a507460fcc1c95055874a41541d143698e560da21bbc53b06ed448e8918d7b01de3782891c0f101e63512890c6ed0dc619f288fc7070d6d44760a7847ea2370d243018607062541d62cd90752229446601b8374a22f074c0ee816aa22b08540458248a227181422d50c98a82166410a8085006e43223ebc8250fad44460e981dd02e1417e2a6862e90731f643b3c7bf0ecd1e562b8905e8f171c7c368475f881207ec38984e30b760d1406282fb104e20b4441885b0eea1e6c440875f10b2443412f80f901f617842f1855900a2021401585990a6e09243cb8795104a219439d88390f16003c28b8233028a18ec0e886e102ea1a04188510f8e5608341b3510d8b760d1413780c504b9442e19c871f06cd44263858356a20f138c389840909f50dd62a08374a1d7021487550838a7e420a882d0d10e321c02881c36b09e213bc1c950fd8e56)) (q (ReplayFast.packedGroup 6 0x20ea982c71503f209c490a5303807a43a2980c21b04c9182e307860aa5ff459436a52fd8c4a18b4894529f8ae6176c94f83a2a5f7034492a45178e72145a97cc14f02d54bde37286f50bd54abe25a86850e1207dc9208329255d4bd6049808d07ad4afe0fd80c7257e13f2979c20706c14bc6028803100ee1cdc1b952ef83221a7c25652ed8e3218a433c52b18e124ac2975d1e306b54ba60bc868706054b9e38484b509f54b960f98827105a1cfc832819701ed412e373904b04d149ae0fd840524d54b8e25d81a8a5c31edc44052df8a8e0de235dd19f0d751dbe42c876ea00318dc1684dc59b8a400432f90469b8b196c3319004901b06840d18dc488eb18d496d886d105e203427e81c708e94b760ac8482a3431a148d052db8c6a199a091c127024607ba8bec43f08f52aa63438685155106161a4818503dd2b560c2831093af07fc0a0917c939b273457489db080a2b524e6c9cd0812101c56849cd93ae100c4e652d98b9e037c1fe48638a8a0de4431861ea54f051c953527da4fa0de28f0c1fd23c14836346920ca5af137c368513d830a44f296ac1f9221a1c5487787c106b5496e41d925aa5a7031c0f9840524824b4683380f8a59f051c31e81d10f620b3a966c137027e009a3bcc77901f14b2e21f847ea593014411952c7888e116a954c5cf25514b1613192c383ca0b92960c26f0bc14a5e94b81a6a57f0fac3fbc7f7105944ce05e832f22654af620f8500a57709e43ed52b984f20c0a95bc11d050d4ad60ac8480a567053c24052b189f24abe8cf86b6a3431c248d04fc184f23f02956d16504d14aae1b7836d09554aa606f8268a26f137409e8335017a07020a0c4dd03ba052c0a491fb028244da953c63d059d4a9619a8366a547107c95144af877a063c25752a389a2140294ec3b525394a863ba87faa53f01c407d51b7a36e03ea94ec6e30dce4a6e25781df0f1d2aae3438685155546ae07d91ab034d4a6690781a8a52f1dc43dd5295898e4a4e1da83d2a523131c257528f874e02641eb528d86560d828fac4c723e91dae25d876aa517077c2574837a25a41fc41b524987da0fac2ab924907654a260be8302a4cf0cac933528781be46c2942c03706f24a0e05192818eb21f6293fc7d906f11cee39d879682ef04bc0bb527d8afe49ee83f87d080bb010402e8026a4f304b430a842d08b91c9e39384fea4ef0ed428084ff03a61b8c25744698f7e05ec34281d108d2127293ac14d02d9474e0fe91d2a4e72064414527186b249be0d4926d8ee21f22935c0c701f149a638d867ea4cf48ec1b381d303ae48e2932c6ef0da9498e0eb8366a4c308d41408026a4bf06040c18026837f061c0df4779a0ca1de292ec22705c51fd640c87f4a4b7215c2f052598dca1bb436848538eb2214a92bc6470e0149562de83ea8c17182c38052538e520d9a928c5bd04b9493e1019132a49b02641ed477fa0fe1dfa925c82f09f949263f7877aa48f10fc25686ed08fd45e606285bb22f144d636a81df22694916193870b06b1490e062826b01f1490625d923f8e1213ea91ec71f22d948ee37186e70622077c36a475f84de1d7a91cc6d50dde0c42403c4ef100d48de1ac86b9246b21843e14139827604e2919d05d076a037406c84ab088e009a918c7f9107d136638e841f09b148be26b8205245b1cac2814751814e15fc83f8750a457135c1028500a37b46f42f05229887e44728fcc41123f1050605c81410375489e1d383eaa44b1c7426a84fea3fb135438e91fca44743bc3ad522181a20fb28e3c71d238d487e34f84b082ef05dc0d3521d881209c48e9521b829a0b828e6c5b92399486620f90fca42f09ac062921586b2478c07c52138b7609b48f5885f0bc1484626884fea41f1dcc43f520d82fe127a905c1d703ca05aa904c14d05c5481e03090cea343468427d52058ad2433a282c5c322cd136610284d90a09480e2dc83eaa40305ec25c91ff8d0a127a397c72f0b5d475e0fb91d6a3fb083428151fb83fe04f40dd51f9876a0fea8fbc85d0bc547d61da91f383221a7c25751f187120ff48f7c6f5090147b605a8106a3d707d48f4c71506b1479e2118106a3cb031c1ac80fb23c71d843e451e18e2e0d628efc0430449477604c91db874e0f6a8ecc62d0d950f9e1d3837b07cd475e88390e30351475641787a0a3a71c5c8e78358a3a305bc0a682f8a39f3fac27d51cd818e0faa8e5c8590bc547264318370a38f13548a151c58d2612ba42fc7cb10bd470e39687cea383082c2138504a37f010c8c851bda37213f28ddc4fb237320bc42e51b78fe61d6a8dac0d32367171436a51b18b9e1b528d7c5bd04bd46b63f983eca35741943b751a98e721f528d3c32b05194696342849ca34707940b851a18d72467e4308828a33b441c8cdd06701f5466621085ec86d30d1c1b4519786f246563eb877a8f331e643be5193809246462a58224a31f04dc0b6518d9f123d048648de080bf1cfc413405d80ba017c0f741398272009a8c5c73b0ef5462610390cc81fb102407e9106a2ff074441f517981f217843b1885ea2d712cc230514783fe45f289bc0ad004d44ae1c48480a213031c07d50ed8e1212ec27c50c184d2427c2e6858ea153171413250a5883e427284cc1290c220a323afc3490ebd41f61a69178a0eb086c8a3506189c642a2824c53920f9) (ReplayFast.packedGroup 6 0x67c0ce8d29198249e469d86c9079634740b6816b08ca3344938807f0a32148c2928225079218bc5f6802105ea0a7c1458c92819f11cc23883e507c645fa065c0cb019e1cb256ec8550c3d2ad627784ed166d272e2a1930287431194668410393962ad45b284b3074234dc88c87d5102a040c1e58ce715ba122468e4adda2321f3c84893850fb21d6401b93a30dd213bc0ed85b927124edc13890cd14912b2e068925082071bec3748102956b272c37d86e907a2040a4e5c3a1139607a44e8c1db02d9272e69484ef09da04f44e589e9096e29824e5ccad0dd213ac27781db0dee19f456f82ef219a2ad2081c5e919f64ed427784f113a2272c5658103080a274a506d1b909f50e8650683a0907320e40994aa78912204e40987d0941b1bec37485ea874313ac27792e115ba31ac1d08cfb141a2adc553842313a52a9e27786fb03da09ac36a8a92941b13ac2778add0dd2076c17b836706564a945708315066e2a9c506870f0ed62b8a081c1ed03b6100408153b9a3960d6a9dbc7130812441c8dcd1b90bc54b8637481db25c24edc1b3832b254a0c5419b871309de13c452a8a3b13d229a4201876aa76f31ac0f684ef03b64edc4ce80b523cd4ede1388a48a5c313ac2778a62a5771a3497092ba874313c42778acb03da076c20084050742041c4e949cb83da13bc0ed84f10806102408189ca93a307b427584ef03b613c45648add080e2744081c08102054ed667d84eb09de13c41d08ac915ba101c4e8808107490e8667d84ef09e24ed469483cf1a6e339c2a093b9080610244e58081276e0e829dcc4ef09e22b2c20283e113a6334404093b7a2ce2ca49b98c16a76b13d468e53b38e2a0d528e5d1cb0f8d4ec60fe87170d0a12d41929309246a1ada9d7c25904614eb627784ed0bea17dc5aa93ab823e113a59bc36f21f501d62be8b3700e94ea65a6916716794e9e29d9302a74b1a7c0c88310a46f1c2c3429236a747165c9d0c54126f94e7e18b82a30fb54e7610382f721994e6e20d83fca73349ec2be53978a764d929cac05b04614e4e2b493829abb1edc1814d519aa20a841518d4c9aa3354415b8d5c8eab1d943aa53918e4219dc37a85e8a71f10e40058386a71b1a4c254538b8a4a08fa9c4c08701454e1e2ac805104614e160439078a7070b4c11f53818d2a1b323c4c55925911cc63c48730a6a30b4c14552dd8c9e4b72938c39300c60e925fac18d06152fbe8d4837897cb1c5c27d4bcb84b231725e3d34b03c12f060fa927096e3045c5b84bb78a8e00f44814b718bfe10ea59bc26f04612abe2a38aad807a0de254fc5990b5d21be1ad82918f9621ba0f0c1b717820a440f08b7105362f2a0f0c1b705222f2c5e086f30dd60d2c1a3829d17ea078418f8279062e2a7c22b86d083c32f2c14e8bf50de60d2437581d903c2115422b84ad17ca140c09e8aaf0da22ab2557c349068e0c9419489f8955b2ab455784b713f92c069af912c950714341bc4291836e0a445e38b0116e200ec59b8bb70fae2a0a580cbef0a822ddc0b28b0126a24dfe0289354a647114c3654bb790a20d241a38bef176e15042cc80bd067a34f635185ae95070dd45f74291978234f459b8b7116ee0b0c1a4834b069a0d1c148829717962fd40d9833d176e2eec12c8a7f05de18a45414d3d852a2f02603c7410fb106de9a58d3d180e2cdc1a4834b068e4adc1448b710c0e2fd45db932327020cf40db937f17ca1ab45f7538197ea2dc4351937f97de16649bad37510a216ba991cbf516e20ad45e54d3d8a8a0d241a58541264634f29bec37926f743642d55379836e0cf29bbc379235210e29bac7d721614dce02890f8a6e30d241a59322a6df0d241a592b6a6db014403b536b8fb24da63c28830a18b00f48628830a6cf166444353658cc615fa9b1c08707614d862be935f908e4d763eb837095f300c401b8af8a6b7155c2be5359a6b22142429c0a710a6426a99fd33f10994d663ab9340a6a7421c1d85171843645c2986c7970eae4c825bbcb7726a64c329abc6ad21354d569a38378a6a70d2c5bb834d21254d4601e803116014d3e3028532a69b079c0ec8170a69700f42a390e88f33166c3cc9114a69300c49a3c7d9266b1d3403b49bd86920d2c4de82791375430e8618846a61b4c3499a83a28af741fc2bd479b84de4b043cd8872a68b14ac3174bb386960d1c5d9534380a601da9a0c08501454cfe83f857c8eff1dfc2be533d8b3220d299dc43926731ce43f0533789d203440e8533586960d34999c57100da0902998c58d0ced4cbe2ab8380a65b17642d5532b8116166c1d9532986920d2c993c1290c220a3a2d4d0d70b514c9629b90e0a647181c1445321810a029a98fc59922494c763ac87d906e94c6e2ab931980a60e1a98bc55722594c3e2ff81170871306e35181950679301e1a4834b05120a1c28e8c03802a08925d9cbb305f12ffe0f381d902d52ece37586f90ced2dde9878bff06920d2c1a3931717660a4c14f82a10532300c5bb8c1b180e0be409e862906794c5e9878bff0dd60d2c37c8347262e306c151829716ee300c87f82f90b1619da98bc1e703b2461498ac54d044a010c0b5531380864c462a68224a61f0d241a58289050e4adc28e8607002a2ddc1128c1b056e2eca986c34b069a4c2e0308238a58316ec9605309864a21c2983c3410d0e))) (q (q (ReplayFast.packedGroup 6 0xd469b8cd516fa001c6688537074e2e9401b91ad24f900d669b803519aa001c2898bb90d562fa493c8bf9006e1664042853721ba0de486487cf0fb20bec400875915c6029c5e284b916e211545ee46ab9772166429b803706f21f4c86b83cb265a2f62289c00719aa34dc3558c310a26115c3b98c409557168c2bc47738a6e00dc1bc87d120fe196c1e58c2d0bb2160a289c0071a6e14dc01b8cd50d560de43e990d70fb21d643e790890a2612cc37484e10dee13b410a80850b32115c93f931f0146437499085ab106a19dc1a082fb155605e419081f30baa175c2aa81a70ee62212289c4530a6e144c2fa803706f21f3c8448cf10bee17fc22b8c991882047498f82fb051933c629b803706f21f4c86b932d079633c2618c4531862341c2fb84571a4d30c66188537042a166488c87cf106a15642ab8c36965349ec89646ab800e346435580370a6e13bc27883790fa241fc93e93170ab230ac8b38bfa906f1ab430f46ab9a32001c35585110a6e00dc93e46ab9a32001c2cc80850a6e138401b88370aa615542ac8b2906f2437486487cf0fb21f4c35586a7068242243ac90d7110a091c9a090e10f4621ca41bc599042a14dc41b5231a32a44628d6c599010a00dc29b84eb09c213b427890dd24fe0de435586a70c661f3c3ec87d321121d6486b931f048e4c849a0932d0b560d0425c84bb018a1754566923124a9346600391ad0cb630c468c9279a4f24d9a8d6c007230a46b293fc599042a14dc1bc87cf0fa620d486b85750b5546b629b8c41006e0de42cc87d321ae438463d4d37800e14ec01b8007006a0de45d78bf3230a34dc6a051ab89de13c42ac855717d9436e3ec8759268134ee5738d1d896e2baa01ac035000e14f493f803526d2001a3bfc77f1205335601b80071a3a335429c83791a6f1f4483f8d2309de13c432d912d262e15645f64d2987c2040a66ad24d19aa347422b8d409a3b335492680071a3a115c6768d0d18f534760038d1d0a6e143c2cb8c5519be176c88c865b0af715ec3e84d1d800e14dc68e8c550bb64dec88c4d1da49a3354003853708a612cc0438379274634743e787d90fa617642ed85d500e242443ac90d718b64e141d99389014e420c24c80c701d60e8c0d3837b235a1da268ec0870a6e0de49d187cf0fb21f4c2ec85db21221d6486b8c5b270a0ecc9c480a72106126406381f3235534362ed93a299f715642ab8ce7976a459c5e84cd5975e2e4c00380372746176c5c14cd189de13c42ac855716f2459c5c84ccda5420faa649c5130a1e4e3a61bc4ef09e2304c8b38ccc97db30648b38cd4975713bc2788c1d22ce33625b2c4ef09da4eaa594c4ef09e215642ab8887982a459c667483d89de13c48b38c15072e01445924805806e029c3ac927e8fcf12445b8443b823a0a32218c53d06f200d49b5442f8eb2029a1d0c19f26410e1698e932086ff21a441e410380b615841c2400786fe339c69b8597000e34a41d08d0d092210bc0818d3b0bee10ec006800507660ec63f3837482070ec40818bec885f165c40287390fd61f541d9800306e90ec61d891851755040e0038d29074234341bf8ce7092234dc2cb803d02050f9635985ae8763001c69483a11a1a0dfc67384911a6e165c01d810386ea1f3c848810307650e860038d291a6e13bc276836f21f6324c1d08bab0076043c1ba87d90ece04cc0cf81a1053e0f945b243a1800e34a469b854106fe339c2cb84551a761ab486d8370800f001c1bf8ce70207022c61b4007a76a1f3c8488d3706fe339c2cb81e903b60ecc0038bab0742343468e810302d50e8627784ed06de43ec22888871925040e08183b108ca33ec1cb8cd0800f0dfc6738d370b2e4ed43e7909107661504081813f08a6115c6868d1d1a7610c42178465074233440038031106a2ca42a893bb80c6440a9dacd37214f15041b843b19a6e15040818431085e429c59483b124a31f3c1b843b19a6e15041bf8ce70b2e13bc278909107620f84668916700c6305c88182130aa220d2853cd370a820dfc673859709de13c401890f70f9e42441d883e119a2459c60b821300a21cb2660d0a7076532b655a8458874313c4277810308ca33448b38c1704261cb4026805122062ca428c8165044a32b41568bec86ff13bc27684f1186e0e84686837f1756047c2298455089e34a469d852b0a8a0f240488b65006e0de43e990d726ce34da635c52b089d0dfe69b84ef09da0db41d08d0d21f6324c278837f079200842278605110f0a8c69d437f8a8230dc2cc888716ca00cc04284ef09da0db41d08d0d21f6324c08782150206148c295844f0036446486491030f9e3344396837f04fa20d2443c4ef09da0db41d08d0d21f6324c0878d37079e34a42a0803b06f21f643b3813303420a7c1f2c88719810e8608184f109da0f945b283cd01220f2429183a0910f09345f643a189de13c468e927107410f961f28bab1a6e31ac92888871a512a561368a94910f30dc2cc91851a7649e444352e18a824372928c3e5175634dc9288102a4f321443eb9118a4a330dc2cc821509de13c422b83cb1a3a34ec2a0911908ca17dc3e78cd1106a15449384c6b97da34dc01a854321ce4462571c11d15c3181c14643e587ca34da56fc7d506e50f961f28033022204cc3b287d522310f96096810303d213bc0ed84ed09e2) (ReplayFast.packedGroup 6 0xf4605437d8aa20dec2b980550a261dcc1d0905105a61154133853b04822fec1be8bc9194a32bc650803d08ca165c1bc87cf211e42441c380090766124422b8caa86fb15441bd857300aa144c3b98455074241441698bfb04ce1bdc374867d06fa2f745ea8adb0922115c5f4437d8cc614ec120803d24f9099e29d930317c501562a8837b0ae6099c02a839c84cf304c1338c8b053e4c4c5f142678742304c9898be30556099c65440cb85e205b202ac40100aa032c2a8853b00760de43ea881509121f643b382410f9e423c1c3800b0266304c09683a103d2076c0b693130c2a13bc276826714c215e495786c914d1032e02a84510aa214ec01d83790fa241fc120846518b615f42ed8d1080ab100460980710aa214ec01d83790fa241fc3ea88150fb21d9c3e7908f01024c4c3c98c19021604cc02a855108da14ec01d83790fb21d9c09987d120fe1f3c12084eb09c213b4278912d0afa121452c8a6b11d626841be85b902f6032c0f9872d07562cf466685db15e5015612084ef09c213b41c3848900b201542be8a61133a30348838af725c9306627784ed182b18142274c138aa20dec61b4c0d825a13bc27684b3096e116c09986050216113a604c6070c5d2cf629d803b06f21f643c2890317e52bc62a68661808e08922ebc8350b222daa2bcc579178a0ac46414579853e0a6c5e643a1982613bc27685730a760e841b790fb180215e41bc87d90fa21d9c83f85d70ee60a8c60e8451182a043c3308b3d033e04ca330c4ed074213bc1b790fb180214ec2b9857906f21f4483f85d70ee60a8c60e810f08a230543ec87670266068414f8c09049a2ed22ebc24108aa30f48964579807600f42898bb4874314ec2a88241182211941d088030e721f743ea8387093300041bc43a18aa23044232853b0ae60e846068af1048213846278b3d006a00cc043837902221f3c3ec87d1087210dc847875920fe17ec3448499070e0e0402c805507c63064053819b03a220fc33085d70af1313e2a8837b0ae60e74232853b0742303412083710f9e423c8488387192600241d9849107a230521d0c55106f615cc62783a08a2f145c21c4c4f87960e721d0c5730aa20dec5fd8b3d074200d25fdc3cd07390e8660a8bfb0aa20dec2b9839d0a7600ec1bc83cd0fb22cf43ac83a0987b307432d8c1284cf018416986ff03da099a5fec51d04492fb601693428aa314ec2a84793825a116a2a8c551187a21e43e8907f04822fb43c98bfc986f15cc1d14c3189de13c46734c0f805e14f43c9936910912fb627784f117d92ff627784f118a2459c5fe4bab805e20c22a8c55117564e9c5e8455189de13c48b38397181e15442ef8bfc8aa315cc2a887730a7600ec1bc87d120fe09042be4c2d856230222a8c4f109de459c1cb8c0f0aa2148c2b9812d006a144c6168bb518322dac01e85d9274630325d5c5510a32477a2a8c573277615446278c55186230dc5e8851326260abc5d54c378aa2313c62a8c31048214f401e8c371817198c93e4551a776302c03081e90dee09dc2a882e1047d2e5e1498bd08aa34eec2a88b9717a24c4c1518baa972f0a7c2a8c57302ca1dca120c5730aa215642ab8c73187a4eec1208513172e14249814c55a7763162120c5590aae31cc61e8551181631545cb91df262614745d582af054630c41208c4e98ab0a7c1558c4f18aa30c2675c44f08b9335600d828a98e701c40ed81e918e63346096816a84831bec0f68c0b05a60a2c00d86d5048131ce2b98513172e00bc43c850921cd313e27784f1189d31666058c5580c24e0a2d4c5a90fa5313e6429167180130f627784f1162e459c5834c3189de13c464f9167180930b627784f1275130868368742972f13bc2788cfa95b713bc276866308ca2b6a5c9c2d305112dae27684f101220f223b9c51316ea4e9c0034513800e144c3b98b4319a214ec5d783cf07a22e4c5cb85d9267e43525a6d27107392d0e2898773167e0f4427784f124e2146487f4b3f87a20e723b9c513006a001c37486f7166a2dac29b8b3f169a115c5b793ad0cee2d6c32d87730bb62d0a59fcb6b000e13bc2789167167a14dc22b8b6f275a49442ac86b1167d2e962cb883492cb423c39e40fd83f603f23b9c55708a62d542778b5b08ca15e44b28841211e200464988348d63085429b933c8a271bc437485130d62461436546b18a2600d43b991850d612dc60f481db02e11ac63588b6f1a8234c4359824d19911ac65b886ad0d622dac1268cc496e32d7c69686af049a32f2573c28b06252a562488ca08ee7144c01a80070df61bc437481db03c617ac3b98a9516e22d7c696824d0bb60d9c65e8311158a0c5c5584a958df607b437481db09da2b9c2ed8b6b049a0d9c36a8a9515752dc63b984ef09da2e942ed85df16d646ac67f824d079a331461e8ceb16e208541b790fb16ca325c2fa82fd0a761e625d2c4eb027a2e923b9c4eb09da2d0c6398c63049a14dc6278c21185a31541e680bd0ee63162616c5992136022c4259089212244541d982fd0922311c55a8c5a974b34745094b7199d6124468847738bb21aae69d8a128a272e945d78035166a001c37d86f103da1ba40ed824d016a2e343688b830daa17ac1b386b30bb62b1454d826b13b900d666a8035000e34dc2898b7d0b3214dc88c87d321ae4cb41e58b968a27)) (q (ReplayFast.packedGroup 6 0xfe2502d41f15460c7450254318e1e1c4455e4e5f8542397aa17c54126e550b62a092e29acb35944e58db49d2b3a542ef85dd207d50ae56283291409508e28c9422a8532b14502832115452aee50484b7157527f618b8323064a27f2a04c6072811509e10c825087e70fcc2b583a2820b02d4082542583ee438aa11c51b0ba150862a090f8a4db07d419193f724da0692937c1f5064649bc9fb541f86460c5c4fd541d86460c94509541b86260cf2a0cc60720bd505e37e86fb282b023c04681eea82704941838286a82309e495353cb83ee4f2aa07c28d05c9503622d84610c0a18baa05c36f08b150269f2845ca80f077c1895405843a24ec9ce891ea807131c25453f38d0a12e40bd93f2a0c312dc0bd9060a803131c97753ff896a287a7fdc4c71ff54ff637786e70d994fee26384aca58b086c10e92c4a7f31fe43e453f783ea0c8c1ab53f583f6101427e4e5185de39429f9c1a7241f483c89850758dfa1bbc37d86f522b241d410e93f282ab0b8416f8155219d4f7e31293dea7e74fcc17246678e0a07dc33353f383ba0c4a9f8c4dd03814fbe10d821d05bd199e19484bb0c36199c27c5297a60e1a1c19088750d6d158e2b1858e9d1b3ccc1908179252d304e1c493dc8b97172c6094e8b9d1a176c74553ed888211fa9f5c53327d30dbc1b5847aa7cf188c29953e5843a0dbc3088532a7c7086c95f53e1888244729efc4db17a94f76220847aa7b7110485545078412141a9ecc0e103dd4f5e0fb898c8ccf20ac414886910c2199c36d9130a7ab1a140bd86b7241e069a9e9c4dd07b94f4631b9306a577139495d53cf8e1e13f29e6c15905c94f2e19490e28d771c3c30d84bb0e3a0ca435d539582ca0e9295dc343257545768ae84fa9ad31c3c53c4c4f989e3c2c71182a31da506b60d68d68a39f1f8c9ca4f698e2e473c40d4f3b8e2613f269dcd3b0bba3cec12c8f68a79342248924e51864639429e3c15905c54e5e8448d1ca72b15849ca4d51824a4e5a40cc1f5064e21c23e1c8190f85082e26e91fa820f082c2138106835b087c6a88d59053e36320d5c1ab038a06b2871c4bb0e3a438c0d6476b8e121daa9e2d16721ea098a9e1c4dd07b54f064d1899b20a7100c4d04ff3a0a63fcc2ed8ff0a77f01a411f53bd854638629dad09905c94eb620f8a72a757110c01353a9899a1b2a9cec19106254e6e03690cea7331cdc03d42d780d20b5a9c3ca790c3629ea3c3c559270e1e1c2be4d699aa235a29cbc30705194e3e263843f08b13a1615186669d073a14741503584f2339a74ad0350bb640da742c5df0bba3a52741ce850bb63a0a9bfc7050c36199a9bdcf0b052e3b4a74ec2a31d394dde3ec936b8e9a4d0a9b4d0d906e91f8e3c687e30e790b5e16b823ea6cf4da42ee9366a6d33c5c2ef8f08a6cf176c78353478f9e423c1c3533f81e643e299ecd0700a24d1a99bc03126fd106620c909ca63b137423052ffa1120422974c0ed21f139467288feb10354b962ac9260a5c7014c87c52d58cba4102967c4db0d9502a6091844e814b02a400180a4a57f034c13152b582420a2a952c50f26494a862ac857d1082211c83687d7211b42341bc527fa7320de293ec00d014d33561698cd5270549de433866680eb01443e787d90fa241b43a6907f00e949c637786e721cd0a3e28e851905a64e0c00d828e8303060409552618a7649f292ad30125fd491689486d4a487139c9674475890a11d2920c21d24c145e61379178a42b07e490a48378a7e20da8d0c4b5234148b620292be8f3716ec3cd521d83ee4b8a0a0c1d50281484e38a9212a42f07e490b476b863e1daa60cc1f71831302e0fd8c0a95e712dc57951d98a7642ba8d6c559272d46ae2a0909aa32f0d1499b50fb84e24b52825c0db2095439e26d91d8a1c307e492150dd83f6487286ac72921993d7e2e1939a9e670c849744c1783ea491238ec1f72481134e38e84d282130854084481b8e2e206a606c41318192d0e0968b4287430e8460b4d3b9ebe09647994d3783f221c48f180f69a3b021468cc599048d341e2a2837899ff193c95a4cfb8ac615943804cf184064a92655c4cb1955339e31b82ce99bf023436a43ed89f61fdc1f64cab887e061c2564c938dea1bbc309915898e707740ea81ba98b716741e44c5980ce07ba1f4c0c7080a0fa262ac0d10b7a0fba628c5590461313e627829f056e3f42627ce870542397261ed18521fe152c5d94c378c160a3260cc4b709f1145e2428516857b09e415e4c138b8e14ca606c4c524ed302e13780c508124b4488348838e2e220a5fdc0c7080e16e41f6420d841a48b25eac6e70dde1b2a5adc7190ced2d56392939c967b080c1b24af78b724eda579c17b0f252b6e0fb81a694c307ec20292e68f2707dc0d445178e1e4b6a133c2b705462f1202ac2410ae614ec02a80350a261dcc22a82670a2e2d6c5f18d231a0e322c108803d0bfe465c2c8859716d6337a28bc2670ae601543b984550a2600d429d85510a2e2d145aa8b3b0bfe045c232803d26ed145e133857300aa1dcc22a85510a2614ec1bd824107462fec28b803d06f21f3c3e8880120fe059422a8241225a198c22b8ca5194231fc3f38caa8a2f2f145ee8bf317aa085c23285ff022e165c28b437d88ca4c3a133c57300aa1dcc289803507424144169826706fa14ec1208b3b168e) (q (ReplayFast.packedGroup 6 0x2c9e27384e30cb60dc44098486964713a427183710fa21ff420585d91a4110360be8b73164e152c5de8b23081a2cb4581803d29562c7422982b715f910363e887fd0f9e424427484e31702529c20680ef18762ce41e78bd2987714d49814b5388a62d4a5dec53521ee2cb4581803d06e92c8e3ea8821177a2cb425e8b22977b1f544108535170212f4a5680f318c12e06a57946101e631c2593c535164e52b40798c6896e705f429a8c3b16e613a427183710fa21ff420585dd18d12dce29a9251100252c461d853516e60dc43ea8821102a139c2718489097a345c2298d0496e730ec2a584e909c62e045b990b10fa21ff420585dd17792e0661d8c3f0bba0adc5c04c3b8a6a52bc01e94b3155e1f3c3ec90910f0a423c6878cd318760adc5d64c3b8a42147c27484e50082047c0138083075e33a40488b69216a30ea669c4e909ce0134031838319a552bea578d34a9670de48d494b189ca139c2fb8434a95f152c5f854ad89d2138c20687ff06e112f627284e3097952ae27284e70bee52ac1ba44bd8d5a12f2a55d1a9086952a640a87e0a94f13a4272859707594cbe27484e7265d529640a8488a94713942738111086d528608f8026a91b014c1c1546189d2138c55787ff081930fe27484e3291905f663c84e909c630fc69f85990bba15042d59461081502268448089049205f4396549f8e3e0d8a1d9c59707654d260289348a93b12ec19390dca2871c8c8a1549b8e2613eaa4cd1df292f14649034f6983fa3da2a4ac34b0c8a1c02280c2090a01524e3258480a9230dbc22191648c1b18343048700a91f191c380860d0905523655787ff0815522e2b4823e8fff1ffc3e946018c06180438051af8e4219fa654c0d1235d329e6548ca703dd5226320863f0a65521e2dc84070bc14bae0fc92eaa90b0bd49045483871244ac0f283fca5d74bac07d548184e2512aa3fc58728fd37363898dcc90df1c3c177886f0a2d51fe2c590d0a8fb1c6436553bd87124b626e6c1fb081213f26ddcdbb05463732753d3bd1d4d01ee321848080f301ec0008078a8f7060c51189a304d6293aa3cd1170375060e0c1827104da264a0c1ca1904de266209dc7230a0504e609d8135069a45940f78183027151de980802722ca0184134547594a226941388a78a8e7086c134547183f2217a60ac36d07b51eb62308c1508b5135e0fc8358859f4bac07c4169829a05a207bc1f901ee478c1ab420589ae081495e41c7880e4c120e2c1c7038a1eb20e5c7c50f821ebc3da81cb059d51be37786e30bd551b62c2858921a14ed626d86d282b3056467f90ab227a4ed27c6d04d1f1951ae37786e30bdd51a60a682e480ab0154003509d84121c8c84e4a0d8e2607dc50641a3833e068c723456b86d615aaa33c9e514a60c8451c4a138636284a562c7130e122b12572ca03158212e455c4a1195ca2bac25c8a10a8cb29dc25c89eca8a700b41bc543f8a8e514a54dc70f15354fb632393eca8631c34a1853dd8c8e4f72910c5bd24414f860188d06a78f191c9f0539b8c9e4f1a89ec57127350cce199913ca53f176494f40cf89d2033a234c4e508d133362748ccca4674aac9195055a87e41521f9d43f07e515ae2b58532a8c71c3c27c54618ffa213286dc03721b60de2a2fd4450cbe198c7d944a5894a064aa2ec38919fd207e40f87d292cb25943e740a1801a0282a2dc03b007a388a51ec17b02f228f22b6c56d047546ee38991bb0bc151662a5856290bf217c8f45457949a28c41768a7490bf217ca23518b80b6462aa2ac5451e31514e2a0853b1e2d51468318170a89f43dc9ccc0312731472e38a91cb23d551360bd84b715b5512e38a835aa8934d2c76254478e2a1782a22cf851f4e19747d551bd8e2646f2a21c1fd0e2e13f47f591e0a883217c8f4543f86d60e8a9f9c0b507ad4fae094845ca6ff0cc4127526f8d0a05ec25c849c820f02d40834419841210628cfd3e127d537fe0788dfe8f5b1eb46734fd7868218dc1758279110a1ecc3de8a8d99ce072e0e5830293732a3413889b89cdb061c8fd4ad5865e2b526aed19f22612b0e241893885230a449bf4abd9bf203b46ca4ab7a1324b7254ec05b046527d619289f48f5b35743d649d3898608324d4c9d31351282618e831f141121263b3884895371c447eb4a91818e03145484a9986524fca549c17b24dd2a3e2ef85dd208d2a364dc826b1535280625a8a00936f26dc4e449f5863e2a8a4e9c9f504e2274a545c3150da11e2e19b84db0f152a26057802693eb2a2454e49bb84de27d24dccac504de2a3a4d4c9b9135226ea544c26f14fd2a0638483ec93b70cdc3c549d589a20f4a4e9c26b150126a613689a8938f1bbc3738e6c936f26dc13689dc9383038409149af93a627044d749b3938e26ca4e9c9d304de09ac55b49c7938e09c454549d3951209c454949b3936627524e0c9c104da274a4e3cabd04d62a5a4dac9c7136a2b0c1358a98936b26d454649c7938e276a545c26f151533ae2638cea936726cc13689c4938f26d44e34c138dea304c2e5543d823e1162a1dc38d00dd272e81b89cb1e093f5e3828ac09d1f3a3c789829f1fad4b5e37786e706764b5aa1ccae1286f426422e45d18a5214b42e854358e220d5a808c56b07253b5e80885db201d38a671482a31dad50ce2118104a83f181c14540d581aa) (ReplayFast.packedGroup 6 0x8c6118916697bf52943f04809847e424c03286d4801f014c232800f101210e25e5c2a105660adc72d4bc197820a7c1588fc6978339fc14c8e60977b07940eb807f027e05aa5cec64529092d7e2d79071222906a60bc8321035125863928960956f2adc85f4b5783ee12dca4d927309392c964d3827114a52b3e889862e9413096468e49f993fa28244fc422d9a3e08b46928acf164a2bc45ef4b25959e026410f8bc6959f2d5c01b8c2f0a822b3c0ca825316ee0d241a3833d0d462a7c62e884b04b24e5a567cb7726421d3c8448bcb1a392ace02892e8845b30bc5678ab3045a340a567cb9d05462b3c6444ab3964a2acc5ab4b25a4f2114c68a4ab395662f7c2a08b77164a212c4288c5d21121f5c12c908506f108b65598bdf159e32242fc854116ee045c116837922322d5c62e8259210a42244258b24845b16642a08b7704261f3c3e99089106a435c5928b57010a347411680370e592c962cc9083049a32da567c5990a822ddc109936f265206dc5ce8d03006e021488c81110bee1f3c3969089106a08b468e4ab386920d2c15b82a1173a4adc6444a8d8f921fe420385b9018e489c06384070f921d8407c83d981320f62505c4ef24ad254e21f9400910f09c4203885e820f034c08344ab840631c20c5c18b088e12aa438c04129412126385817b09722f020e3c0c7038d20f606391b717f5127e27d9273093d1ee6202871c8f570cdca4f47a785463b323bfc31f03890bce39282f28e631bbc37d86e719f6432a36fc26f0b761c4c6e6840923711b6629d94548d6b148c28d858e8be3149c28f858e899314a4290858e846342ac3ca41cf8e6208c20e5c033033a029a0d1c1a31b7a06846f141bd8396073c0038c630bbe1bec37484010be24d2c5f48b430de2076c0f184c9049a32f41888367037a2812264cacf039512b601b8372839b4a041b941cb99ee073c003853b26962fa4289803b06f21f4c86b87d90eb21f3c2568ce31866022c9a58be9039e144c01d81cb000e090429d82150b361cb441a883d039a333c698805b00a912b6844934b17d2073c289803b000e14ec1e68c3316be34b468e934121a609bc631440d842a021439641cf9a5a4d2c5f491bf164a00c42a090f70fb21d340e78076859b084c8c542bda50643da0e7c4ef09e2014402988868397044408781ca839b17e42fb81cb991e2ad468441c585d609e431b86870e0a186c20687a710ce21d415e82bb0cca1ad429b81c50f720c0c0e68fd70baa154c01c877e838b186c343870504f20bac20688750d6a1adc259863710ce199429b85730f4e0af415d8039025a072c0e288710582194c3d782cd19ce15640a181cf028a3f5c2d985d5099212b410682f92291132625d8133109215f2256ca73149a1ca42f541c585d609e40e2440d8f561ed454643c3897607dc95841c99b9a3faca40418f8c564f9a0abc6052239017602e84d10802140402ec3c300ba13a427384e31592103461f8a0b02ae0e441c78d05073213a427284e3159a254c4a8869709ce2b2436f81c90db210fc4a989510c2a053c88e864315a2063c25684b308ae13240b5816f15a6081c1738bbd1565063e0c792cd222d341627384e309d20f0c56484e5159a10fc0ab839112a6254420083a51a1e063c0c5802700823412687c4e709c613a41e18ac909ca2b3421f840d12a625440ab838f0d2e4fea0abc4e3078613a4206895312a2139c56484e5159a10041cf807f02ad3416263845a98e30cd49294c3f878613a427284e3159a133c61f4c69829e31860ff816a987f02f4567c40107b9130e8478380881b01742a68549098634d45f8840d187d130e02e854909860f0c02e84010a9213a427185ed159d129e94c86b687870f0c2538401098e4a725dec32709fd0f0e1e18b3d8802134428043c38802129c27284e309ce0f0c56c44ff8d6e48d4a1a44a789fe2cf402e8401094d13fe59e8389167a4f7427f8b3d177a13942718c6117a625ac4b684010b960ff40f283b7292614ca630c05d080215241ce4bd388020f4a5decb3d08020fe61da838907f12cf65de84ff09c6139c2728ad908024a4a179c2f316792ef627f84e709c613942638ad889ff134427f44a788a2129a27fc40109fd0c3e0c8869f061d258617b8362898717742ec8c68894f0e2463043c786da2ef21e1c6e70dca520a0bec58d0be10176200805d17a6130c280405d80ba0f1c5e9405d98e22f4c0be84e109ce138c200836f1a0a0e7c21f8961088e11142e583f707fa0f0c25384a303ae07ac02e84609a0b0dbc6388bd302fa139c271840107120e2c4b08697088a172c29983c10f1e077c9484cd389c613a4273938f159131c627484e309ce2b249c78bd2878f131c22c4157887e4f748be847d0dda192c0ee81570a660f1c2584c3b8776500a5e9c4e909ca139c271840117a630ec56c8acd1646318623e847b03ca1bd41fe47238e46460a61dcbd309a211625e9cbd3182708249514bd389c613944b584e9159a139c56c836f02fa10045918c1307fa0794a49912b0dea191c1fb8bbd876e14ca1fcc3f707f21bbc9454b818322487a34bc6970d3614ca5b9c5650c8e14ca593c71b0bdd000e27484e500052c8e27484e509ce138c56c83891599211640a8844881b177c638417d82fa14d42068b271645000e3ef908f0fd61f3c1d7800306f1))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c78984f50d66102c1ab93f907dd03de07b87b29017146c9a247b38272094207bc3bd1082008c031836b007e059c0af80f7004e505c66f40f780460ef401f884102ca059c0af80f70ae243cc1cb822710d60d343d981230462173c3c783cf08b51ece2b881df21ea52440954317869a062409581ef292243d207bc84101320ef41738139072e0e642f68071255237fc4d18a5b018e202c52087b305e20bd45279475062e1c4407b480ba4ce4dfc527824f14f60c5469b47b3872e0e642f68a5b018e0264173807114821ecc5aa909d149e29cc18b871701ed1ece79a8e6105f111de52d840514e50ef609c8397073237fc420913d077a0b9c1cc8139287e0e5c2f6837b01020594511947b134643f41788b5514e628cc53c870f0c6e3fcc71289cb14b60e24532814708ee203c40587b310ce3a1495349cb880a272a7f9c70f03f603141bd848514ca110c1c4845b14b612cc2de840507d93fc634a89da9c4b4c0c7124feb987e04a48554fc783ae415a69dd0d320e20422544c0af04a121067f58389108208c43ca90bf0252008c09c806306d6094401f8a8890833fac4208397073217b403183bd02a60204a3d8ff11f8e34ea7f8cfeb08860ef27f5c841072e0e642f680631fd640442e78f609fd73ef41de8021002a0e644208023072e17b41b5808120c651ec1348fc783ae463a7ded167250e44f27b0c08128f5008e10d802307793b5e37a86e70cf90f1606c83c49d63188431385329d2b0cd48974dffa6964d9a6fed2d5207d21061b58841077a00540108023040e418c8c74ce788121daa420c8410dca4622420d189227a0dac37388410026008492a484180fe018c2b891030f2a44f410d836b004e0544103907d02d904e6040813886bf03c4253413986be010c1cb83990bda477c28c854d0cf604e497982070f560cac86686e50dce339c13288411bfa3a7a673c36b227a317465e9255023a05b2420d2091e6904e61cc835f23be153433d80630a32440c10c83970bda0daca3a8dfd19ce0ef4a3d89a3029204e44204dfd9d2a3fcc3318dc50cbe177481c4ce786d6018c10c91df0a32440c89e8c5d02720e642a6867b28ea0e5c4d188418a9a339c42082ef149d21062a688410441339e18a8a0519ce48ec9c0941c827307fc09c816c99cf0c54502942b24764e02420c8410cb63f9c7fa824d1bfd21067f18ff1049a03c46fe444d8f2a09a21afc0630086057c0b3835f069a08641b58ce7250e11342b891670462440ca0a93aa889b339c1268063008602041af93130432113413285190dce45b44204d3b84d2425c37a911d2021339e031815f02ca0d7c94391df0a3214741c98ce705e2499c3ca8289077a098c0ef84430255339e031835f250e477c28c83932206146c021808102be059c9898219072e339c13286e71081339e943836b04620f5c4e0802708960f224e0c34d01ae02540f74479a09a3b5a1afc35f23bd0fd6221845c86bf44f41de80212626010c10c8397073217b4031836b0a321474881808128f6418c0b2816716aa0bc469d835f06ce0934195833707ea339c23c845c86bf17b4a3d834700421b94371871f06be461c79a8eb10712270423f4f3594f6290453c877f14653ac62f6947b21fa3a5474f8eb1090a28fc53b877f14613ac650e826f13393a7e512826f134934ee092828906563ef41b34ce7a8f62d54178865087eb0d1c28c91030046008400a85ed06d6418c6738d3b07ea046422e4d3b87ea048a673c5192206147428d8393284611fc380844b0d410fd61fa83d690830ef40118021002a0e5c1cc85ed00c60daca3d906304ca4a1c37a83930cee11fc17c8129187d177e1b887d120fe15f42ac8ce71d450ef61de853b1082177c75883bd1082177c69d853b1d3e3a8c759825925413a7e9d383bc908334ec1de853b072e21048628f08908314ec1cb85db274e3a7c2ac857d108242248368c511d5934ee69d83bd0bb614ec758cce706e1396e29d83709a770ef429d83971a763cd481b85591cb615fc420884720da1f5c7b082592119396e32d9313207534ee1de853b0bbe34ec79b8e5b26be160a72dc65b26263cf269dc3bd0bbe34b629d855926c1314612c859918a2002412343bda6960dac69682190086396c1cc8397077a34ec040818313262d5487e91df144a28842a684092072186c5138e61866e48f272dd16504c5378e3fa8c54877b02041b580630432010c0138397073217b44d180af07ae0f741dc83bd09b60e9c25984dd09a2296c5368a7b13de29cc0bd868503e61c24202849e9a63446401b92829a5b0e5c1cc93671e2e50fc1b887d321ae0e648698eb09a4b43942d64d1f89b6118268bc03706f24a0468a444d86d6099494382631a1e1bd4808844d22c9345601b80f12681343e295888c889b0dac1c781530899342629d92a0889b11fc22685329a0b14ec2ac927e99d733ac2304d039dd2196c7764cf793320bb44ca4ce78fa21f4c83f90d719c74a942be43c5878a1e3a667c037010a028c3a7875921121f64123850b06f132f689e8795250e42fc8b34cb7a13242fa647c14f1913190c23f40cf868a033c91040b38166479a638c1f7096e13ea631c1fb279d31760a693be987f193c9e64c339efe0a7c72b4b29965221e2617d30d263d05a6103816897d315649b2443380a6423c39684332635) (ReplayFast.packedGroup 6 0x7dc25d8643127202cc49e817b0d0a0804234885d07fe24dc2de883f08ce11bc3bb849c87ff007c1b5836d082203541ce83f7113e15cc2c685b3128a225c20485e28403190c49c801f12020d148308147121219148b19484838b007c480836b06da0314068889f126e05fe20b80d481671c8c4a0836b06da0dbc5c084c709524aac37781df07fe24dc490832109760654351836b06da0cf43b5900707c2402a012c36b06da170c20e83f6803f05fc00f8ab1126e08044a08025080646d44a2402582fe02cc0e2801f11820dbc1b68025170224f40bd894b04022504384832903ee12e48ae8e27255d00960128201820e05fa012c17f0166071400f8921129623041b689410ed610049f9401f8a5e0094933828d003e149c09c823f257d07160bf80d386da136c21183d2816705fc10080d3016505fe0bf81c509ba22e2212cbcb17810716212817f11b6499c44a8ab1038a031c4ae892516aa1ec43bf8958838b2ac49338895096607143d8c4b30a5e00945aa828d0272243448d891d120e1c1430d868706421adc43e882f098e13444898a61122d04e610382f1029a04e417041c595621ec4933836d06de0d0c0e2817502f605e44948933124a12c45aa86810dc624c419487050c6e44c4175861b10f621d4434883b0cca16e42b99173125d1ec61b5836f09ce13a469b894c838b499c0f98ab1142620cc5aa87b10286051c4c289cb16aa23a419081c512f61ee44ac498586d60dbc23e89268f6314bc28f862f06861cfc0e887690f621eec4c289330652069c096914e930b3a144c282eb2069284e1a1926703e61dd40a38a1313952aa637a826494272d546e989270efe259a4e5cdd312d123a65aa81470286443c18a88e3124e07144b348e386d60dbc23e48db89b605fe0bf8894841b1ca48b6417f884a0834885817e890702f412a417f8956284c558836b06de0cd46789267221e1c0c372872511c623cc47f88e911b623bc47c84e9018e16e45308685068205fc0fd8827105e20fc39f86350286120c47347939f6e09a2106c4251552083445c879311d212dc4774793884a305404c88b9041a2aa43c9926706d60dbc5aa88ff0e3e276c19b83670dda075424188db11d223bc47c88e7063a272a3c9ccdf24ce1e4c0f98eff0352236a77fd0df10521c744774e8584f23cca66fc36d17a52aa61b6836f255612a40ef926492db1b8c1b348cd9ef23ebc1508ec691930db41b7938c90b74d2c70d47938f2612e425d896c8f27233425a88c8884b0db421286ef10b62aa4460889f0b8a1b9c3c98a8b99be25023c9c36f06da12a449e817b03e625145588937080e1c4c25b84fb1052437c60a80991d0a1e4c545894a9d0b251438984b703e62ac449b840702f613ec41490df06524872554c36d1552216e42d84dd1181216e42d8e2589b6252a5abc72d0e8601da42dc195113e10942e284d10d463a123fad2030fea216a321c64327d111c61b5836f0c6e18d448492dd12711096238836d084a2b0e21083d2884b13742598ab1126e227c2388425128210140fd88c1158619fc934870312962d5c27d4ac3884211c2212c4d1084a0db41e9447188e2107c1b689d488e3251444f8ab1126e101c4a081fb1c4a23042388ac312961c745abc82921be12ec1b6836f1dfe0f5a561c36d09b60f4a238c89f12823894460894506da3a14238868d89b60f6a238c36d06de02641e88471271a24f2238c71303f62ac449b85b9080e031c274836b06de05ec25b8c7123ae0fb4413882f062a496489a892106821a3441f873f16ae11c40a18ac29d0b250446081fb128a2ac449b840706da0dbc4a584bb0e3a20a486f8e851dff02640d48921170224f41948af29d0b2ac449b8945080e2504460894b0e3a20a443090df09760db41ed8329098e24f4342944d223e389e0968615229d389605e836d2785374e1b5836f1a6f053c23e4cdf883e0f4a644c62928152ac62e78ab0983324843428b8112792ac61b5836d01be0ffa554c0bd07b52a4e2e183f69427061c95543d5883e0f52502c41507ed27ee93592231595272e0bc81f70e1e121460c882b104e20a443487b521be1f6c0d3829505464b6a435c2f524e9219e103872905e24332420c17f093d203e1388a4c8fff1ffc1598bc08fff1ffc715829d1c391ffe14d82b51db1117e26d845e881f1ffc20747fd944209ac52643ef87de29ca3d9c2f122ad1e960c680968bbf278c4f9877f13c1164e0fb84b722b9112e50c844b148d140604a83c888971fdc910440b964a29ea13ac27511e10fbe4d0826f14410ef61b5838f269e322218bc8df112609ac46a42d7a82a4f6213ac8df04e2224a139ca5114860c6c53e41398dca433207bc64525d9008e04083970732008c09c8dfe81eb50a407a89fb064e2ac207ac3191425008e4208165004503a625b8a92804703dc1cb83990bda210407489a301ea018c2b8910322820b5c87983bd05ce008c09c836b04e60fec1eb83d322ce08c452d803f015e02f42598405004e29cc0b382f105ea48948c1844b062e293ca3a8a05270e29ec3818aa909fd09ce1cb83990bda268c9438a5b080a29cc12883cf0a0103a607b83bd04ae21041738399027250fc1bd93030bbe50fc7868f171c4e00ec1ba93a30fb21f443e98eff0f4a1ff486b827504e616ac2d680f501e203a42c9870b1ba6)) (q (ReplayFast.packedGroup 6 0x223c477c0bd284d0cce10e83131136086447c824e8593207c1b840df91aa0b2406f93e311de0ccc20288f31159037e46a80df27c6224a162c68703fa0d0c27181790e3a12ec4138f690f6a1cfc162830291f307f41a1833b111e0ba413c81791ed2490c25b88a32596229a06fc0df0592235410e821b2602098c37386ef03be075c18988d911be0d9c6788793866e22dc180c76b11f90b1e240890e81bf0b240fd80e309c6235406f821b060223fc138879311b6478447c930104c61bd42d980bf258a0b1c485479391aa0c0447f82711201137e10d84df25ae02f43c94901843a3dd417e8f4491ff23cc478430191aa0b24180821d04364c0485482630dde501c496433381be086c8548954860307ec06f821d04e20c048e991e111f2248c269894f096e12d4461833312b523e6259827115190c0610c82ff862a093a164c8c111d90b1e1a1821d043609c438a81f91eea3d1479282ff06020b1c164917e91e7086c85448ef9182235406f88ef1193232445548ef9182235406f88e98812101c4a848e79da63b8414a8e2291c710148e948dba1ba474c464c4031141231625d91d28b9f0874185918703be1bbca3940b383f202ca06fc0df0b9e51ca460c8d52602086c13181d70dce429245cc5b90806511a459c42107b922a605a9426914b0874198915a913f0cec44348958132509a448c337110f0864127487b866a086424148398616074c4b6918689a7064426947b985020c4a3bbc9a5133a12144d047218ad245022f8c0170c521bb4a3f8b5a8a5f084c2ac8aab1069147e01d851e8a4f1bd437386768a3f20e41bc417d8e4205f20d1c1a31bd513de0fb81f503e62712269c21d0d3e0c4a239c1f503e62272233c5c30e4210540be436f8e2a4ee200bc01708cd0db6204917886d709bc6bd417f8e424cc209dc0c7080a466c9fa40fd80624d5206ac70f09ed02c629d91d90aae4652012ce191c6e0a84720401f8642457a00bcdd3002e03f44774017803e121447c80b11172005c18a89610f71005e012801706de116430a845b025a04ec25b817b15b6437c41480d503ee0dac0bf8527130505fea4d9107080622cc0bf895c827712dc0fb870927a9035600b8c88804b0354012871708e5035600b940a804b18a400b836f08b604b406a8025097623fa06ac1f7002e0db44ba80d5249a438a06ac36b08020e741cf858d010225c420488a8804b04b430a836d06de2e0495584a915c605d43408f8f15b61da43b887b510fa1adc49992b91239007e058801706da0dbc462845908b6185409680fd12c607dc00f862912d212ec384832927aa257c5c0892715c63a347c782791221007e05888c501fa258c0fb836f002e116c09684590a5e147c4b3862f0e1e23244af817b096e007c8ae83231cc2009200fc36b08020e7c00f808101aa21ea07ec36f002e1164297851f041204ec269862e816716e444340b18166005e268801711dd007e1b58776802f227c479889f002e0264259836b07a20e741cf8071010217c4058801f01fa137444840b196aa0094259832321ba225200fcdd311ce121400f8895002e02c445c489f802e0dac44f858d167d227e2688dd311ce23bc24288f8912f4d2c75c487b914a10144a6487783ba05b200bc01704a1204e24687e790260dca3dcc32300491ec638a826d0bc5007e138826f003e00945aa89048eef17c41ce4643884246ba234c33f08d21f2460b45278b1a10841ce44f9807a151c5f787e685bf191416f44c5a0da034a233c467002f147c00b8224887b139c272843c88e72d5401244719f760a847ff446fa15a12a2233d34b08cd070626e80bd027a0702233ceaf06da3bf4045859b08ce1e5c12382571d8a09648b18ea088cf1f5c1b885411e1d107622e86c908b5105e22b83da87ff150487b42019fd20de20e2c5410b56436487b41478dda1b8c33c40d38ac22a72012c147004a034c4a5417f86d60db40bf414786da0804545802512960804464893d038a026400f8147128a240444f8c0b096e02f44604201838a02640a38945113e007c48084b30402302c4a04201804a13544a541c5982a00947124147804a252c1b684db1585009601288c109ba009405988c081ab0dac1b68a92819f07ec20491ba816702f460a402586da08044a0802503e6227c21393f2804b009405989470e0a105c1ff801f12020d1423882011282033c44087b71e6609dc4428179038a0db41b787750286035449c81471212107449e84c509521bb48b182e4883b007c48083450166251c2388705082e0ffc1008941019e22140128179038a1dd406a8939107e1efc1b584b9093a11a423984d12051033e27284e9127a303449b4025804a07c410092a312810096012841706de0db44908b81127a12e40bd80b3128e1c14238801f12020d141ff84e5107e1efc24e91ff0ff222141008941038a1dd406a8939167a033a06ac14311c500961b7836d12422e0449e84b902f6105c05989470e0a11c400f8901068a0ffc272883f0f7e47fc370879f040225041b58937004a104c4a280d5113e21dc886441786da0dbc3438c1884030ffc05989470e0a11c400f8901068a0db41b784e303ee12ec10084f9104e20bc41f930718310ffe00f890106d60db42d985bb0b7a25145028936840312146e989388167071400f8901068a1c8c4a084e30e12) (ReplayFast.packedGroup 6 0x5dc13781f3065622944be894912b61c5426b841f09a22a320bbc887066222c2098c0570e0e134c17d80bf0b76174c4438315068a0cac13a847302622284453889d09d203440bd8685097248dc1ac87f50b4a1f243e087bf0ff243bc41d91a524422b2c2ae817682631c1c2698195110e0c5409884b30bfa12e449d894f09ae107c546413185f604c4609893e82ef17ec3874131817e031438385bb110e0c541079471260a135c2d1809b013a1f243e087710ec243bc0bb8825221a097c028873b2249015e44380bf04f623bc02b8893026224ac465832b114a07cc49f897d04d623a44674131910e06a4121813106562362098c1fb09c602fc0628887062a0d1449a891f0b7a134c452893b129205ec25b871d0e120c1409891a08487221c18a80bf04d61c5c8e991e1242e12cc25d84b70f9202643fc82431562248a121c4d3114a25ca0d4c887062a02fc45e892f09a60cac46888bf0bfa09ac8e9413195024abc413849f0b26165c41d861d0c3224a41d58131025e1574166405989a6229c25b817b110e0c5419588a5113a22c438b8f69255e0abc2c9405791de09ec4438315017e0d141808057111e228445581f702f20b1427480d1113a510c8f091d30f9212cc25d84b70ff2074445888a725f648842368693074e12a202bc30111de221c18a80bf068a083c06281a909c607ec02b8891284e026407c875b0eba419487787f321be20b445b81790e3a2bcc39f81a512b604c409792fb24422b2c02c82430e69015e0d481fb09c602fc062830105f623bc4438315068a083c16e8793117e24d4a13809901f21de44fd875b0eba090c87787f321be32a497d81a515e6015c098812f0e690b7605f8887062a1c5c44a921683530c0447788ad04f6221c18a821d0436254446581f302f206a449f88e9122a0b7416f830285bb086c10e80bf03e623a448a87c50f921f044348771232e1ed40a182dd05ce108436548e9817e0314443831505d20d4c3e48761112a03e20d4c89112fa22540d4430191de09ec45b88ed062e224418042c591220b12254c4a9087e228a467c887062a02fc49f89510e16485c26b87c90f821d843fc90ef104a4884654802b01a61e343a593428fe34bec9108acb26564dac3f848ad84f6221c45688e9119e250c19a82749287221c4b78335128525be4bb889f13021c244438315017e474c90b84b50132132c4b748e9817e22b413d897712aa221c18a8aab11d2260444889430e2e47848e992170f9212cc04c87f91563476c97d48e9910e0c5425d91d312860cac4744aab910e09d419b832b130223a63b5892c84f7141c47841a982f207cc27480bf018a221c18a8345041e03e43bc875b0eba43bc3da87f321be2b2c6548f3325f606a40d2824300ae09ec25c81310e6b1cd43f5932a862f02fc12b8316919323a44644a9d927a05aa549c06b18b12a2e2c585870a6529864bc81ba9427089c89f856900a9281677a82a31da1275e06e8026903305ec8d287c31031127e0bd81f7093d1f8e20481fb2339191e20390528a5311ec67f8647051501be29485690ace01bc013428f851e08922c1c7e301a516062c185090b01272e016807685230bbc1489308802f005c75849c5802e4ab24c2c0171a1d21c600b8870831f005c0c74697802e1a5a4c1c01716e525ee00b947692f3005c92f4975802e52224b8c01728d925b600b94508b97005c2e5496b802e41d24b4c0171925259e00b92fc92c7005c92a495f802e49124aec01713ad256600b92cc929b005c8944141802e05024a5c0172481222e00b888a928f005c8ac488d802e22324a2c0172209250600b90d082a3005c0a8493d802e418a013c017004d14ce00b85329273082495e493789ba44ca499c5dd274524c66dd8dd48f4f1e9c75b492f910e229419d88bc9253087410c821b056e3a72365c21b043a221c0a68b9d05ca25e431886e50dda1bd438885e90ae6199430a861b12fa229419d86ca924b1214a2146cb924a1b2c465892b12d612cc9cf916091fb147447e47b18b761ec2493c33122691ffe18a87fe90930c9c42447318dfa1cc2492c693275107260fe81c88f7306243dc46d98a8e1b62490c7290cfd05a617881688b8f1c5c56243c58b8e0f1248ec05d1729246e02e8b1a922f017467c491380ba33d2488c05d17ad243e02e8b50921b017467e490980ba336a483c05d19dd241602e8d009203017467948ff802e095c05f916491fb1494a0448f9898e48ca3ccc2e728bd1c3e10a879888eb1c3c23a48d581ba50ea460d2872789169e2a085a68f674784878825e85bf0d4c38882e705be25e23c9c91f02f222fa2fec793097617f23c9c8c7096a232a2fec4b912d50c1634086850d0e5012181d1e109ae22aa06fc30301be0c12265c187099647ea2e7d2d109f5137e01b9320837f080c0df4245843a086c3d940df848a17f205fc8c111da235410d92bf01be02fa18dc6e724c502fe46a80bf11be0c542e788d906360c6447e84df116d02fe05f80df11bd0d9e0a7807a8667098c37381d72199037e46a80df0802086c98082630dce075c9338cf106ce1e4c46c42c58ed622c205fc71701be100446a821b2152098c05f88f90666235498086f5258a086c13181e503be02fc06f86ef058a226247cc34f04e90cce44a9214858b0874189889b08020ccc45882c511e7))) (q (q (ReplayFast.packedGroup 6 0xb2a02cc059048a235a13ac059017e09d41378245123101660d48887017e0b7c02c826f12fe0cdc19589810efe24b202cc1a900ba015c10c88f7099201647668ec90cb63b1202cc059058a087416382a11866059420883a4858f3dfc7bd865b1eed016602c821d04320b1a16fc05d03520b0413a82ca85bb1d343ec8aae85970be451a82c4858f0b0c7bf82ad1d6d06a65aa81a90802427406841a991be06a44784059843a086410d8058858b087410c80899f163ae41508f6e80bb02fc044805d112609bc478405d811201745aa831680bb015c2e1841b00b9082e05e820a8113022402b82190822074e9a58ec082fb07fc8fd813d10ed03e60fd80f882771c4c2f1413189722062044c4010a621484044909d244a18ba044c08901a323c4449840911d9022620080570b8605f402ec5310a422c9c31740599e423a6c1508f2a80af224c02c805700ba25542028c1312ed0176449805700ba1014470405d8a0e23b202cc0570802232402c88a100ba471c458405d817e16ec2e9870721fa09d487e821d2456460c951888f0dc6074c06883131135016605f85bb00ba10041378407238e256c383805921fa24d202cc887062a135c3e091c712b6016484e895680b3087410d918325461b9437181d303aa0b94189890b27a2248a02bc887062a02fc02b85bb02620164162826f018a083c0449471260a47843d987c90f821f1c3b090ef10b22094886813b0f61083e0fd80c504de1c4c2dd87fb0fe61e8c3b18857221a097c07d80f92582178c09dc0510056166429b85af10a2037e3a580768113015c02c82c505be04c40fd80bf04de1c4c27185bb239a2fec16e8089237646f424984950595022605f830307520eac062826f041e037c88387e318162bdc413802b00a614dc2ab88170b5e1d144258689011210cc24e40df817e0c0c0fd826f096e124c24a80df24d60c04832882d1e75037e0fd80bf018a09bc38984e30b76221c18a8345058e1b7c79d813b0a6e209c015805321de1ed441d8c2f01be097a163c37b0e26138c05f85bb068a087410d83050bc6425442e88570c6211ac8cb90ef02860b1c12f43058a6e155c84d884b10a22134847875720fe4c842bf8001090a0e1a181c3ab03f6031413787130b7644344fd87a121de20bc3b0885718e203ec96085e3005614dc42942cb86f602fc13785bb068a087410d879b0bc2496c42e863108d6465c0a182c785960b94163430183f602fc062826f0e26138c2dd834524d61de43ad846d21de20ec12f82cb0b050b76162805700b20b7c8e68131017e09bc38985bb05ba1e8442e910d2582178c29b827a85bf0b7c44342dd817e221c16e82df92b60cdc49a42dd83f60314137876101f203ec0158713105e13ec6e684e3068a47345fd808705ba11b40e88199098210bc41142dd818a09bc2dd82dd10ae43bc886825f2656421c39e42dd84de16ec96085e30766421c98d42c580b2221c45882c5066e2272166c43f08f90b1602c88b1114204c405f80570b76221c18a826d11b647840fe885f0f921f043e387f921de216497d8acb0f6214dc44f888f096e09ee995909120ed016602b81310e26138c05f85bb110e0c541a2827b1142016413688db288647840fe885f096a1a9c3e487c1114e20ec3fc863124420dec235917d1145016644e887b111e01643b5889a84f704c402b827b03f61c4c05f82cd06da031413785bb0bc221743b080fb0056215c87787f9237612ec443831523421fc416242cd859a02fc25d889518150b3605f826f0b76031438982c5059a47dc05f826f018a16ec0fd82cd0f42097c88685a30b4a1c4c27182df0ff61d8c07d80f900a20b7216fc0bf04de03142dd82cd0f42097c88685a30b4a1c4c2718345041e47345fd808b00b60b7c16e926b18161d6c25a86a71076492431d86390b050b7e05f87a1221a4734045826f018a16ec12f85590b46169438984e3068a083c3f184b50d4e4cac924883f0fd218cc84042dd8f76221c18a80bf068a083c0158c2f26421a1c3a7883f0112037a166c5a303f620bc3b087f925ce03ec07c802b239a021c66042c5910e230c19a893482ef169413785bb03f6031438984e3068a1f243e0882f0ec243bc6e684fb01f603e4886825f0d4e00ac042855902ee20ea13dc0bf00ae09bc2dd8131018a1c4c2718887062a0d14a4e9471260a236ca2191e10f66169435387c90f821f1c41d876121de21642af8825221a1ec4015808502ef19543a84131817e015c443831504f60314162813102ee24fa098c2c5017e09ec06280570262221c18a820502ee22fa162c131058a221c19a88ca858b0b1405f80570262095c2e985d1245e02fc2dd888711a21c1c19589d3117a1cac2758347110e0c54298852d118e1a8438086312576091445d42c58262221c162833923fa232a162c131110e0b34162833b11850b36443833b11950b1605f827b018a015c1378131110e0c5426c88bf0e2a4c1426b80990f921fe48e683a709aa0f5213dc8f3026304c444940d182f202fc06884e9110e0c5410e821b08e622741ac87c90f82465c87793070286097c31882cb05ca2262098c88702620cdc02b81a9238e24fa0d4c0bf018a221c18a8176826306a409842439cae390c1508e1a8353486447641318262065419e888682ef2254982413180ae221c18a80bf0262) (ReplayFast.packedGroup 6 0x321414b829319b246145e8431781a618c42e8831708da12cc0f484ef03b61bdc276821d166e11648c2905115c6181c5e882e305f62abc2b487cf0a6642242c88c2b02e215a402090cf004e095c041824a8c63174406983bf0966006c08e811f09ea11646429185172d174606983bf096613bc27687ad08b6006c55a84f517220a5464244f589de13c42fe40d389de12cc27684f50f5a042c0698ab5077e17445c3803b0f9a0aac15387d9178a320c3b3824d0266067c5a245d189de12cc27684f50f5a006c0f4846d0dee034c55a82e1077e0a541498b75291646fc5bc92f115fd13d60698ab5077e115427a8c8b052e349a27ac4f5096617441cd83d28ba3034c5b285f508aa2ad41df85d11662350430cc03126ee0dd22e8c65f0a8a0dc43ea8855106e0a5c64b44f581a62d942958b6b08da07a425981db0c620f72262c29705262fe2069c4b308b611648c2846b0966116c22c83bf01a611b48c284c503d2076c0b885690df607b403086d5219d131623681e90dee0b8c6088bb520a22abc60087cf10020df2069c4b308b2116c1bd846d03d21bdc11382e320a213d439e84c50aa2106416180d30f1a1f5c1b885411a211316259845b08b211b437b81e9044e0b8c8288c8b058617441b884c50f9d13d6259845908b6423c3e784f506e217462a08d2289eb423c3e787e10e7211b437b81e9044e0b8c828837b09ea1064643837106e61434002843889eb1f943a082c301a50efe23681ed03d2076c0f18ca70c320efc63f84f5180a17442de8ca48ba311b427a8c050c32174422a8b65196214ac2a283710f9e1f6484787590c72328c6948ca116d6309c5a38d15189518e623681e903b618c61cd817089eb11b41df8c7f03d21bdc170861906f617440f181ed03b6329c18b86e90e420e7c589842100620dcc3e7880106fa329422a867922a50efe30c837b0ba211b40f181ed03d2076c6538317096613bc37b84ed043a2cdc08e8459194a4144571860708ca0b8c17d8569230a14cc5e48aaf0f9e423c40083bf07362c4c02983870a2210d42488ca1079a309c5a390c9195d0efe23681e303da07a40ed8ca709d613bc276839f1946018402084f5004e2b641df8a948c3b2cdc82884588c3311b464f839916260e546518567220601342368caf0a824cfc62545d188da12cc27784ed09e21eb400d85d1193e17f62b383928ba311b40f181ed03d2076c6538b8b0f9a1f643a684b308b62ad437b82e100761bec37484eb0ba20e6c3908ca3180a13d41348c4b184e32bc2f782590bba2a5a2e8c46d26862c4a2dec4650aa24ce498745938526322a18bc549062d11b69a5846c8a5314a4664829919310c5e259851d062d11ce8c98b4288db12cc2398461062e147487f8be317f215141b887d510aa17d42c9846d000e196c2de446d88da12cc23083170a3a43fc5fc854506e21f5442a85f522a6194c2dec83717e5164e23684b308e6118427784f122ce164a2d3c421073d11ce2de846d044e086c37f86f10dd2284c02a847308aa18142a4867316ea14cc31791530f9a164435185d30fa62fcc86b85a68b7b13bc278846d22ce089c259845908b601542a4867322a6164e2108165073d11ce236822708e601522bec4ef09da13c400c801b18d60f22254c53b160111b6254846d2696001c1208bbf0a760dc43e8907f0afa176c5f94531896a27aa06fc05101bd12a637b81e9096614c422d8ab505ca12a433985490de22b3c3c582f88a6314c425484550ce611b49a58bb517e62f745f184d30a820dc43e787d3211e435c2a88bd109aa2dac69e880a8b072c845838b1f0aa3119439e453189521154236853126962ed45f98bd116762f745f1911908ca2592298c4b30a5b0e541ee452985420acc64144fd81de0af226ccb0f05422cc219cc4ed09de099c59b8339173513269a58bf889534d2c27e84a908da2fe45da8bf316ea14fc264821309a614a426c935d0ef5135625984d48a532fe45f986ad099214fc259852917a20e541ee83170a562daa294c4d3042615843a244fd825a45aa26cc4b30ac22f4426ac39507a5134e2cc8bb8899317d42fb8b6517b9130659b84588953001c23684a906024d2c5f986ad00ba2f8a254c00706024c0c5fc449d98f633b462085db04b234ea24ac1e903b605aa249cb3708b511b62368473a326152c25984ef09da089400a87ac88db2d0c25984ef09da11843d6854d180511ae9a58be288cf4d2443c4433905e074423684fc885f01f4013429183fa121431a82908833321c2328c8487ab32e45f182b31a4d0eae028855087530a845e4436d99160a7c5f143399a260adc5ee426784ce2ec45ba82a1170d099e1338c99053e2fe218bc46116ca1162182c05100a61542181ca770c3629d2180c5390a7a2fe216fc4db0c524542165ce29056e397a163c26b14410b1689e8cfe81bb036406e895884eb044421c42458a52054c23e41778a9219cc604405d8cb60dc43ea87d110aa41fc82440598f8e216438385bb0812527496081770bc5015e02b80590836170c2f7824500b2017410e821b0dca1ca418b94690595091602b846700b106a615b8e5881bf2eac01780df0f05016644981a900b223da068c4d108c1016602c827500ae087410d8245187e053417286e50832221c18a88df11ca23b40688924848b016402e82750352)) (q (ReplayFast.packedGroup 6 0x1bc40f1821f06220a3c8df854b044a0c5c0088015008e13d45708cd91762344c5b78c411662014c088819d053310343a784de851f1bc40f18311043e02c414785130066067414c80070422344c6208b31022208540428305238621e214cd31318820e146a0428f800e1bc40f18311016200d406981bd05324c4c02191df16de0a3c29a8d4107420f3c24e42998de2078c18880b1000e090401a821116de3104598804710f20a3c6a087cf183a41b435892c90bea0b0414442118a9a084210fc0b11992153437881e3062208466018ae0816311cc27784ed043e2cdc1088513056a30a410a84ed09de11cc10f8b370422144c15a8cc5196a17dc003824105321ac43e780b110f22c52058c4ed09de11cc10f8b370422144c15a8cb50bee001c8ef851901624eec65942998b32331210fc10119060ad45c342118a96089400884f5008e46fc239831704220ad465a8b15169232cc088854500a60de43e7840d185108468df8473062e2e342a283790fa6435c5d785450d5e2a7c5be4035843e0b746588035193a0acc15a8bc909262e2a01ac21f195e00d45e48c4b01a606f412883d1079e00f46518933194100d601a91bf16e100d610f8007006a2f241268b47184e32bc10f82dd1962090427684ef020231fc59b8ca50bee1ac43e79118806b087c16e8cb1000e14e412084ed09de040463f8b37194a17dc06981bd04220adc01a8b47079e32bc5568ca1174a1f3a080c101053a0a6c14c84c117622fe41d48b428983073c0f481db0982464c98a44c181a613140de41cf81a606f422b8772820309dc08082a3039e15e4664812d06db4c4c24a4301a916004411241cf82020a7c096827701a606f41808007039e099c228805506da2f742de84c1160a01444e5874d0fb221e2260cbd101a606f4364824127761464292803b0a760de431787d10ca642020e7c1010602001c12082a3021e085c37d81ed09824c4c8ef824d0daa310428c8b6f18f65264042803b2776307466c825900b6073a260c1db03d23344080446d8e6e272a180c12d060246fc24a4301853e04b413b826706da034c0de803b08a22f745f9854106f21f3c3ec88010e9a0df45e8839909ea2c1402689ca820309dc236830102024d2c5ba41018ee61bec0f681db237e2bfc12684c10daa2df459a8b830202096407689928603087c180934b09e2464c5e444f181a606f422b830126960ea48c98be32326059458280d3037a114c5ee803127c21f3c3ec88010e9a0df49b68c308753464c5fc430181a606f422b821f16860c041d48cb0860309dc18082a101a606f422b8c7b000e09046a08165181e1362180cb4317c6034c0de845716862fe4003830109e213e60b28b0489e3090432d857f108e1f5c9f0446d971a11b42948bcd0927464c289446d89262e3210fc21f08da46fc1738b708983152c37d81ed16f215a411286d50022433a236c2e703d2087c5a189d085c72f742328c30843f0b8c26080d3037a13c45fc821f1862114c5ee82e70dd213bc37b846d0cf2119432f8a6689e30b8c31844c588ae2dd2171c2e705bb07a40ed849302d9087e17380d3037a07a437b822705c6087c260845105ba0aac149877317422e6c5c386070516006c27a8547007a2e44100855085bb0b9c37b81e9044e0b8c10f82dd01a606f426086c908a22f8c5ee8b75052a2f14303828b003613c42a484f518122f4432984c489e3087c5ba803b17c6001c12084d58cc64982260c4c117f20abc5ba44c185560ab45d8421f892611b4173849301a606f422984c1043e2f745fc865f03d2076c0b8839917a213162a894a9224d130617386f703d2089c1718493098a034c0de845303b6001c33184d5055a344c64c811d051605c429293bb235a130466c44d5800e198c06981bd08a60b9c37b81e9044e0b8c0ed8bdd178a047414581710a4a4eec8d68bd109832114893449381a6115c0de446d9a4e0ab45f143bf8a2a08fa069c3bf01a6001c236853d007243a2236c4c108da1bdc0f480d30926015411382e3000e0efc29e821104821dcc01a845520a22d1c6528c7f155a13e42ff87cf0bae3282260c46d0dee07a4069849300aa089c1718007077e0904260877320a2164c331803d24c1130615583be8927124c1df84b309de13b4156829309823262249c3bf08da32c424982a118fd124e2598cac877f124c01d80d30a26001c29d83bf06e1124e06980070a760de43e8907f09aa2d0c278857d092646b4259845b156a322a249c0d3168611b425984ef09da124c63f457d81a6144c003853b06f21f643b3846d021e04cc14a829b033e32741268b4689e3034c5a184b300aa118226ac0d3000e14ec1bc83bf88da2f243e8907f01a6001c1df91ad17c50efe2368bc90fa241fc0698007048201545fc865d22590eae016807717da0eaa18bc03b00622bfa16ec2dd062e2e2c1528b8c862f0aac1588c9c85bb2f245ba82a71799034e23681e909de1bdc27883bf01a6174418b9167073213d4171804d0c3a13548c2863905ba00f403b8293161d135618b84f5096611642be84d48c7330c49788b04843f087c318c2ad0991187625984ef09da187218bc5d101a611b425981e909de1bdc2768317009a18c459b8459230a41445e882e3007a2abc03087d9266a2c5a318c0d30ba218c41df43178ba2034c1df83170c63) (q (ReplayFast.packedGroup 6 0x11f234cc69d0d322a2a3aec1c308b91d4616e90ca8e9728fc3438a768e8b15142a385411e351ac618986990d611d062a483170c5d02a605481da8d571aac25d84b5141d1cfe37a86e70cf11cee2d089828e6f1a64189472b8dda1caa39ac4bb14011cae2d086488d3f1a7c9ce43b987721e3a387c61b157d1c068b38cb721551bfe26d83dc8d131b043444065869a099436a80650dd11bee032823e8ba300642e846f79dda3b3c1518e1e8de31c6418246e9848208fa36fc1f703e62682122c1c30489174600885d08c97282c32585328d97308403b46b18d3a14ca353c0ed289d1a866e28dfc8d2f136c22c46898d8e076a337c4db22a1192632686490a65196622b83dc8c773ce48e7902a8c73095c05f85cd0b92063c29346318c5a14ca30ec3d108c11836335867103b5182e09588fe8c03180430590250cbe4062305c65d0cc64072304c05101e65082300cfe71fc6196c7f045f39c0203c40768da48baf1c6436645d1803625ea2deca51090a29222c9d4530a3e1f64005874d1395160e9cc87cc8aff07fc403457d9fce0adc731457992ea07b22b0c2591a11157629d927e8ab7059c0af83388aa30abc77a4529823a009a289c17b0d0a129a276c4ed0f4d13f615582af1d9913e604a81ce89eb1b9437a85ee89e3064c0e744ef930a14ca276c2b71865121e40a848685c71be43758678822b063c08a4093812a024c17144eb84d6287214cc299051513862cc8b5e81531a5c05444df9d8a393c14f8f7689b342648f98b3689a7119408885f726761542264c2b10566395a262c4c505560a4c72e44c59cd20a7c7dc44c1831a12760c48026892f19e431f828a892b00ac85e4493869605340e74425884a28147104473887e30ea235c18d247101a60348065039d1066094861126a10f5601884fc878714e483443ab8d0e0c841e143a9880a031c0fd906510b24a7c09d4007800e2a4a1d0c00713810b5e00382d6870f001ca47436d800e30da19cc00728290c5e0038600860b001ca4a42e3800e42ca16ec00719f50a66003860a830b001c0c24123800e048a147c00720f9099e00387908483001c89f41ef800e44020f6c007128907a6003866e83c7001c2f94119800e04620edc0070e01073e00381ee837b07fc639816c8153001c30680a8822b25d433c41138a4a182490382e48203018490240d3864e3da2058c40914b101d61cf85670b1d017e28e858e807310145234035a2a60b92003c039000e00d437d81ed237e477c1d086d5292d01562a080ed25c500e60f481db006a11cc0b5400789da13bc0808007188e2cdc01a847300a9001e00381e903b600d4239807102d5001e11381ed0df609a401a80390dd213ac27786f700be46fc003867700ea17ac12c8a23144a288450e85db090a348a02fc03508e600e408084ef09da017c5874075806a11cc01c810109de13b4612805f966e117202ac03908b900d62358055016200e403a80d3006a2fe45ee8b050a8a00c41bc87cf0fb21f5484788010e9a20542a8805e806b151c01e81e903b605ac1bc87cf211e00d437d81ed0226160c16990590a4a1b5411d41138a8e00f49bb837881a7015403a837b08d602c401c810109c232645e28af5190e136420c85f7005e014c9f087cf0fb21f5484788010e9a20541c38383087210d403991270912156c2ae80c7022604540fd84050cb2333424b917e80eb4d2c31c805580ea015401c803501a6099c5ba87730732087c5c88b7900b6158401e934725bd034e0b2803480eb00d40b28055174200e419c877308ca0e645c84055807204b4058845c807300e401a80d3037a114436480752696078c0bb800700aa09041478bdd17c600ec29d83790f9e1f643e8908f0e9a41fc2a88bd105324eec28c81ce85330eac582428f81a606f422b836c83c704049a580d3037a115c0f481db262a2f1203ac03901a606f43648457006a04043b98177170d00e69a5807500722fca0e7cc090ca615fa01cc07503c60a645f1803900aa02c45ee80070a76073c01d83790f9e423c2a88bd1072e2f643e990d709a64cb201cc07500720a3c5f1403985c601d416e8299073202c41828039056232d465985510a8e0802182cbdd17a22fcc2a8854100760802171c035053201d416e8579043e30b45da42dd83c6034c0de845705320e6401a8075016204045ba8ba117222e6c5c3803d0a8e0de43e7908f0aa2087c5bc429983c6034c0de845709290a3e0f180d3037a115c65c82b11741078e0f180750991087e030939283c7078c03a934b1799078e0f185f700ea00d415982b516ea151410f800717c6059432d8b0527c22fcc3ea86af15b9087e03a82b3056a2dd40808bc5006a0a643e7908f051e2ed42b482d32282087a14cc03527c213e2147c07505662f8c0f1821f073215445e8421f856601d40f180b107aa2c149f087d5102a1f643a687cf1002423c018936d00bf2bbc2fb80d309c230c41718053224e10e41c1848900e619640898115018e10140fd805f09f5078e03a80b117ba344c1598cb48163034c0de842d08a2114c19c40758202034c0de80b100ea114455a8c9880eb02c408081e31932321c64193130a9a2c3c10f800700aa09042398101170e00b429d887900ea311a10fc47302022e1c0168111044a004402384f5168a32140ce8053053230920f1c0b108e6) (ReplayFast.packedGroup 6 0x2a4e9a58eee806b192401a4a91991e42ac17c464b8dca1bb437a864a951b00dc6e84a818dda1bd437c864a881f103c1454a238e421e541ce4a158a32148c292843b0f21284e4d282eb13291b363668a5c941f00ec0188d548be717cc07880f31a8d282e9b485ac81731f0c90640ad817202b449e4a05a17237ea4fcc9470bdd27766b782591aed22be4cc8987064e269a1c3c3872331227600988928ec74d2c7754631806e4e82304c5992741169e0f287628aff02f49e94531897614c22b5c6250c6113ae4cc8f69134112c62758a48870f141c0b78137027e0e1c25885c512c512c689e85a6870f163425888990ad60e1a258c4b1113215ae4ee8a34896316242588421020a015c44e44b1884216142c4816f2326273c84f88992222041402b84f5073e21dc9048a05096216fc2e18947233e1ddc7fd856a896313d4904810502de21dc1cf946b139e427c44c91110afe1ddc09e91230962070ca0d88ae89631ddc4e7911108b20f3c3c784b10ad727e42b587fc8aff48249a689cf222215fc88e81c306261822502d18120a204f439b8609906e0cf47ef8f2d1b1e3e043048fe4870f174c1c34a0194a209ac512409181221682025c0bb009527f602391908b5315042d48378890333fc24049fb94ea0bbc52649f982de04f4035856b02e207c45268a6313da29dc548846914d515ae2028a5d090a29521c3cd991ffa07147aa4157829e192c1c386f502ae15aa4adc95b1f7125b6103896c93ef053c67f9493047d27ae2fe839e93bb48244ecc42109e9274651882eb14e9273e0eb91a2938b33dc4d249c1a2462af47c1498585ba14ca404c5691011260622e8461098e2cda252c01900361294003497f8f2a0e8a4bec7e7091505560aa909292f700c401d8d5292ef15242c74973a27a0e7a243c7d50cb6121a240d3bf09010ace159916692df108c37f49658ab22ca24adcff505423b8203dc795277e01ea2b7d0ab0f2a11ec23e856f277d255e2dd91bc92ab0a5c75b4125824a0c422bec57d1db5253e090828c861f4bbc0e1830e92931bd496149458b960fda4a1ca750812269249fc45d0946118248cd44b06b650c45744025804a246414f82b71ea523663b091088807236420189d9080e2b4a201c4030812273a49dc7a5004d04c60988a6a8fff16ec2dc89f6893f1a1424f44258ffe109224dc17b093506e61c583c6836307740dc41af836206bc0e7492392463e1a49ac5d91ca924be5bf8c7705463112496d31712574d2c75e472b8dea1caa494c51922e924962cc85d90fc123664ee8aeb080a2b5a422c8d91c3504860908844924717647c4491f8dda32aa48ccea71d69245601b8d0c81eb03d44fc83291649242e6a8825291fb47cc84c440f824a0484207828891f3426422c48f79c8a3e2c1518f6e89fb13f445044f1868e0d7419584f091e70e147a048ef8b3a167c0f786b491db164444941158b0e04523f8c71f0fe106fe19a81be91d3131c96348e5856a3eca470c28505c9237e01d80371b79236e9a58f0a89fb13f470d82ad1cad236615a8ecc8f471e8c75d48d79d7e3dcc1508f9a91a304749f544ed8f322732121c4ed04850e1e8f78386919f383c0ce8e888cef1bb4371867680bf149402f48cb8b72297a3ccc799288a3e1c32d8f8a919309bc50a48c79ef63ecc1518e5288ef3a7c53c40b1a78211dc9e086470161230e2e583fc917f253413447a78f4e3dc245ec6f505c922ee2cb87e083ab394c764829f1ef506e60ea81b88d5713cc355449f896e127a45bc14d281d016613880589163229c47c41138c22044a107c409041d22b698089c4870b00dc1c248ab8a5623f2446c8a512bd21ee452888c8c1f012443d43098c1e0c2234dc1f721d911ce34d847288d7035c23548a9880e4732453c8a900ad22969f180568483089c120452f8a6e14ba234c4b908d10ef61de807a857b00c415e41c58b3207120acc64f02b121be0fe886e914707fca3c48a19c8a3ae415b8f8a85670fec89e42b185620acc73a489fa5ea038244ecb2727be251a44dc5990fc11eee2a08eab0f75022e77d808b1d6522663949188912b3ea47a390c91bd1224e1eb83c9098e0f72448cf6f1c8a0a7c75c415185c24fbc0a8488f8d3e0cf243dcbfd087521de9a58ee08e1f1c3c56044ff8e0a13fa3dcc7b90679107619890990839211609281ce820b02d40828845237e09420c6c021031a2b9a42fca51145628e43bf8a5290a7008c1ce484d946229dc53a877f147d211e53b832913d910a631689468247116c09187ac820b10a40824845885217b241bc9fd28cd208e9a58ee4903316342f6464b8c96076a276c12d09d9201e26d86d18e361b422b6c5c50ad90c26184828886db0c241b647fb8b1a4e423fac1f506b51fc634981da8fd34d6486947e58e220d5239dc6ed0e751f862a087bba1ca16aa120cb7704810b161628c3e8bd31b8c37785e88ec7077404b8150870f0e1ca4985328af714ec2bd837082a7054c3b146cd945a0bb4523459b9d82392c1558f82881f0d240e74017910e005c366406b80d6053c1c943e1881e0dd2045c59b01160f849a98d28823324f4013811902d919462b286508f671c6c36647a79f2a0a8c72347a39c8e0adc7ca47938076386a3c8c64924351e360f281d702d916c60f285b104d11de632482e48ee703cca2747638886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16141e349719a06198c32f8f1892d3147428c8cd491cf17649be4153820a024206cc153177a0362467c27919011c3638687131ad11c36539870d14e9227e4f583a491271664124437d86fa46a4557486584da51043d846b98e161ae2406c80d13da29dc531843f02fd203640684bb096e29a421f8a70901b27a44f9843f0a611fee855847f16e64cca3f0c42128f51d5683693ae8e4f0b6411d470f8e1e2034467470f9cf2380c0cf90168db70a8c79f467f892209ea309c53f0a6e3eca29cc5590465140636d866488f311e47c644f18a820af2275cb5b13e1131634a85d688931664224435786ae176c74742cb85963f7478d829f1d3112e610d806d004d12963aa813289370a8c812444b8dce45ba224c53f26e9110631493b487fb053c0b643f5898a239a16fc2df25d90f1649e895902d90e4e29c865b0c3d0d760a6816a86af3c54748829f1fb10b1e7da8f7d054639520bfc4b9097629aa089ca41142e09bc4cb409181221c6c02b8113259d02460488057078a05fc468936f058e04f40b1813f02ca0cf418381e301ba23fc2108b3b113d0b1e048817f26de23441e2872906ba05740b282f10516504c14c93ed0b8610842f68b17073d05fe048805702fe0e4c21085ed0b0a16240b28357058e0e7a1c9c3c50122015c39484210bda17bc85085850b1225a44a3811f0882111409e815d02ca0e7c1c9801900ce13c21e2c09108424e548c9824e86af05941cf8137027e057427a84a5152e1b9c1aac96322790b1e17c84f528d62a5c309913d046208d429983c512b1044e4b8946e812310843fd80910e36117402b85ed0bde19fc2c285890b7e059c9f288930c910246089844905f233fc1c8837b28ba452c22e843f07ea0534283842d08c212cc21085d305ce015c2f6946b094a16241cc87030dce22fc97c8c690b2207c404883d704a60e9c18a82d7058e0d541ab87e11bde03bc6c243579bca18c47d0435587fa112c1aa42c7858e0d5c07980f10fc2352a1abc3fd06ae112e3e487bf0ff2112c62a899a8897262424d89b087fb27244c689c3135a26fc6f19200858f13ac39383fd1ed20b1a1fec70f089613ea048c09115cd059e08089728227112417c814d08ba118421080570bda51ac2c284a50dce2aec089816705ae01fc4b188d1024e0c4c9bc825085af482c36a4167a37e23041cf4113884213d42f6814d0696117402b88650a0201f403f810102ce044c1cc82e51aa2234412883fd05ad140627a814d0a020e7a55dc24f084217b44e3c9fd04a5140689e850090cb05348c88011240a14064c082e4894b17b42c4858509ea0be42f7867f0b7e251c9f2811312e62a5a224c42100ae1ca41a3845d08c212ac43285ed214216fc2e085890a6611042228449041a081c19584a5073e01f403f815f004e505c28045e992e217a2449c9c710c9140612983d711260d7428092f5039d1296252839282ff16340bf47358e6a2aea0bfd2f702fd2b065608d7c848b33fc1224a079b7a37c41518dde85332c8414c49ff9e5638b41518f2081c3281c501848513fd023604680e09593138c27384e915912dd626384ae96e71bd436a4a15a40e28549854b7180fa2a725b7c67322ed1c9e6d98e0d01da3e8a215c42b0e4d12761858bf5093904564ba81150cf922fe540919e914b229445f436d8dc60db2196c32d249d1fc61a387f08a530204a19421d843a14a2478c057020a23c21d4c5b9075110ce271843296d7151468b473b8dea1cea289c4b90a2511a60fa846886db1bbc1b640178e32005a350c2e70d411576018855c8b6b16d42db883496b729bc25b8a748cbb104432e4b3b800e0e7a32ec3b9071b0e341fe436386c63f1c1b045a7a4ce11da092c28b024a0a222bec5a705c1017629c805c8aa32cec79542b18cba0f0a154c2b116b60aa42a88e2085530aa41538e2a856315f41588eed056a387a217c07f085d2a063728a8096cb2734522831d13e52d7e8a9805f10f501d603a83a4968b07ec9eb4b43968a2d0a5adc2ab054a0ab473f4b51872e33fa5a4d47b0f312d1e7c08f8b053a3dba5a2cb451cae0a9c7ca4b4585520abc7234b439f023e2c15a8e44967f048414349bb84e226ea3c7c9ed13e212144f445cb8b961e3a59dce2d056e3a6a59ac20902d52cc683d8dec8c93192417c4b29802a2c969a8852527050ff606c83fc96430d2414343b9804e03641dc4af5915a3fac57a4b1fa6963b2258dca2714f609bc4d349b9932a265c3bf89a6889f116458a844e936f26e44db498393064aca18dc2630636099258bc0070bf92c56a1e8460962700448c845df8bbe27c2587c8ff04c52b2e5658e7720260a8c7df4b07a6963582582d34b1acd2c0653e8a75097627c257fd34b1d4923264648a3295eb43d41344aefa696356a573c0bb004d2b76018803b1a992b6e00482bc8c93192454b4ad7a6963b32562cfbd15892b2e5658e5d056a3f42565c29b053a3a1a562c87b0a4a23024b2cf911afa25947914ac3980e1e22560cd79053a361a554cf21053a3caa305c26303be079430548e19552238255fc63904c92af631c8962956b4d2c7634ab19e464bc46be48e190f6098c0f288e111fd2ab61a38349106d273619489cc95570dec5fd49d7810e0af24e6c31f13c520fe2dd883e8807100c30d89cc81b303644eb4a97a8d20be254ac0850579) (ReplayFast.packedGroup 6 0x1854a1b81971caa0bec86481d1849a36f20cdc6150eb9065e30a854e821b152c72989251ca90396042854107aa16640cd819700564b849d090f7057a1c1c3e780e5211234742dd85e310ba0744086804f081916fe2a090b6878f00c49b6438d914e0f1a00ec01d07190a6637a8298826b052409a436d8de60db211cc23f0a4a086c28c895f047115f60fe8529168915b64278918899f4fbc2be438d80220e320dfc4cf017a06fa1bfd34b1b9d050e41390ef10660d143ba825f028649721a1c62928f908361a187050c6e1b820bac84d090a28bc534877f1475055e003919881230dfc332408b89ea4aca003ce610842001c3948399113205948df88670bde15b45aa810500ae174c2c4894702a6181c5678251079e02449a588bb1e12022c751409181223a04780829f1f9902469a587ba800f1ca42f785bf214208342c48007049a227411240078e5217bc08280570b12484443385bf0b8251ac850889905ce08341038347012218540ab839f113e001c1958207073e01ac0b5812d02ea451c18a8b5504a202642ef86df034a1db43d486f9a6960afa048c10501222262353c84514a60c8c4f946918c56162c33d447f80660de43ec876708fe2012253c0330396067423fc00d0265112e2258e9708fe356425393a71c5511fe74c8e570d22112e23f8d591cae3a642a0844b0d4e3722225d34b1c561be474c854106f21f4c86b844b049a3a1c7208e7f0b320f941e88e928df300f40188e2b094e3562225c47f1ab23a6472b85dd08951a2e29d868a8d9f002487c46ab97d244e49b6469183823a5a345cadb21f115762a087e888971504018844a894f395c23f8e970a763a642ed855d1c82129c869455d9cae11fc74b8e990bb614ec22544a790964224836908518a2095ca4c8e3288ff0e6c7438e990a82395c2ee8e410b32434c9be884b2112421412b8259020238ca225d37d0b323902149c29309e1109e0f282e10df50e463558a1085c70f441cf41eb8b921a420f0c8c913290706018855c81eb03d48c9824d008a04dc0f081c122e22af42258962838303d487f851d03c241641269185008a04f49da813702ca070404c8b0f03d651ec58d916d221e258441c870308ee186c089884d0bbe1b7c4e681790d0e12ec25341eb95822ac49788aa883c309348c281b501ea058c022815d027a4ed419c805712b204dc87f851d02ca464c0e082f103c22c3ca3d8ab1106e4e949ca83a307a20e4422741e181ea06d40b1815d0672015c4ac91930a2903d6126804501ea0474307866103d6078418886ef12c608f20f0c1e1222107ae07a811d049a183c330851d0516078490486ed22220c4207ac0452322461433d81e1049a4bcc8c281c12222273c18581eb28f651d436a8601017a4ff407a41eb849a46149798b47146a42fc8ab8fbd07450786057805700fa25620e0d199008a46420dac099068e0d343c38789036e4d2c0f0824d036a07041e7947b189a31dc6228c1f18de314c2a282fd0d5e13820e0c1c103d6076421391ec836b070437591c10dd602649a581e1049a1e1c37986cf036a06dc3c48349069a0d1c45689b705c620dc49741b583b2070437581b50a050b8e04c934b03c209340db8787126d070604c81c1045b09345e341c183821e243c381e70df20d341a3886b0d16114c116847f05c6233e29489b3135e12144da42e3987a0b8a435c099036e21ac3c38c76838302645e38099036e1e243c386f306921bac1a5834d068e093436780b5115a26a44d989b7126e12ec0e080bd155a233c4c549379a5e323414e8cba83830d241a68347097607044fa892f998e1ab466141c1838226ea456cc7710d7311414e8c4c8f131bf437585eb23261a2a3c3d1850d151cd65bb834906960d341a389a90e6a096461c8c23186a176c13c8aa304d626f239ac34b068e0d344d48b770e6a09e45858c95192214dc2ed87868e6b0d241a68347150e26ac5424727961231bc028853701f91a2e04c8bc689f3422c3c4427f8d1609fc94441af8a6e44ea0afc1ff0a52015c03f807d02be06bc53040ab89f219ec0b793130a52015c0ff816d00fe24f4055825089f307fc294805709f219cc0b6816f00fe24f4055931304a113e624b872703fe21ac390807f09f205b40a491910e7e14a45aa88ad28f613f227cc52900ae01fc03e897903fe21ac27c82f702be073c1a6947b125e22ac14447278f1a19cc98e44f983fe24da24bc52900ae257216dd051092d048610d812105b624ec4a742db8436048416d84f9004d192e39a8ae485ab1bb437282410e4d0a6637282d505310c36932830c88f7192c23d4ab783ca05b24f5d2b30eed27260b2921a89e313c49a58ed89387176c68244f189e237dc4e189fd1fb5270e7bf8fdd0bb6226c7a944f189e236348df8fdb23be3f7429a803706f21f4483f8f7f0046176c9ad8fca89e313c47ee49bf81da1504a2749b181da50ba4d6cb13240913c67a98f7f010a03b4278455d8bb614dc2ae850f26f9029e042906b0ea6435c98f80a706422a7a422c329064a27923d1c6e50e522a5a264c7a3099221124c6c5410bb234924c4d39b227a2ada4c2c3a307e20e92348c6910b4125ce19d81c0830310441ee4135826a0602479c6c30d7a0c5c4c247b3a8d61eca40fc81f06f10fde7c488f31bc10f1e20a85c307120e741fb93dd0b12)) (q (ReplayFast.packedGroup 6 0x12b60da857880d306d40344339836a0ce218bc1b5062d0b760da82dc83df06d40f741ed836a07b20f4c1b503d1078e0da81e283b706d40ed41cf836a073a253c2710812510a252c1b50e361a4c16e4267836a041402b873304ce15aa23fc05301f90a7614d829c88db06d43a886bf16dd10c60098021161d034e25d80d288570d0c31486930d1e113a206c1e7106d04360868e5286a306e42e5434d9e8a43247d0410d821a112a1a5c53523be1b621a4c15705f10d1e0cf847e861b25a411242d785ae39ec72d82d71cf639f472385db0a821f4c86b90d31c750c2e2a090c702110b5e16b8e21007a2edc3c187d706ea39f216bc2d7237e355216bce7d1c8e0b5c0e08e7a85af391c73e854121ee1f643ac82d71b8203b424a800928410b5e9a589fd1c410b0e2ab84d4854f09c460b422d868a20fa0f3c30b03be0c320ecc9fd049d06de13780c501f106d60f3822d189207640db8b41188a06d416141d9854e079c0ec8c77230a079c1168c4903b231dc9b88c4505870a545bf41d9806e079c1168c4903b214ec5bb90c305610a9e01b81d903ce10c45dd422d83b215cc16182a704590b0e0f38b770e4e07620f3c1d90ae61bf437582d7013206dc5e381e7054e17ac294873483cf14a416b8099036a2f1c0db81d90ae61bf4375834b069a0d1c12685eb1352079c5bb8c9b0586320216bc1d90ae60b5c37e86eb0bd60d341a38f6085af07645bb853b05ae2d9c5598b2a85af2ddc0ec8af913850a9e9898bb283cf0a9c5bd829b184507660f381d9036a094a0ecc1e7049e079c0ec8cbf174e0b5c04c81b705363242153cb7704b20a9c5c4829b18f90a9e5bb834b069a0d1c1a882a714fe0b0c5c242d784a6079e0f381d9045b2f1c04c825083cf319c0f3803704590b1e8638a08845b2ddc1a483471a6630d42a08a090f2e42243ab884b2642306c54f41e7845a2d820ecc1e703b2464c8df816a82ab15a40aa42c585ba19f215ec7150fe907366f780ef1f4102963308252814309144c0409f816a03d2003d1bf13fa027c6a58007232200a40088d851aee021499088050e9e142c844824704ae48144ee409f814a001c8c88029232602840e682bd058a027c07682c6858b464c8df8bff0ce6271c20683370d8a1afc54b89d90ea10af60e680a5000e46440148015058a0b5c7da82bd1f2612b43ec87670eb2129a162c1cd014a001c16242d781da027a162c54508fd073605080a5000e4644014801513fa376c02889cb0b261d0c3a485090a8a41b43b28e17046604cc160810f283e37d2050c0a5232200444fe9193237e15a49c99205039a37d41518e172196171416b409f814201cc004800b094a027a050c7490e8e1d943a980a1026507368c88029000e02943e687d90ece1d6493e8132814b001c8c8802913fa464c8df8d571b8e395407681cd01490a662a582190ce60a6214ec29d0895001e4fe9193000e371c8df8d572322004472a8e3f01da333c12b8259240a38c2007c0ed01e6382a003c00f0546001c4e34299a2ee1cc435a88f2800f003c13b9193237e2ffc8c8801113fa001c70b8def0ce6103419b86c50d7e1d44294920b2366481454b87e109e9001e0078277000e46fc8c880290022067c1628db91f6a3db40768299240a095c66742c5a32646fc5ff8673081a0cdc36486c50d7e0be47d687510a52482c8d982c51b6e03b42158776881b19cc2a59193237e2ffc10c862f16de202c302812f073e06840ab8648834315bc7de412f8bce17943a0400f800e464401489fd0a9646fc09781a109e2362c6fa854f0ce6067c7ec8f7d1ea21b2410a80850c5e11442fa8fd30222003c7e483951f9e073468a41a1a32646fc5ff91910052005400889fd0a962c940d082bd1c2e0a646dc42bd95c20cc40bb42999e7a3ed47b6805101da4dcc03985090eaa1d0a0d0c1a1032a409c0ce8e16832b0a643038177283e2b8436186bd03b625ac3a8412f93fa46fc0ca82bd033e04bc6a5419593fa46fc15e812f032a36da15ecd8b1bea3df47a8854501da2dac87c8fcf00a60e547e44195a37e464400a801113fa2c940978d4b1b0a35dc4ee90b116d61f3c6d8908902120f2c6d7412fa322004400a8b25005227f415e812f0de602140ca412f81da3d2c79490b100a21f3c097840c857b376c9f0805108d906560ca82bd1bb51bce78f82bd8a8a4dca0cac5450579001e8df9191002a00444fe8db51c2206740cf901b207a3ea407680071faa2c9479b8051032a41042a290f8832b1b240bb400793fa38440ce901b237e152c0cf903d032a464c13b82a320821b24339862f16de180c0039117283519968cc89a28b831214a3141a18b8206840ce8e128b83381c0cf90208a9f3f140ce8df48a4316641ea450188224b6217ec2fd09c113e62ee889a87ab17749d0425f80ea152c1d2423d871e0e8a0e8c5bb04bd066e1a5864f04cd065e36b8500821b14d48e48e4f032e196c0cd810d1c8617e41c981d1032e3954727865b22321f3c3e8908920fe14bc716823d04ae347471a410d9c9e196c2548557021a39220cdc5351caa18542908b7f1c8e1abc30f829d168614442fb8e431c9a070c0948419058238b427c8d4f008601f4013855b04a5043671a819b0582065c72a8e4f0cb6185429a83d51c8e2d0c35790f30c3e043471685111c9613e41cb8d4e87ab) (ReplayFast.packedGroup 6 0x4334373816d02921262257c287029205b224cc07f12c512460a68f2e882b29f41758a368773041402b8415077107362f283dc801f003c0e6422d862e16a4116448986622b8c20e4487876e2512017c02f092111ee9a58eca887b419c6e6443784ae02fc4a640ad815a05b2116cf7d1d960a7c72a4001800208b2106c0010419050e00081428123000404840e58002039221ac00124b5105e0009094882700047eb43ff80024a5a1d8c001260d0ebe0008774875b000437043a9800222121c7c00111010e0e000883a83b71b1435f81da8703216445c8aab07510c5e01e879282a308740a842c99c960adc76042018d2612ba0e0c24305a613f2034c069047d045e51982eb14f103fe2398a80801738242ed8e0a8007152418b85328003002c0008003072a2402000c0010006332a005c00b00064d2c5f0400b8382002c48b843d079a2ea4672803b076234d2005c1c10006240462f83cd19ba34842ed83fe8007000c01d84e709c60b22002c20725f1000e07f800308aa247420f8001171e2c8c00186c308222472001c001000624745c7839700061bcc0028b988007000c27384e3154e2aba002c4e709c6001424440038382000c04f89108007000c000843d17d60e545e7400589ca139c408881510021f5454184348007000400193a7087a2f3c1cb8910800703fc27284e70006246c58e843d16062abc3e78801086e045c08580051619000e29d81c100620de43e788010006027c07f84e509ce24445ed8437022e042c5e1800595c6104ca0f40038a7600c41bc87d90f0a2eaa000c001000a03fc00580031a1611545d440038016001407f8003120e115448e4003a65e07041e680028017000400584871a35002e27484e709c612f2000c1c100160f340008003a11e1f3c10087df0fd613a427280030a160eb2100d0a719d100060e0800b079a13a427284e70cfa0e0c1c08009000214241bc87cf21220ebc1cd8b188017240448685410b7d001627484e509ce080421b8435000a002a100c4e909ce200c39c87dd0faa0e041c185090931002e005850d04020e0a0e0c6d909ca138c274838f098e0f6c1da81c10d86116a0e0c1c1082e03fa1c7c4bf159907060e084110382130c07f84550d12107c85584e909ca138c5508acd12a24bbc2398aa50cb211ec27184e90382130c07f84550d12107c2728acd25de2a94239895121562a841c7818f0ad617fa344c6890db3107c0e0468989ca139c2718ac9076a2b6232cc0ff09d2138c315862d0bff2b443bf8ad289870f2c0e044bf88220702209c0ff09d2139427384e308ae115497790ab15b2104c56341c181fe070432c891c838303fc261890708a2070401b84e509c6244c0cf84bf10422b7a261c1c129461ce43ea9119121912f62df84890a12130c40841c196b2139c2718489102a1f545578b3903822ccc21ed18501fd045e2ff81170879070627384e316b200ec0e08b630a762a9c1bc41c196b2243c1cd839515f607045a54487890e4762164c7e70911070627384e317be19f207fc6e90dd612f429486e90db203fc69582c9174603d45f3803d03810b263748d2b0db200ec0e0c3b10df903fe36c80ff059200ec37b8b2d0d1203fc01d86f703823482164c529097a0b2437d8be101ea2e7a37dc0ff007a1bdc69042c98db203fc1648bad165a03d45f8803d03821a261cd8d34859303fc2a282c8897b03fc2a286e90d122da45ae82c9859212f2375c6eb00621b6407f86fb07621bdc37ec3cd19c11bde2a286f68dd703fc3758d208df703fc2a2868916d22d7437bc81f09791bce018803b15f91bae27384e3154e4f822dfc4e909ce138c2448811102a423c3ea85be87630ec4a5346e98db21a2407f83d107962da45a794a70fda424439c87cf21622ccca588b528db31ba407f890d0a7e1a2448786d9122200f437546d98dd21a24487890d01fe1b6448d80310a7e1bae37583788db31a2448786e901fe243436c891d21621bae3e79091294e0f3c48446d98d121b6448746e981fe243429f8689121e244c25e88210faa0de455790b10062244448e891b0db3020407a46898d1203fc48689010a7e00dc1bc87d5102a139c27184888d8710fc56446bd84de0422344c4e909ca138c20f841119a62b322dfc4990705070627384e30381121e7f4932e8383121c68340ff9a7e31e407f890503820e5c59741c1920a03fc0e0868887ff529c83985be81ff335c1ff8b2f0d7a423c3e780ff22322db235ec6c3120903fe1ff8b2f26962fdc48280ff01ea112c35e87cf211e1b0e997839b1a711af601d837487ff13a427380530706423c3e783fe8d130e5469c467d89d2139ca46446d96de1b1423646498a822b6ca10437f912e0dfc31780ed26963b74a168eea8c5f4d2c6af460da3a2318200cc01100322dc2302c1ff0a52015c8a68a9c859f07e41674557812621c22a1c0690aad0af613681d121e20af2248c5430e5e240a150cedf1dc6124477341a98dee06a4225829f09e106a615081a88beb03b444445eb85a60c222adc5c3076a105494d41b5836a156a0cac1b503290b160da82c4853306d414c412f836a04ba0afc1b502bd04860da8120812706d4049447b836a11ea2e5c1b5167d164e0da88ee824706d40914119836a04622bcc1b50d1115be0da8740815306d40544557836a1ba22a7c1b50c19))) (q (q (ReplayFast.packedGroup 6 0x2c0453e80e713e1038e13984f3016a2c0453e89f101c60e045288659020a269450080e781ce1a245374381865623d413984f3016a2c040718a250a52269430b815714f1038e05a8a7d04e613cc58089f124ce294432c8327020a26949438a5d080a038c8e940b589e611a453c80b51286156c5288381095609cc19893a509d627c42d3c32323a5156e05a89a507020cc434a846914f223d49338a250ebe441c25989da8957169ca3a40b5816a25ba1c0ca4307023984528438184e627c418c835d08d229e4204827123c21f243e387f90126104453c827107022972234c27313e213cc08289a502ae29442ad8a430632136c1af91e108d21f2427587610d2612ac52e926b013222ca2adc6950662201a266c4c1222110a6210871b0f6617bc3128428871b04141c689a4895713342ad4273a26e294413986d912e629f425591d3096612d405e8e6d14dd09ce13991370d8714a4a3a44ab8d862942139c6d904e610840494273884212ac528897328d62b54139835e8db310042bf46d18a0e29d21afc34f020a2694500850714ea1c5c0fc84210afe17b493489f101c6052453e8b0114860b9c0a980d30d0e05e430a835e8d870c9453e446988d225cc19189f088d31c6c53a8105134a474c1c6c40521462972073c105134a212419391d3228a10140738a5d08d20e34533468994ea04144d2868914fa0c9c8e9840514ba41740ef8bbd11611a2608289a5099a1a4c368855b062a238c52e40e381c651d42e2892714fa29444f8832723664a1c52e850714ea2c042028f6905ce19fe1e3878c8cb3304c32c467d883e024a32cca7913e2294453e8a75293a0d7629489a484130be4104835c8c672cc46f4462793fa17b2152c2ab054a0b5a2bdc53b0af5185e3af9106811302240d189551d9917fe2f884db06851796294947a8ba308e4131459b8346256a292c03d151910e62fb84650871025697a8095039d13be0938100899f13bc41a446f923e48a21e3c13f026e258a1a6c5250a3a433c3bc42c98d0e483c00f42b18382154214fc72b099d037606e878c83a74614989816e8317062c237409381260ac47d1931303a5024e1d282b11f460a7c0498f7513fa464400a8ae105f60d346f24093853e27f46f285730126392c6bf8c57021e3e842a0851f01ca3d1214fc0931c9635fc1588fa31d824bc414f8f251eea166c303821b0a9219cc24891528563024c15882c8847708ec49082f88563024c7258f9d00760ac402191bf1f3e196c1bb82a30fa23dd483f85d1061a0f0c79242b19afe0ac49f08f9f0fb21d342f283c71e4917960498e4b05463dd48c8801127261742049c09303a60ac48c98f9e8127074c8c281d302ca3e0c2f28f9f1f460a5c04945e5a37e074a049c0931ee90ffe2aa83fe856315cc1d240939f0614ec02185d11c96047404080f51bca00dc1bc87d120fe0ac47928061293243fc10e88ff0a3a242c04980968ba30abc7c145bf958621e22d4c48902ed15ee5f4927b06ed158604989588a87053495a44c180fa01fc26045218afa13dc501450d8ebe37321f2cc5d22d1088641183e51b32010c110822487cb3ff441180311f0a14342a083790fa6435c1268f551fc216641f283d51ff20f447f7450d9ffa37ec0388a051eaa150454a44ef8c661a0c30b8705070649da274c149240913860728384893315a462e4293807a2b72142c14f248d087e388870b15d9068e1568292826b068c467870e824f171424c81570292190c08280570b121614093821f050a13ba093c105073651ac2e28b27029213848df81570ba205942d88057026a049c189833d09cf02f41284135802a04ac09a84c1067913862c491df049d0a1614282f8829345ec2f3814909ce273c270909e89cf1c848544149a2f61b942e2921b09ce05243c691b2829301040a444e78b8a273c36a44e18f2a1c841cf42fd81ae25643c6427b864e231202ace7300aa13a4734827b07a236fa13dce4504f639c402a84e91cd20f2c48a8e6684f700dc02a84e91cd209ec6a983750fb21d6472280ed07964e24733427b89d20e6c73440559c8a39cc2a0827b1b7e00dc1bc87d10fa641fc86b80551ce2176c671405589d239a41cd83951aa60154732427b9cde39cc2a084e91cd20f34733859709ce093471c8e630d66138417e827b25c219fc17d8e59091e25ec735932716a22cda285c5db264a143c2bd44e99ce613a42ee8e4489d338e4273850b1aa639cc2a085990b56212c8448e4509d239c49d0908504ae09640808e2e89d339cc2cc854109d2239c84282572931142e0188e450a4239ca274ce2f0bb239142b08e3889cf4d2c70f43098612504c2a144e58cd6076c31086271299138e01b8031007a350a26fc4b5149513562428dcc898714a402b88bf0ace260a257c7fd1341032e103814d019512468c085490e3627e20a4c11d12c5045e10392f30922045c19584ae822f081c866871f02ae2d5408b9177092224a48a0836925e64c4c29486e7029212f444889d103aa0ff403884df0eee198c53c8a251d2a031458087e2897b0cac25f4149956e09a208bc14909224bcc0ab832b1d2a081c866871f16aa14a41b4930b095e177c42684bd237e093425f88df11ee231c4ff8117142610542ac84090ed6135444a44bf83c211dc58d877f022512f627e81a903c20bac23b4149840e) (ReplayFast.packedGroup 6 0x23c405c810b025a04fc198944d148229b40bc8693034a02645ba86ff0d1a060449e8401074e296c63183e9090a0dec1668a648173293c6098a730a5225cc4f78323024a206c3e4882f0f8a21a405a88f1021602e4a3d84610c2a1b1435f8967017e145c532864f00c9042e294897313de02d46098a730da6496430a851714ca053c914912b14da02c408540b9982629cc4b989ef0646049440d87c90ee202d405c846108b6185421f886f14c9049617382ef05d202d407b8a32817320bc4f78a6d017210049d6810b83ea12dc5f240b9862a27bc53680b9074e48945398af309b60f6205cca6d13de042c53d8315244a0cc45398a41096e02e48f0410b89d6305a083c4b3062a474a040c5b90e2648b2001c157084213d4001808102ce054c0bb8a968007054c040817703ce17142d886430ba61614093856f0e52179c12780072322417c4fe87a304760044014800327b6451c44f883707be17cc1f08e010c923692040c10500ae10a2001c081020e095408386a30ba61524339835f0216000c2c8822c80071b2438d86bf05ba041402b81cd0005042e2a486730d920d7c083845502163df47658fa51f520df42968f968217041c0b286a30ba6138c50541078d46174c00391930b5a2144065c7d711be0dca040c251232200449898673230204bc0bb834927b60e7c44f8fbd0f46428202dc07f00fa14a402b893d10e205b2019c043010200cc07a824d23be2d54730807d25e645b428c851d05e21b8c3738125047e09942788107097e06c2019c08100b646fc06591df16aa398403e85190a3a08fc085816502ea3ecc7d58df11e56446469687cf0fb217648478767012600cc1cb8f951f320cac39e8463083e043a0bac253237e008c1ce84010102032c5aa807d23be146411f810b02ca0b9c05a851d1cc2010c19584bf0512099412b860b0dea10b49599219109a043c23a863a821f05d405a410b816a398410392f3219a1e6419586e704ca12fa078c32b286d032e8ef820705e204e4065851d06c204748d34095812a0f5a019c44b00660674099829d02160a2c278405ba6963c6c8df934b1e36016c0b29005010203d470b8037208e03c481d839720820b0c81640f1a6963c6c02d8fb5010203d470b8a8f01e2199202dc05b269646fc78d405b863a112c01d934b1e36001c82383770f9e41b40878fb5208e3cf42ac8023205a016c9d78f6c821f4d2c78d844b0076001c82383770f9e42241a5804329320c3412b84f1021e147c14e9027049a3ed470b8f6d0046067c084839d208a0f2c819431d88d20c0e33d80b4855b098c4a4826483b70c340088b28837b0d4446141a9877615aa06cc38901b247c2073c95b0b364dea071c1a901c60ab407340bf84ae02fc4b381da837705c40b6807d0ac105fe21f8c8e81d3174c20080e921fa02c494a817f14d610244cf417f8ba6100407490fd016215fc02b81bd13da05fc26d85ff0f160cdc38f83d31fe21b4c05a870d0d021a3c51f862d063a06e4461850103ae28841b285bb08260bc4518417f880215fc07490fd037a27b436f85d30162015c53b87070afe43f44f6929514ee05fc42381bb07ae02642898b55060506ee34283a7076e480440b8875037506f62e9840101d243f4058857f00ae10244c384b7037a269c34284a107ae0e9c1db9201102e21d419481bba26206ec05a44a18afe261c25b81bd134e43f436f871301320ca4289861b076b2d5405a41bd89b61bfc19b8ff1276a265c316831d0cc22a4a074c4010afe174c02b83b5130e26640de8715244a1bfc2ff80b11342026405a929505de03a44cf43b5880215fc20484a1074e27541e98a4d13da131c13883b514d5128620484010afe174c02b8b3d016229344f6871503f209c494a8a6b02f60ed41538a7709b61bfc2ff89fb013202d41ad926d0f8a1f2409688690f7e116c230842d0c2a189431684a1032e06e42b9839c854f0a9c275c7c324010ed61eb83d30132136c4248a76837b10042bf85d3037a2cf41d38999130e07d44d385d3016226841da84bb09d6267a0dec40113aa06f405844eb9332261c4d388af0d0a480440e88170f9621d48f485dd0d7106f64cc857f130e0f5c1fd83d3013251ec26d84c7134e21244cf41bb8e4a0bdc08a40ad8a5204f40ff80570159057e05e84dd037a13ac0ff813d0376077c0af88a2837b04f426e81bc89d704f49f840358d6a00d2255c7990169127624292db22aa170200cc52900ae0062142c1870509126e15a8e4283630a743d34185830a172a0b5c16b1f860ad4278416b8536126a05bc13d03fe05ac30280b7036106ce12781b304a111f69db881288e321841c744699b8a1a84110440f806200f46ad41a3834611c21dcc69d0b410e362e183b8836f10240db42c58c820b121c0c0370ab9087e38a821e86bf1224604435d8a96454a00ec01b00390486090840e8643059450a42738ff611f2136c34f0ad904563488114820f221c24e40e7852e0abc70e40e3889613c414a81a8816b02d453a921901c629e452880e704da2894a3a80b5020e29d2073c0b514ea19f420080b514ea48ac07180b514ea489432c40e38da202d613989f1016a29f40718a4301ce29e4673835c81cf039c13989f101c6290c05a8a7d0e520e343b540e7816a29f40718a4304e627c41908a510cb20d7c13984f3016a)) (q (ReplayFast.packedGroup 6 0x8bc4d68007232200a42e993a10b32024c78e89b11ae908be8df83868337171412b82190ba6002c8c88029027e052400393a1223216643e782651c7a3d8c0ed819a843308640089313070d086612a80110a9216341ee835f08ae0fd2100c0230125002e0058dd10a8e1494874400b8016086410091931b86004470682a30eba37ca10cc54b23be352410c8dd900a2464401482c10126377412c86cb045d086610091931b86004470681db054637ca100c2011c1a464c6e182af1bf1080614e854b043246fc1cf806d07ae0f7410084510c4606e4118429da326370c2a58dd9053a477c6a4429d807601444e5874d0fb20de42a08e0a8017024c2f6800b01710a665fd91cb013a169489d428ba3c6442213ad0d50679040e7cb81031e5108fe3038621283508ee1e891f283d307a44bb422d8662131210dc7012665084688c90f71a89072e6cf81cb1a89082624794650a6212dc4f9413193da04c452642039d16393a100c56909d2163a0f8c5db0171018e031821c803f41bc3b7801e837b14dc78441a9827e08720a9c01102a5066e8448d1d05463d3a0cac8a90fee441a0b4c67b04c62d2405a4135a64a024a097c0c504de1f8a093c8f7055e0a5c72140a5814a093a091ced5052e3c42070c33304c900d6310843703d90046008824f006a11b2065c411037900d633980350b52000a01ac1570ce60be40a6852900ae15242c28035025e460440593c70ef2032c070860d024e481a070c6730a92055c17c814d040200d40979181278e14a402b880b0ef2032c19e84ef222e446a065c165026e04fc1cf850506a900d6339852900ae18942108490802319cc065801120be1b244e34011806a1524339812305f205349888015019606548c993132416004429480570a5646cc1a640cb8a92464c3398acf006a048c17c80cb0336130a065c6730a9200d48c98acf2626445c98880150a52015c3d684a50352471201ad1932626482c88b867302460be424981f1029a18341049311002a152433080070a52015c173857308da454c12f829928b2017c2c7803522ee452c200856504221a8c3d688a50f0251ec09a87030196104442885ad0ffe178c1b7885d140603849254123a3264c4c9058673000a055c0b482070532516402f91770ca21fc409142018ce6000a0fac03107a9079e0fc81f513210736a3d809283970e146b84087810e36546cf81e70a82351401b8d7b1382177494283e12742020c1ef88ec810f2c4430a81e71a8a00dc11081cd09660f2c6cf8d93010e165c1ca911925c24e846c887cf0fb21c1c84888010eb24e141d983e30d0a115c22880551b2e072c2328275223e17ec23841cd9b3e079c0e683da83cf18bc6cf824d013e35ec6c7897b06ea1f4c86b81e71b361acc8d58a0b1b2617741e68d9483cf0f3c1e88d93126636520e6cd7b079a35141c380370a8235c40e682c71ad907362a4821b0ad212640e685330c0e079c30181e906ba18ba0f3c5490dea09441708300839b167c2ce81e9072a0d741bf41a58a6a14742a593b5066e05544b481a504a21624294947b05aa44f495981010d46059c1e883cd089e123c46b840f06f21f3c3e9909121ae4cac84d8f4a834b49c49da8155066e086c28e851b15160be416c8579046a15a40e68481034907361ca839907ba02ec36a896303ae0a3c90541a588c2113c100895882ab069428e81cd0876079c337815483cf07342b48697027e047c445845317aa1b520e6c1a50a96038c84c845e837f0c1440441a586624ed20c7c699224106160fd85ce82fb1b5c36e85e282ef261c4d084bb134d05d62039108828f13b404940d9a3be0bd428c9140817302e453d817501b20ca40c240d9982629cc0a380b502fa121453280d9017229ec0ba84bb05e228cc3bf83290c3629044a98a6d0d0a4abc898840102ee21f20c2c0d9182629cc0a380b502fa081c2428a65017229ec0ba84bb0a52268c0fd83fd025a0b2454c8a4112a629b20bec0d9017229ec6098a7302ea051c05a820702fa0b9c30d83ab251a29020becc1314e602e453d8175028e199c05a40d982ea02e453d8a4f064e304c53984bb028e02d429488f102fa1214532814f030a474c20080d9016106160a380b5182629cc2428a65149e05d405c8a7b0a5251ec0c282ef01a5061620093bd016105f60ba80b914f6293c6098a730976051c72880b482eb27bc0a380b5017229ec6098a73226e293c30d82ef05224ec4532846f14d9051e05c8a7b182629cc0ba8a4f028e27bc26e81bf017a080c19a832d209e3edc53682f31482061425a8a33063e3f020a3c175149e02e453d8c1314e6051c3b5810b1481051e05c8a7b0652304c29480b1080205d4527929514da02e453d868514e612ec384817710fa1adc30a82f702ea293c2948c1301621c9447881150e7e051c1db85a082eb02e453d8529182629cc1a78175080202c42bf929513de29b419381770f92305c943947a82ef1dc43df8af3251e48020bacc1314e602e453d817513de02f419281771ed212d42658a6c82ef02f426e82e702f905d61a780b914f6304c539852909760c9c06991d328f60b9c47881250daa036c17e41258b921cfc2e6818e82170cac4b040ab827a02aa05cc8f10bfe398426d8529149e25cc4f78323182629cc092881b0f921fe43b8882f0f8a21a405a89a303f6) (q (ReplayFast.packedGroup 6 0x474189401b850e0a2400d938a806b00d4218806901b60c7c3c64069806a04941344035806a464c8df816e806b2d540348251017a0c2c2a485690cd200d423c833d031e04940f4406984a201a409f80af022a006c39f8962822b15a40a8948b0352109a034c251022a02bc03441158ad21c640aa830d037e172408a40698ad211e427380e304a20cf4183806903ae1cfc36a406981c601a405d894a88f3271c12744278c8a109a1fac80f05910d86179827113c90c2e210881882a3098c36a82390dea05420c1c09900e202ec05e80af0842107c05c830b04ae09bc0c183ef08060bcc9e5812d040e0d82185c42101724d2c1e683f500620c2c821903110f21f3c97f8f668617176c817830b1ec90fd61ca89fd1e2a186477c43e78bca108c005435980e202e41ac91d30f921f1c25987610ff2216423c85b907ea04ec0bb8573017a0f6c1f383a288f3125c4f343f5a3a612cc93591dd11510a2e05c828b05e627b44f389e50b8e4792145c3f514a60b1c52f828b23d50fd61fa82e9148e293406384bb0fc50fd68f5827b0f92296446c82c887a70f4c00891bf07ea181c2a4800b022e1e3444681cc87a746fc10080a1189d0ebe1a280c5075d022e2c4808b070e01f41cc8d372566113c1e9408b82de0e64045438d8bda0e3400e84790bda0e643c68f5e88f3054c2f6447782a60e921c6c01d02a605ba00ec13f0b86007409b838c823704f410e80270236506a161c935012507e60fc82c2834b0cf417c805722a2017c45b81a522a510be453842e839b14a40e6419b8a52066a01ac8a70069079e29481e682d314a40b44125914e049223ac8a70999063e453818e88e3229c4b641778a5205da0a3c529028d11be45385fe8377229c0dd40e98a5203a214fc8a7053d11b6453848681bb229c06e44698a52148222fc8a70ac1116e45384c0889f229c2ab4449914e139221fc52909790236294808c887314a425740ff914e03fa065c8a7019510ce294866483c314a40f0440b8a52102a214c52913d5108e29487e0878b229c1e241138a52044a08ac8a70229104e453865c8643229c19044078a5226e2201c52916350fbe29483ee87fb14a420143e98a52284a0dcc8a703710f8e29489c487c3229c2b543d9914e1ac21eac529115d0f4e453873a877b14a423b43bb914e1caa08cc8a702310e1629486de86ff229c34c437d914e1e42054c8a7015102c629480b086eb229c2564365914e2a2a1b0c8a715390d7e294864686ab229c2f843518a5213da1a6c5290eed0cce45383bc865b229ca484325914e25d20c1c52903050c7e453895883db229c0f6430d914e2502182c8a71279009e4538026860714a44ce43018a52264a17ec52913290bce294898685d314a44cc42e18a52265a16ac8a70a650b36294899a859314a44d042c78a52269a161c529131d0b06294899e854b295c4f38a5f1092291a104c20914e214c45354133807604cc3b287d523b20dd47d842679e8218247c441d383a612aa10cc799060507fe03993a71de503d607a8d471b5644643e990d703fe0864039850b1af907fe329934b1ac208640398da70cb636b42a68d7d01ea351c6d591190432099c3e990d7006e01cc0ff85db0b5a4e8c3518da307965032133d34b21fe3582079d1190f9e00dc29d82150c1211242ba80f284b3118c82a40f583fe4d2c6b08dab084603d410c80731afa35cc2ed8a0f0c110866583919305ae07fc1ca82191b5a0a8c0508d88843300440e941ffa69635840ff809f04a507fe6d58da5141e35f42ee86091ae5041617780b480af136c210810500ae17a48cc858509ea099a0ccc199086505b66ae923e81e7175407941118a6e00ac35540f38b46133a039c21902223f8c079816d262601ca0b6cda920460b040b6407382ca01cc812416d9c0a03cc0b6825905ad05b6811803b06ea1f4c86b854101e605b4812934b15e23bc2088c0f302220b5c01d902306ea1f3c84482a51b5207fc70283cd201a3e447ad88bb0d7a160a0ffd023054a026416183db03fe3e42161d02302220b5c01d83750fb20a946d4875901e60f2c80f85f51f210a9608882a51de20b5c157931320490b064df8f9083ff36a407680f30a820f2c4eb900c822308641739185058103ce81180f310a63e42079d00f0a8236a43b98f9080e70b5c03982b71de101ce8ef851d072e0b5c03990150c2a0a8c7e18129048a33aa039c11100e636a407981ff204640641cb911920121f3c400843881e700ec81184790c123d6a039c111055e3f8c85887cf0fb21d343b3802d0c2a04cc0b581db1e62084c028872d00e6026c0ff900f01e63e42160c6010605096621180f504334d2c77841ff8846381407a82d70a8a42c43e990d702db0f441e6901f201a4d5c811408f811e09420a0c1ff027a041402b814102d900a60a4816680174d2c2f6800b00523c22005c00b0bda09642a480a4801708642e982c105861abc505803728b6189c00542c384b2174c16b803b0c123d62160c5d3089600ec3048f628053189c01442198432096408280f5049d09669a582590ba63c2444d8eac853b29344208a4a84b317b41268028843317b410c817304b214941bc87d90f0a2edc2f6821902e609642e9800b1e1244643e990d721a6096475641bd8a7a06f212cc0290bd9066e4cc91d3134100a60cd91bf0016) (ReplayFast.packedGroup 6 0x157c91841cd9a8a35c40428599216218c469887cf21120dac68e41bf8bb618220d5c5db1af506a602780512001068e314867a832f01440c44145828a2d5a0c5c5bb018a1c4c0fd8bfb07da12ec10741898b320214015807716ae1d0c3a39089106a029c13f889282b3452c0ac418386aa0d0a0b9c4110dfd05661f0938e82ab504451c40df85ce47ac3e090ef0f921d843e287a923960314982882510e6067c06f82be82a31d7c27d413188220fe2095c54902a9048e00581cc810f004404340db8a36036a08fc0350d85044e08e82da81f304f430640db8a5611b206cc4210015034e008813d263902de52287db14e102ae204843d01f102a61a8857d03f211a2052c2210346048a039c209156901be0a080aa80373a0c1618e528027007400d90a9002609440ed8421029217b2009c01d003646cc06d81d72152171400980730bda189c4049393049e02ec03740738842006a037c94b04e9006e00e9287017202c400d825100de0f441e68073030602441cd8b0481234d2c78a85db1e2501ce10488fd031501be05c803500de45dc6ff406f803a4a1c0588035016a05cc037934b1e123ab41b887d321ae186c54f406f8162236a00dc01d250e02c405c8035016a006c12980a513fa1474032836108161a9c1fa86bb0bb601ca032d26706362e4c1b1401b849a00d4a0c801d0026006c131826501b651640d4806524ce50da032c01d250e02c405c8035016a0d8420583f50ed601ba00dc0352832007494380b1017202d40ed835d00ca006c933836108160fd451a86bb0c36176c801406583b6007403282610cfd01960ed801d00261b54373802123120cf2010c94b0506088c4464013806a02d400e80130042035c2189287236602c405c806515120d74112851d051a0bec933846b06c2102c1fa824d00df1aec30d85db1ed6432470a4065806a5064544401d80de466400e85e5221e00d41de806f00ca44dc730840301720fbc13782f3065201cc82685db0d7501be01a80b7077a179473084030c3600748b686e5221e1c3403782f1015215cc1738065068a02e41f781e10b7609bc31b809105e61a1433382c124520d3205bc06f003a00d400140a9803a271c00e848280df0194037826f0172466403dc06500de09bc05c822f003a093a037c01d25e6179403d803500de008c2838101073613d4214920907c60882037c0a9013201ec2f28057022600d405b806f07aa141c0b7843902ee04b4a1281ab0802437c0458829069a1a6a05bc01d016d02a603d85e5003a08bc12a407b80f6007497982e880f70d3c8cc85e480cb007401a80b5060202a4510807b02ae02e420492f3226e398417389df08061c7419486bb097620bc2ed806480f702a451083010bca01ec1f340a9803a443c28385e480f7101401c8a1a80cb186c436887d032e44c200ec01d00f6179405c833500c901ee00e8035016a0c540ab806f12e60cbc102811301b210e430d868700f60ba408281fd052213fc9d880a909660a14160407b82ae0074037897302260cbc06c8687006a02d430d820508720c540fd807b020a0a4427f826b276202a42598285143d01ee0ab8035016a25cc089832f040a10e40fd8a9b10be05040ac82e7017a02a426584df093901be4ef89e504d60bca00ec06f02ae01ec03780d3087200d405a801d090a02a4211808b0bd900e620d838c803b00d411081050072047c523841b0039047e174840507cd00e6174878d02de008c7af803907cd034e283806e80f701ec08f811300de141c01a80b50e0a186c1a482e708720e1425d849d0152517432792b32452008c09580d3080211da095c2e91496291c20292ae823f015c037411394a6289c13582c681b328e450b826b05c102a6258830280f7055c037c0350bca0cdc195843f08060bc401a80b50c36044c05c85e506d226241f78ce7069a0eaa01ac30b006a2d542f2406593be09bc179403582be2d5401a807b00ca00440378251262615341d180a5158a0cf411e80a90a9e172421b833303ba08fa054c6030d3a0b52037c44904a5019603786770a4e02a438c86f100c902a603785270cee02a403d8b55006a094436a826503be076ca0d406f861600d45aa80a901b201bc2c985c907720cf2037cb5500de118422e80d9023e01ec1cd80a904a20cf42a5858706ca4f9488b8736823f00d403d830b07ae164c25192870792004c8c8825081b301bc68f40a984a601ee5aa803500f60c5417f89fd15e2198433b85270bae09944b4840c80f72d5401a807b15e202a4224833d017600d4224866b0ce20044037830b0c56188c31c8abf157a22342a787810312075c0f285eb02561144281820906ae02e2054c03500f62bc4008806f0ca60b5c03987cd03fe1f4c86b850a80f701bc01a846100f6117412789fd008e2af455f9287088603648b382e280f7118412680bb07a2117403d82cb004a13e4627407b883204a4587406f806a059409f812d16aa0b9c1858151085a047c17a816302ba23fc0e78453228606fc33a866d23260bfc047806f161e1e54128807b073e026421584010816162c0548437088a02e41b09425026106fe1d186390899054601a816502a20e8c0d08abf02a3323c0a885671181054601a8165073e464c008845907a20942092c361017100d601a8ed70cfe00d476b86d4822b100496c80b080d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b67a6821515ae014c7d9853b089600ec278800f0b32006c6f88065010a4b849d0827d100a1c1c2ea9231033e0ffa032d0c91be101861cc80a080a72b5c2b98c750896152c8df8d870cc237c400784e11e99011e0ed949904ae347436d8f4c805f008419b802f0176136c0238035003a0be40298bd5162a258a029c62d017e0b644704047804200bc351801b001e011c244801100a60c5c0ea898d25c2024c2cc8597079a3d0a029c02f00420cdc023862905f2004431680af08aa059418f8a9100a60eec32683cd130a2d32029c011091218a428a8a96808f008401784db06620cdc19d801b22a2011c121813702ca014c23782f880a702ec057830505ea0b940d284b90745011e26d88f8805f008400d804700a600bc255801d09b62f5433f86d4805f006c0108053008e471c19b86a30c5a189436286bf091201841f0802f003a10dc43d86d503d631740eb81ba805f019400d80b5005e42fc44b89fb05de16f4a24402f946a4504017808680cb000c00d9157017228d4491802f007a024a030c52304820df443d8a3500af007444b40538006011c02986c50d7e0b744bb40538662014c20e80e280a7000c023805f027e04dc21d8089003a2d7c0958b0e808f00d4314871901ee13f40898088805f003c7a08eb90b3200ba010c24f0037006c126804709b64c44369401b803600745788047049a014c33085190042027c22e4021825242640e18b0f111611ac010405380a6006c578824d013e27f4278844b02d60a6c01d9027037e3d72029c01b15e2093402b800300a6000c04f801d250e00d488783fd0c3a2b2a02bc0030036007412686610a3a0194029c11f0c36102a00dc00315e2027c12689fd0172006c30e809280731e9c0d8849b09e100de00181248037003c20085d9209a239400d402b800602e41048090801f11ec016800f1b0a01040b2809f1f1200ac01b806102c246145118fb5052e3df408e860f0506526447f8120806f3ea4794800f1b0a00b404f8def006e05947c4857b237e3ec2015c02d013e37bc0078d85006e05947c4839b1f523ec4331807f001e36141cd8fb1005a05947c48fa90cc60e5c7cb809f1bde00dc03089f7230a3ed468387d5102a0a5c8938f7d1f4a114c22784d8801f11ec0169185001e00e47d88fb50cb63ea2007c02d08f6027c6f7802b009200e47d88c6d0a7621e43e787d50fa2422442a907f08ce498498b85811e52143c28885550aa63e5c036800f1f6a014c7be821d01063d2c30f8707289e03bc3cd84350d0e092a029c00f00a63ed2007c0391f6211ec02b84671e5221e43e8907f262e3e5c016809f1bde00ac930850f0f9e4224345800f005a153404f8def00923d2c0428247224a095c17d933304362b8c1f8829e80af11ec016804900ae4c447da407fa5ca3ca202bc47b00723ec443c87d120fe0f0c79481db1efa014e2fc80391f6211ec43c87d120fe0f0c3ea88550f9e422429d802d013e37bc015861f1e96436c04280ef24c2160428787070f36091a01cc053072a00e2029c02d00a6027c23d4053801e00c49cc8372807300e47cb402d80ae00b47d880071d9600447da82b71ca900b602980571caa36140168fb5056e3b2c03f8f7d03b64bc4794407f9caa00b41518fb4805b14ec0298e55215e1f643a68d85005a01fc9b68f2880ff4d2c765853b00a6395485787d90e9a36140168af11bde4d0c1a38f971f5a11440d040579f52014c6c28e55005a015c794936d0e9a1f643e640578006015c7cb8e551f1201fc1558ecb06ba194c72a80531b0a01fc1ca82951efa01b4016897d08c617f44c088ab0a9206e4159407f9caa014c6c2857100da00b47d8866304b225f202bc05300723612029cfa9000602e472a805307320e6c04987cd167a1f3c1af8115211e0404081405388f601fc72a931100763ec41bb87d120fe3ed418e865b0546477c1e18f7d12d23ca201cc0391f6a151423f403980a600c47d4934301fa1d0c3a68509211e1f6498c87cd08ca395422a8fa48007108400185ec805315c414784b88007054c0ab842100060f742e9802908ae13d40a4801d02ce237c904803904cd00a6210808b00ae00e4014842100060f5c0a681bb070e455c0b089808073141c2c680d90072515c1f184050d99015e210800307ae174c0a4801d070e01f422f80550076099a005c0c301f5000e185919903b2000c0539199073613d40a48167241200740ab946b00fa002c0a08507007200fc02b80990ba60934057842f02360c5c13383e328ae23a420282a4800710842f680a7036a015c1cd800302ae034c217946b0f720d22053c38702a64662046c3cd047500f605683cd014e1044a1f83710fb21e140468edf1fda00f4418408da87e0dc43e79089010e02bc03e803f049e023408c820702c203d4084911504ae0bec00e833d11421224448408d810e01f40468257021203d675493a71ead029e1cd80879b3e029c043809f0c5d021e053862f00aa069c0438da1056a093407a41a7870e36740f88d7a814f35146b88541014e34743cb87d70421029e0538da1010e36746a28d71034e06ac1c041a79ae235142cc803706d64e82053c1cd1ae2351493c80850b32085401b8541223218c486481cb1a621f3c3e981f302f2422486b80a7034e347454f876904de03142dd87071d1a43bc1d885f903a2) (ReplayFast.packedGroup 6 0x3ae200fd3130036010c04a803311a246fc02391df02ca076c1b6851d287210bc587818d05f6007417a800f021a02d400f80b721923d22023c0950066234400d8047115650e4485832b1156117423091bf0cf623443c6842f0a86039404b9149293224fc9438b370796091401180d8808f00cc8df88d10036010c03e831f08be183c3d288ff003a0862019c047014e00cc8df8218808f00cc02381270019011e0198046814f0074021807d026e0c7c47f896301661bd44e440478f1a007403e86d50ba21bd490d4033812a006c02182e723be46440b2804701ba029c007810d003e231c98e80b706820bec19e80330cb603cc7a340b7801e225432d90c91e99029e04a804701ba059422e842d08c212cc021919105ce0c54011839d0802137405b80a7006e223c06d87050c361a0435b887d10fe20bc3df87cb0e3a49bc9fb80d1157102de021919100460e74200801d012a011c06e865302ca1184259807d08ba477c28c831524ce04e401983bf0ba22c3c05c832d088e0344426810f0406035441382a30f6a186c05b40dd82ca347a023c09502ca11848ef80432322006c1da807f001e043400f88df263a011c06d86c721cd036e19e845b2835011e021919123be05941da807f021a0d2c3768677152e0de485d8046812b006c129405b815e025201fd34b040200fc1e9839c807f00fc02d80391dc1016e78280db01ba3c1c331805a81bb037401f40db807e036c06e8f0681b715cc06d839c81bb15240498035003a01b41e340db806208046b1406396aa000a02dc1bd1e12498428783790fa6435c09a403f81b6016c7818f05007e05940b0815b06723c2c770865f0a8a0dc43ea8815224e039c0318ef680b705940b0815b0672016a06dc3d310a6024a005c1a90015032e3e087b50f921d8441290e10312484a050c19703a1013e204871318e220b442c9065104e1ed4877883302f612dc0fd85bb018a0ebc0e8910d036e04bc96093b7009e156429b818880d30594943813f049e09440d9802f067a01a4050845307a208c41cf40a184a202bc09f81b3049e00bc19e8069019619d401a80a10ae64a1c01c82e7026e058c17a918311fe078c4b18309015206442d98c5b17a60dbc32588cc8143094405781b3049e04fc0b2833d00d2032c33a80cb006a0cf401c813702c60bd48c188ff03c612e41848191073e02841e888cc81970be411a831e80d309941318b0f0dde077c03440b3803a01be11c8430800702e401a806f000602cc39180a901b61c4c06586290306110436086c703461cfc2598315058a15cc2c583750336437457b93b7148e1b742dd8a1903d60cc41d383c1053a28e2065c0b900de000c059872301b61c4c054803514a60b1c4f9833f01ea12cc104869102fe1a9c53491e10f921f1c3b087f910b203dc31180cb14be031c5fd819924d5032e06e80ca81ef00d405c867b08c22c5439f8573027e04ec20988ca81eb000c529806f01661c8c06d803501ea474a06dc035017202a452689ed14ee18a40c184410d8e068c33c83150ae6162c1928865239628842dc81eb076e2962059c0030802427404280b314ee18a40c184410d8e068c33c858b0c7e0c9406580db0732273a059c0b908120b7c1634003820601bc39180b90e0e1a8c01a80b313ca03dc1ef800301eb0c5441b8475031e0c42001c9e513da02a407a8002816701bc39180a9017200d432980b304f60ba40848a47022702e43838411024647e41fd8a4b074e127a084c71d105a216483284bb0e0e16e406392d315ee0fb40ba9487013a06ba059c06f0e4602a435180350ca602e41648a4d064e47ac07b87c907be16e40e380b30ff20a64001410381d202e2080c0b913da102417940f78d4600d407b89ed13ce104409191f904121a9c8e940f7817209ec1648a590822048c8fc83fb14d60e9c153400380060a2a07ac00306b103be001811481d7000c0f340e5800605a205cc0030171036600181468067000c01940c38006179205dc003043d02c6001835c815b000c12f40a78006102a050c003072101d60018074813f000c1fe4091800609b2045c00322ed017e001805e810b000c058407f8006047a036c0030ac5019e001915280cb000c574404580062baa01cc01100ca027ca1f804502ba058c0b281370672009c02680390972019c0368263003901b607e8aee80cb4614128405384d2007201cc0110745007e6f886331bda04b446f83770f9e1f543e882a310aa41fc6ef801f1bce10646f683c31bad007e6f4812d0c2a17dc32d82a3055e0e4c6ef8de1003e003c6e5852f03b6375a00fc2b70019001e2b991bf000e09dc01c8b43049a003c46f800d00a60d0403282af003d019604380551bc23d0407283f680a746341578dbd219238d201cc45d0006001c2a589fd0c2202842b382d5072a164c1eb401f9a9e36f471a91190fa6435c3ec87590f9e422429f927921b64c7c9908a9f01d63a32003d1bf0ae6003401c8127049a151400388df140e44643e787d90fa642243ac90d700a6353c7218e35038a085c2fc927921b64c7c9908a9f21d616d4075801e80a70a8c6bc8c4309c23cfa006cad700a601947ca801b1f66112c29d8df1033a2014006813280cb003c0368277062a2b5c0298fb30a76112c00d8f4d0b3200ec6f88065010a4b849d088050d0e067c799905b223d)) (q (ReplayFast.packedGroup 6 0x57c00e8001167a19f2000c03d0002007400580b5002602e401d8041008e0b1c17980e904f5011e24280a90172004c38a8409008e014c88384b304122034977883709ae016403a89f28083002c054803d0002007400780b5002602e401d805114ee23ac4f6832701d2010201ec00100161a9c0058013003a003c000803b009e014405c87150b76135c3e090ef10e600f453b85a52892007c99b8d80807b007420f803d2891014660982c8809f004c05c84f3012a129c0bb91448003002c0004041818a1c5443284d70cc614dc2ba90fb057a4bac02880ca800300bc0b9802f12e6471c05486a30172004c01d85bb016a007404282510d1a0e9c082944b06de1f242b987f903a64bec52c82cd13ce000403683230cb6037a005d137243200ec00e80b91cc20104389806b00160bcc08089f3116a27840fd8b55016a013c4f1832b02a2143410489530f1d013e31b81fb0b76031438983450d0e0ec41068417086a0ea43ad879f0aee15d43de81b700aa03ea005d2191cc201ac020803b003a2d540fb80b90e2616ec89b8345016a019c89b800b017216ec0628409009e12ec38e876b019e302c09788270b460274028807721de1d0c9e4825c809f02e420480c5042607dc38985bb068a28dc0278637045608a45388075104e20b487787b50706419442c825d02fa06dc07d8061258101d605c8409220e1354259880d14d204c469b8a5f06f6062a005c1f7017216ec03a80c5081221cc3ce87a121de1ebc417876110ae373438e81b701f604ec331865511f628dc04d809d05a2002c0a2407581721c4c2dd834500cf0b1c0bb82fd0c6e019c41383b107060b84342832b274a0b02035c2f1008200ec05c85bb003a44dc1038b5525e604e486680b5065609dc37289892412089c03582f313d221cc8ea84d480d702e42dd81f700d60b1c5228a69018a05e40a184d480d707dc05c85bb0976019c41390ef0f6a21cc79982e0808300ec05c85bb226e0d144f68a770e0e01041788b5525e604e405a832b04ee28fc3a589891e66298c3db8635071d01065188a77226e211c035832b021602d403a8685008229aa03ac637017229dc38385bb068a0e0c43a9131274a0822035cb551099019e05c80e929350156050910c8083131c187403b8082004c01d92191441010601d8a21069e040c20f812280770c0405c801d081201540098041144e25cc4ef85a700aa0104513897313be004c18080b9007602d425b8a1f00da019c2428a1c8083007402a8013060202e4204803b04f6277c040804127fe220a02ac30103f602e420488d3003a44dc4ef803b016a3984513861b09761dac35d8329255e285c2d2816d143e1a0c8fa8055032a286a01dc06b226e01ac01d8a27060202e420489df0ed6042c50b406b803a004c18080b9081201ac513827b02be277a035c441020e060a02bc401073e159c03a851d0a961524035808508020e7c2b380750a3a152c2a4806b139e05bc1c48057066e0cac421843b021e029202bc013020a46c402b406ba1fa0f948b4806b0a864aa4061808880eb100403a409784e202e2040c105002501c61cd83d2807b007c056401380262934268801312722932009c095004202e4174840903f613cc03888dd007a0cbc19889e514a6186c35d84bb255e16940b68a4b0d06044c523819500aa004c34f403d947202e4174840903f601c401e897314a61a1c0b684b5017a132c525403d947202e4174840900e2194c4f2833d19ce136c01783db03020e9c52380c70b72065404083eb096e16f41078a4b007a286204ac315004101c6038815f13c901c605a800305ea28ac17380b905d2025420480711492025c52380a70226294a053c2e90172060c31484b3220e20ac11687af02a9025e05a809501720ba420481fb00fe04242378a52812b025405a4071816a01c404ac723149901c605a836706f6323c0a7846300fe0ba405c84f30e2607ec2048389148e031c2dc883d07da01c4259914703062032041c3e11a3d01b617781c880cf11cc0ac40478e2616ec06281b7059e02ac3b0866310ba04ea000c1fb0e26441c605804721ba220c413882d105e014c18c82ed21de2164000403d807a4e3a030c577031101562d180470e261df43bd874d0fde01549698185018241e202ad107105a419441387f303f602749b18bfb268605d2029c5bb104e20b441990ef20ca21643e58873104a1ec42f0811106b5000638985bb0f62255c2bb8657000216542d7884b211241b402982490012032429c81d080a7097412d80cd0465011e2ba85b71419010e933801c8083061c105403d817e18b407f403b866e1102010c02104a5008e9a58022806700d4860801c804701c400f8eeb0a8200cc02a80231dc20e6c01e8ee91b9e3ae41a385db1dce0f2c45d8ede8047007c01180351d71008e00f8401007600cc3c68041073a008c75c40418a923ae4036806700a500ee019801f00aa3bb41518ecf00c2007c01980551dda0a8c767803b1dd615041bc87d5102a08844b8848b08c62602019c01f0ec6150400f934b06e21f3c848807d006605840ad8041078a06ec22b845501063b7c15083b2806700cc2a083710fa6435c9a5801f00fa46ac22f8ede8067007c9a58eed0d5a3b9c2a083710faa2054110861b00660e6476e912708a63b8a019c54106e21f4c86b8ee90a16) (ReplayFast.packedGroup 5 0x2e4104803d080e177c5b2884d147a475a002c2070032482c0028050800700a40018015027a00a409682e705ea059401a8039272a004c00780550c2619dc2938401017200ac00d90ff0a32146c28e9059013a005c007802d1f4e360444a8f271eee09e42df4017862a005c353402d80821f143e387a910b21be401b87b080572bbc56b806d081e4cf200ac0290006057c01482f5006a00fc00f920b07461e54050802b26220054a0f854d0c5202e42dd80130e2a0e94200837b222e0b9c19f86530d4e01044b287c90f820cf4a0d87f907b21a04910914b07160e0c516863d14a900ae00f83a30f2a006c46f802d0ca6117401581c325ca27fa01fc02905ea00d40168653163e14dc18b83790fa241fc01f906900d900fe3ca892c80530204014402b8036007c632802a806f196c1a2805d06e212a435286a90fb21f4c28785550aa615641d6875921ae16ac6b58dd70f3e00c4029402b9bda394c6c184e11e9100a6015801f01f200a4009802b003e05bc4e7812d230a0e8c10c807f006e0074388832327ee1f143d480a1197a09dc03a40298056007c17c814d228e00ac17c801f074601cc00e8021005203240508047241500a600e82f9029a006c16c81a1007e01240b18453005202dc1ed403f85f20074042801f222e482c0ed801d00d600fa039c02b003e0e8c17c814d002601cc05a8001012a1f943e287a9010604b402490ff00ea146413b88bd0181020e00f920b014101ce00f83a305f2053400d80c505b2021403991850092058c01480a7016e026c05f87a500423ef413986e70dde4c8c19e407385f2007c1d180c5010a076c905911700e6007c90580c500d701ac043808280e7008401fd41b0dde01aa015c15f0056004c01f80971bfe10ca01fc00f163e024c2ec80b88057094401f8021005e0f4419e808d005601ca01fc41f04a20e9459e803e80a30fcc7fb8001014900ee028803a808f011c01d400b84ae002a000c257000101be037803a80d301a401d40cf81c200ea014c0290075007612b801c80f7095c03d40cd81de00ea065cb0f00750326156803a818f0f1c01d40c584ae44f2061c2570641030657a803a817f258c01d40bda69624c205bc3a1007502b6954803a8157412c01d40a7851e00ea052c2690075028e9a58eaa8143098c01d409d84ca00ea04dc0d70075021e2e4803a810b08dc01d4077a6963ada03ad34b057101b69a58e9a80d71b5401d4067a6963b0a030d34b057501669a5808708fe3b7202ac2f512fd014e0e880c50192028a028c8ff03c5013e031805e808f0b4c08e813f161d01061a993b301d5001e0089193000d00f6933803a8003))) (q (q (ReplayFast.packedGroup 4 0x1418a8003232604b400882e70ae6005432980350012004ca248aef15ae16cc020840f27c21f143e387d90faa1ea442c874d102a01d42fc8863017241bc03c84090919005600080050006464c03440098b16161c33681ed03de0dfc19e40058006034c00280350006001c00280350006004412182f500221d72002c003000a482c004824e800b000c9058005001302c4003854b00650016905801300060044002801d012e11740048419014100261498745059606b41bc90f90f9e00248448d190049001600180110e8a0be40a68b350152004c1738243001a0ac40e0809115de4dcc00287c904a21d8404c802f015e438419e804b013e0a0446a8026800b0c5413b82e7002602443e287a900c202b43e38859241602942d9831500220b9c2b98461083a12cc05d809f1ed2178c032861b0089000e002813d00062d5400a80170046001400182070f560da497990cd06561b9400c9209017202d44e8841507d2177c17584090ed628a200cc207219a1b9c06180c6802f00140b28015802a00140018207139e210c0b8814b027e11c4005806e802b000c002813f026e005400580ca802b000c178897e800b001400a8117000500560b78005802a007c00182f705e2001200ac2510132000c178913705ee398400281b5243210bc4748001016a) (ReplayFast.packedGroup 3 0xcdc19a813f00221d1417881370076023c0c9831f13a601349c7810f01fa3592006c00300221d1457790f70fa6435c3e78ad7000a0cac004805f087601dc2fc821700625124007857304a202bc57f831f153e182402686ad0c3616d423e942080130014001801100121324212845d00864262004c0050656000c008846108ba42640d68243059600241e883cf014607d46274009800600443a28005065642640d690f70fb21d6412180bd01da1b3c24a400580060044002801f0732059400482f5006a1c84121944910b6003449585510386134c033400980060014000c16500e20e640008b3d019900160108005027a)) (q (ReplayFast.packedGroup 2 0x2ac05940078002000c0028063000e02c400580ce800f000400282a901e2038a002c001000a008c0318080800b00840018005027e4644001800100c6015c040876310ee15041ca8058800b05bc000c00516aa000c000800505ee000c004854b232202c40038bbd00650026127800d003a001419580090006) (q (ReplayFast.packedGroup 1 0x1400180070f56018c0454007800e00140008003009e002442190588013001c09f80010006464c0448001000601ec00282070272273c8888471219a) (ReplayFast.packedGroup 0 0xa000c003839b0002081c03e811702b6016c18f40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29754 : (runProg 6 (evenMask 217) (s29754,get4 s29754 0) p29754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h76 h84 h85 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3697,(R Z7685 u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z5143,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨(R u113 Z2940 113),Z6985,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3880,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1273,Z5440,Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6406,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z7150 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z400 u88 88),Z4328,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1465,Z5962,Z1465,Z1465⟩,⟨(R Z2502 u108 108),Z6651,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7270 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4726,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6115 u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R (R Z6801 u88 88) u108 108),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3491,(R Z7501 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3746,(R Z7728 u118 118),(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z5218 u20 20) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 (R u100 Z2068 100) 102),(R (R Z6296 u85 85) u88 88),(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z2992,Z7042,Z2992,Z2992⟩⟩,⟨⟨(R Z269 u38 38),Z4018,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u26 Z1297 26),Z5628,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2321,Z6464,Z2321,Z2321⟩,⟨Z3175,(R Z7183 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z446 65),Z4472,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R Z6012 u108 108),Z1510,Z1510⟩,⟨(R u113 Z2529 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z7307 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z690,(R (R Z4780 u20 20) u84 84),Z690,Z690⟩,⟨(R u100 (R Z1867 u98 98) 100),(R Z6152 u108 108),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6828,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3542,(R (R Z7550 u88 88) u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R (R Z7848 u108 108) u118 118),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5255 u20 20) u84 84),Z969,Z969⟩,⟨(R u106 Z2112 106),(R Z6348 u85 85),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3049 127),(R Z7081 u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4148,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,Z5749,Z1341,Z1341⟩,⟨(R (R Z2373 u38 38) u42 42),Z6524,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3213,(R Z7208 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u106 Z503 106),Z4540,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6046 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6712 u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3328,(R (R Z7399 u85 85) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z722,Z4853,Z722,Z722⟩,⟨Z1911,Z6182,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6890,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3614,Z7584,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R (R Z5298 u20 20) u84 84),Z1174,Z1174⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6387 u88 88),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3088,Z7106,Z3088,Z3088⟩⟩,⟨⟨Z349,(R (R Z4222 u20 20) u84 84),Z349,Z349⟩,⟨Z1390,Z5860,Z1390,Z1390⟩,⟨Z2401,Z6615,Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z7231,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4678,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1653 u88 88),Z6090,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2610 49),Z6753,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R (R Z7472 u85 85) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5060 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,(R Z6215 u108 108),Z1978,Z1978⟩,⟨Z2883,(R Z6947 u88 88),Z2883,Z2883⟩,⟨Z3647,(R Z7638 u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3706,Z7702,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5147,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2050,Z6252,Z2050,Z2050⟩,⟨(R u113 Z2952 113),Z7019,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3884,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1283 u90 90),Z5458,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z6430 u108 108),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3136 63),(R Z7163 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z405 u88 88),Z4428,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1480,(R Z5974 u88 88),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z6660,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R Z7276 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4753,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1796 100),Z6122,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2685 100),Z6807,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3500,(R (R Z7510 u88 88) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7787 u108 108),Z35⟩,⟨Z934,(R (R Z5235 u20 20) u84 84),Z934,Z934⟩,⟨(R u102 Z2072 102),(R Z6308 u85 85),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u106 Z3003 106),(R Z7051 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4032,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1301 26),Z5699,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2342,(R Z6476 u108 108),Z2342,Z2342⟩,⟨Z3188,(R Z7190 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z452 65),Z4496,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1519 26),Z6020,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2533 113),Z6692,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,Z4800,Z695,Z695⟩,⟨Z1885,Z6159,Z1885,Z1885⟩,⟨(R Z2775 u22 22),Z6836,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,(R (R (R Z7559 u88 88) u108 108) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1048 u22 22),(R (R Z5262 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2119 106),(R Z6354 u88 88),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3057 127),(R Z7086 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4172,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1356,Z5824,Z1356,Z1356⟩,⟨(R u106 Z2380 106),Z6532,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3222,(R Z7212 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4550,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6060,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6724,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3355,(R (R Z7408 u85 85) u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z730 15),Z4858,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z6188,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6900,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3618,(R Z7603 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R (R Z5302 u20 20) u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2193,(R Z6391 u88 88),Z2193,Z2193⟩,⟨Z3099,Z7111,Z3099,Z3099⟩⟩,⟨⟨Z363,(R (R Z4236 u20 20) u84 84),Z363,Z363⟩,⟨(R u26 Z1395 26),Z5869,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6623 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),Z7235,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4692,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1657 u88 88),(R Z6095 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2624 113),Z6763,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,(R (R Z7486 u85 85) u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5067 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1999,Z6220,Z1999,Z1999⟩,⟨(R Z2906 u118 118),(R (R Z6954 u88 88) u108 108),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3663,(R Z7655 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R Z7716 u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5187,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6272,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u113 Z2958 113),(R (R Z7029 u108 108) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3980,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1289 26),Z5484,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2300,Z6438,Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R Z7168 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4448,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1497 u85 85),Z5981,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u49 Z2515 49),(R Z6668 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),(R Z7286 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4765,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1800 100),Z6136,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,Z6820,Z2700,Z2700⟩,⟨Z3517,(R Z7519 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3763,(R Z7813 u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z940 u20 20),(R (R Z5243 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2096,(R (R Z6332 u85 85) u108 108),Z2096,Z2096⟩,⟨Z3018,(R Z7066 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u86 Z287 86),Z4046,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u26 Z1305 26),Z5706,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨Z3196,(R Z7199 u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u26 Z476 26),Z4508,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u86 Z1535 86),Z6028,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),Z6700,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z7350,Z3319,Z3319⟩⟩,⟨⟨Z713,Z4808,Z713,Z713⟩,⟨(R (R Z1894 u33 33) u38 38),Z6168,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6867 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3578,(R (R Z7564 u88 88) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118),(R (R Z5266 u20 20) u84 84),(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118)⟩,⟨(R u106 Z2168 106),(R Z6368 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3068,(R Z7091 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z320 15),Z4186,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,Z5833,Z1366,Z1366⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6592,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3227 u118 118),Z7216,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4634,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1617,Z6075,Z1617,Z1617⟩,⟨Z2594,Z6735,Z2594,Z2594⟩,⟨Z3373,(R (R Z7421 u85 85) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4890,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1965 102),Z6200,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2855,Z6910,Z2855,Z2855⟩,⟨Z3633,Z7617,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1202,(R (R Z5306 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2203,(R (R Z6395 u88 88) u118 118),Z2203,Z2203⟩,⟨Z3110,Z7115,Z3110,Z3110⟩⟩,⟨⟨Z369,(R (R Z4242 u20 20) u84 84),Z369,Z369⟩,⟨(R u76 Z1426 76),Z5890,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6632,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),Z7245,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4700,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z6102,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),(R Z6781 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7490 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z758,(R (R Z5071 u20 20) u84 84),Z758,Z758⟩,⟨Z2004,(R Z6227 u118 118),Z2004,Z2004⟩,⟨(R Z2910 u88 88),(R Z6958 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3670,Z7670,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7724 u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5211 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z2061 100),(R Z6288 u118 118),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u26 Z2972 26),(R Z7038 u85 85),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨Z247,Z3998,Z247,Z247⟩,⟨(R u26 Z1293 26),Z5506,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2313,Z6448,Z2313,Z2313⟩,⟨(R u127 Z3163 127),(R Z7172 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4458,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z5999,Z1503,Z1503⟩,⟨(R u113 Z2525 113),(R Z6676 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),Z7291,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z680,(R (R Z4773 u20 20) u84 84),Z680,Z680⟩,⟨(R u100 Z1854 100),Z6147,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2707 49),(R Z6824 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7538 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,Z7831,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),(R (R Z5247 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2107 u33 33) u42 42),(R (R Z6342 u85 85) u118 118),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 Z3030 63),(R Z7070 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4124 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1309 26),Z5743,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2358,(R Z6516 u108 108),Z2358,Z2358⟩,⟨Z3201,(R Z7203 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u106 Z492 106),Z4532,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1542,Z6035,Z1542,Z1542⟩,⟨(R u49 Z2543 49),Z6707,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7391 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z718,Z4827,Z718,Z718⟩,⟨(R u102 Z1901 102),(R Z6176 u85 85),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),(R Z6883 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7571,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1130,(R (R Z5288 u20 20) u84 84),Z1130,Z1130⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6376 u88 88),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3083,Z7095,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4206 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z5853,Z1376,Z1376⟩,⟨Z2390,Z6600,Z2390,Z2390⟩,⟨(R u63 Z3235 63),Z7226,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4644,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1630,(R Z6083 u108 108),Z1630,Z1630⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R Z7437 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z745 79),Z4900,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6208,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2871,Z6925,Z2871,Z2871⟩,⟨Z3641,(R Z7628 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3875,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u26 Z1236 26),(R (R Z5310 u20 20) u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2229,(R Z6399 u88 88),Z2229,Z2229⟩,⟨(R Z3120 u108 108),(R Z7123 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z377,(R (R Z4248 u20 20) u84 84),Z377,Z377⟩,⟨(R (R Z1442 u84 84) u90 90),Z5954,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2477,Z6643,Z2477,Z2477⟩,⟨(R u127 Z3259 127),Z7261,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4714,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6108,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R Z2668 u36 36),(R Z6793 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,(R Z7497 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z766 15),Z5127,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2025,Z6232,Z2025,Z2025⟩,⟨(R u49 Z2921 49),Z6975,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R Z7678 u108 108),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,Z7686,(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z5144,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2038,Z6246,Z2038,Z2038⟩,⟨(R u113 Z2943 113),(R Z6987 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1274,Z5441,Z1274,Z1274⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z7155,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z401,Z4360,Z401,Z401⟩,⟨Z1470,Z5963,Z1470,Z1470⟩,⟨(R Z2503 u108 108),(R Z6654 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,Z7272,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4728,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6116 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6803 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3495,(R Z7505 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,(R Z7730 u118 118),(R u65 Z31 65)⟩,⟨(R u86 Z909 86),(R (R Z5219 u20 20) u84 84),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6298 u85 85),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u106 Z2994 106),Z7046,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4026,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1298 26),Z5660,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2326,Z6468,Z2326,Z2326⟩,⟨Z3177,(R Z7186 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z447 65),Z4482,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1512 26),Z6015,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2530 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),(R Z7309 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z691,(R (R Z4781 u20 20) u84 84),Z691,Z691⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z6155,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2755,Z6831,Z2755,Z2755⟩,⟨Z3543,(R Z7551 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R Z7849 u118 118),(R u65 Z64 65)⟩,⟨Z1037,(R (R Z5256 u20 20) u84 84),Z1037,Z1037⟩,⟨(R u106 Z2113 106),(R Z6349 u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3050 127),(R Z7082 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4158,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,Z5750,Z1343,Z1343⟩,⟨(R u106 Z2375 106),(R Z6526 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3215,(R Z7209 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6714,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z7403 u85 85) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z723,Z4854,Z723,Z723⟩,⟨Z1912,Z6183,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6894,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3615,Z7585,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1176 u85 85) u88 88),(R (R Z5299 u20 20) u84 84),(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2189,(R Z6388 u88 88),Z2189,Z2189⟩,⟨Z3091,Z7107,Z3091,Z3091⟩⟩,⟨⟨Z353,(R (R Z4224 u20 20) u84 84),Z353,Z353⟩,⟨Z1392,Z5861,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6616,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7232,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4680,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1654 u88 88),Z6091,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2621 113),Z6757,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R Z7473 u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5061 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R Z6216 u108 108),Z1989,Z1989⟩,⟨Z2884,(R Z6948 u88 88),Z2884,Z2884⟩,⟨Z3649,Z7640,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7708,(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z5168,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6260,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R Z7020 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1285 u90 90),Z5460,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6432 u108 108),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3137 63),(R Z7164 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z406,Z4438,Z406,Z406⟩,⟨(R Z1494 u85 85),Z5978,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u49 Z2510 49),Z6663,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3268 63),Z7277,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4756,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1797 100),Z6124,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2687 100),(R Z6816 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3501,(R Z7511 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R Z7790 u108 108),(R u1 Z36 1)⟩,⟨Z935,(R (R Z5236 u20 20) u84 84),Z935,Z935⟩,⟨(R u100 Z2073 100),(R Z6316 u85 85),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u106 Z3005 106),Z7052,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u86 Z281 86),Z4034,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1302 26),Z5700,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2343,Z6480,Z2343,Z2343⟩,⟨Z3191,(R Z7194 u85 85),Z3191,Z3191⟩⟩,⟨⟨Z455,Z4498,Z455,Z455⟩,⟨(R u86 Z1528 86),(R Z6022 u118 118),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),(R Z6695 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7319 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z696,Z4801,Z696,Z696⟩,⟨Z1886,Z6160,Z1886,Z1886⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6837 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3572,(R (R Z7560 u88 88) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3810,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1049,(R (R Z5263 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2122,(R Z6356 u88 88),Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z7088 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4174,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1361,Z5825,Z1361,Z1361⟩,⟨(R u106 Z2381 106),(R Z6583 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3224 u118 118),(R (R Z7213 u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4552,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2571 113),(R Z6729 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3357,(R (R (R Z7409 u85 85) u88 88) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),Z4877,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1952 102),Z6190,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2849 127),(R Z6903 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3619,Z7604,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,(R (R Z5303 u20 20) u84 84),Z1190,Z1190⟩,⟨Z2197,(R Z6392 u88 88),Z2197,Z2197⟩,⟨Z3101,Z7112,Z3101,Z3101⟩⟩,⟨⟨Z364,(R (R Z4237 u20 20) u84 84),Z364,Z364⟩,⟨(R u26 Z1398 26),Z5870,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6624 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7236 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4694,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6096 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6765 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,(R Z7487 u85 85),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5068 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,Z6223,Z2001,Z2001⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6955 u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3665,(R Z7662 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,Z7717,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5191,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z2058 102),(R Z6276 u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2961,(R Z7032 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3982 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1290 26),Z5496,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2303,Z6440,Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z7169,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4452,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1499 u85 85),Z5984,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2518 49),Z6672,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7287,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z669,(R (R Z4769 u20 20) u84 84),Z669,Z669⟩,⟨Z1817,Z6140,Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6821,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3519,(R (R Z7520 u88 88) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7817 u118 118),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z5244 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R Z6336 u85 85),Z2099,Z2099⟩,⟨(R u63 Z3019 63),Z7067,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4048,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1306 26),Z5728,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2348,Z6500,Z2348,Z2348⟩,⟨Z3197,(R (R Z7200 u85 85) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4512,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1536,Z6031,Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R Z6702 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7380,Z3320,Z3320⟩⟩,⟨⟨Z714,Z4809,Z714,Z714⟩,⟨(R (R Z1896 u33 33) u38 38),Z6170,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2806,Z6868,Z2806,Z2806⟩,⟨Z3579,(R Z7565 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118),(R (R Z5267 u20 20) u84 84),(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118)⟩,⟨(R u106 Z2169 106),(R Z6370 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3071,(R Z7092 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4193 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,Z5834,Z1369,Z1369⟩,⟨(R u106 Z2386 106),(R Z6595 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3228 u118 118),Z7220,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4636,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1627,Z6079,Z1627,Z1627⟩,⟨(R u49 Z2595 49),Z6736,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3375,(R Z7422 u85 85),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4891,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6203,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨Z2859,Z6914,Z2859,Z2859⟩,⟨Z3635,(R Z7621 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3868,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1204 u20 20) u22 22),(R (R Z5307 u20 20) u84 84),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2204,(R (R Z6396 u88 88) u118 118),Z2204,Z2204⟩,⟨Z3112,(R Z7116 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z372,(R (R Z4244 u20 20) u84 84),Z372,Z372⟩,⟨Z1427,(R Z5898 u88 88),Z1427,Z1427⟩,⟨Z2454,(R Z6635 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z7246 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4706,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z6103,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨Z2647,(R Z6782 u85 85),Z2647,Z2647⟩,⟨Z3458,(R Z7493 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5072 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2009,(R Z6228 u118 118),Z2009,Z2009⟩,⟨(R (R Z2911 u88 88) u118 118),Z6964,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3680,(R Z7671 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R (R Z7725 u108 108) u118 118),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5214 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z2062 100),Z6290,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u26 Z2978 26),(R Z7039 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z249,Z4002,Z249,Z249⟩,⟨(R u26 Z1294 26),Z5507,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2317,Z6450,Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R Z7174 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4464,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z6003,Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z6679 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),(R Z7292 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z682,(R (R Z4776 u20 20) u84 84),Z682,Z682⟩,⟨(R u100 Z1863 100),Z6148,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2719 49),Z6825,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,(R Z7545 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3771,(R Z7832 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z965 u84 84),(R (R Z5252 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z6343 u85 85) u118 118),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3031 63),(R Z7071 u85 85),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4138,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1310 26),Z5746,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2364,Z6518,Z2364,Z2364⟩,⟨Z3203,(R Z7204 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z496 76),Z4534,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u86 Z1546 86),Z6036,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6708,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3325,(R Z7395 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z719,Z4835,Z719,Z719⟩,⟨(R u102 Z1905 102),(R Z6178 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z6884,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z7573 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1151,(R (R Z5289 u20 20) u84 84),Z1151,Z1151⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6380 u88 88),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3085,Z7096,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4208 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z5855,Z1381,Z1381⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6603,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3237 63),Z7227,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4646,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1631,(R Z6084 u108 108),Z1631,Z1631⟩,⟨(R u49 Z2606 49),(R Z6750 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3392,(R Z7441 u85 85),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z4901,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6211,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨Z2872,(R Z6930 u118 118),Z2872,Z2872⟩,⟨Z3642,Z7631,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3876,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u26 Z1241 26),(R (R Z5311 u20 20) u84 84),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2236 u108 108),(R Z6400 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),Z7125,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z378,(R (R Z4249 u20 20) u84 84),Z378,Z378⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨Z2478,Z6644,Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R Z7263 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4716,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R Z6110 u85 85),Z1765,Z1765⟩,⟨(R Z2669 u20 20),(R Z6794 u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3465,(R Z7498 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),Z5135,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2027,(R Z6236 u85 85),Z2027,Z2027⟩,⟨(R u49 Z2926 49),(R Z6977 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3688,(R Z7679 u108 108),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R Z7687 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z5145,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,Z6248,Z2039,Z2039⟩,⟨(R u113 Z2946 113),Z6989,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1277,Z5443,Z1277,Z1277⟩,⟨Z2248,Z6416,Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R Z7156 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z402 u88 88),Z4364,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1471,Z5964,Z1471,Z1471⟩,⟨Z2504,(R Z6655 u108 108),Z2504,Z2504⟩,⟨(R u63 Z3265 63),(R Z7273 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4732,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6118,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z6804 u88 88) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3496,(R (R Z7507 u88 88) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7731,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5220 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z2070 102),(R Z6300 u85 85),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u106 Z2997 106),(R Z7048 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4028,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u26 Z1299 26),Z5683,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2328,Z6472,Z2328,Z2328⟩,⟨Z3182,(R (R Z7188 u85 85) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z449 65),Z4484,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1513 26),Z6016,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2531 113),(R Z6686 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R Z7313 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z692,(R (R Z4782 u20 20) u84 84),Z692,Z692⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z6156,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨Z2764,Z6832,Z2764,Z2764⟩,⟨Z3551,(R (R Z7555 u88 88) u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,(R Z7851 u118 118),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z5257 u20 20) u84 84),Z1038,Z1038⟩,⟨(R u106 Z2115 106),(R Z6350 u88 88),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3051 127),(R Z7083 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,Z5751,Z1344,Z1344⟩,⟨(R u102 Z2376 102),(R Z6528 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3216,(R (R Z7210 u88 88) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z524 15),Z4544,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6052,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6719,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3352,(R (R Z7404 u85 85) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),Z4855,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1913,Z6184,Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R Z6896 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3616,(R Z7586 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1177 u85 85) u88 88),(R (R Z5300 u20 20) u84 84),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2191,(R Z6389 u88 88),Z2191,Z2191⟩,⟨Z3093,Z7109,Z3093,Z3093⟩⟩,⟨⟨Z354,(R (R Z4230 u20 20) u84 84),Z354,Z354⟩,⟨Z1393,Z5863,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7233 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4685,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1655,Z6092,Z1655,Z1655⟩,⟨(R u113 Z2622 113),(R Z6759 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3417,(R Z7483 u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5062 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,Z6218,Z1990,Z1990⟩,⟨Z2891,(R Z6952 u88 88),Z2891,Z2891⟩,⟨Z3651,(R Z7641 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,Z7709,(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z5180,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6264,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),Z7021,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1286 u90 90),Z5462,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6434,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4440,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1495 u85 85),Z5979,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u49 Z2511 49),Z6664,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7284 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4757,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1798 100),Z6128,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2690 100),Z6817,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3505,(R Z7515 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7796 u118 118),(R u1 Z37 1)⟩,⟨Z936,(R (R Z5239 u20 20) u84 84),Z936,Z936⟩,⟨Z2083,(R Z6324 u85 85),Z2083,Z2083⟩,⟨(R u106 Z3008 106),(R Z7054 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u102 Z282 102),Z4038,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1303 26),Z5701,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2344,Z6484,Z2344,Z2344⟩,⟨Z3194,(R Z7195 u85 85),Z3194,Z3194⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨Z1529,(R Z6023 u118 118),Z1529,Z1529⟩,⟨(R u113 Z2536 113),(R Z6696 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩,⟨⟨Z697,Z4802,Z697,Z697⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6163 u118 118),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6838,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3574,(R (R Z7562 u88 88) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u86 Z1119 86),(R (R Z5264 u20 20) u84 84),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2125,(R Z6358 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z7089 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4176,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1363,Z5828,Z1363,Z1363⟩,⟨(R u102 Z2382 102),(R Z6584 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3225 u118 118),(R Z7214 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4628,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6068,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2576 113),Z6731,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3359,(R (R Z7410 u85 85) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z734 15),Z4881,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1954 102),Z6192,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2850 127),Z6904,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3620,(R Z7610 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R (R Z5304 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2198,(R (R Z6393 u88 88) u118 118),Z2198,Z2198⟩,⟨Z3106,(R Z7113 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z365,(R (R Z4238 u20 20) u84 84),Z365,Z365⟩,⟨Z1401,Z5872,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6628,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),Z7237,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4696,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6099,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6767,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,(R (R Z7488 u85 85) u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5069 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,Z6224,Z2002,Z2002⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6956 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3666,Z7664,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z7720,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5209 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z2059 102),Z6280,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2965,Z7035,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3984 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1291 26),Z5502,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2304,(R Z6442 u118 118),Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R Z7170 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4454,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1500,Z5988,Z1500,Z1500⟩,⟨(R u49 Z2522 49),(R Z6674 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3273 63),(R Z7288 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,(R (R Z4771 u20 20) u84 84),Z671,Z671⟩,⟨(R u100 Z1850 100),Z6143,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2705 49),Z6822,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,(R Z7521 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R Z7824 u108 108),(R u1 Z41 1)⟩,⟨Z960,(R (R Z5245 u20 20) u84 84),Z960,Z960⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6338 u85 85),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z7068 u85 85) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4121 u20 20) u84 84),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1307 26),Z5739,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2351,Z6512,Z2351,Z2351⟩,⟨Z3199,(R Z7201 u85 85),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z486 76),Z4522,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u86 Z1540 86),Z6032,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2541,(R Z6703 u118 118),Z2541,Z2541⟩,⟨Z3321,(R Z7381 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z715,Z4811,Z715,Z715⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2808 63),(R (R Z6876 u108 108) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,(R (R Z7566 u88 88) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R Z5286 u20 20) u84 84),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u106 Z2172 106),(R Z6372 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3079,(R (R Z7093 u88 88) u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4194 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1371,Z5835,Z1371,Z1371⟩,⟨(R u102 Z2388 102),(R Z6596 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3229 u118 118),(R Z7222 u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4638,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1628,Z6080,Z1628,Z1628⟩,⟨(R u49 Z2596 49),Z6737,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3376,(R (R Z7429 u85 85) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z743 79),Z4898,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6204,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2860,Z6916,Z2860,Z2860⟩,⟨Z3637,(R (R Z7625 u108 108) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3873,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5308 u20 20) u84 84),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2212,(R Z6397 u88 88),Z2212,Z2212⟩,⟨Z3115,Z7117,Z3115,Z3115⟩⟩,⟨⟨Z373,(R (R Z4245 u20 20) u84 84),Z373,Z373⟩,⟨(R u76 Z1430 76),Z5902,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2465,Z6639,Z2465,Z2465⟩,⟨(R u127 Z3257 127),Z7247,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6104,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2652,(R Z6786 u85 85),Z2652,Z2652⟩,⟨Z3460,(R Z7494 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),Z5091,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2016,Z6230,Z2016,Z2016⟩,⟨Z2912,(R Z6969 u118 118),Z2912,Z2912⟩,⟨Z3682,Z7672,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7726 u108 108),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5216 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2064,Z6292,Z2064,Z2064⟩,⟨(R u26 Z2983 26),Z7040,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z258,Z4006,Z258,Z258⟩,⟨(R u26 Z1295 26),Z5605,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2318,Z6452,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7175,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4468,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1506 26),Z6007,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2527 113),(R Z6680 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),(R Z7300 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z688,(R (R Z4778 u20 20) u84 84),Z688,Z688⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R Z6150 u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u113 Z2738 113),Z6826,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3539,(R (R Z7547 u88 88) u108 108),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3773,(R (R Z7844 u108 108) u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z966 u84 84),(R (R Z5253 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2109 u33 33),(R (R Z6344 u85 85) u118 118),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3037 63),(R Z7075 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4142,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1311 26),Z5747,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6520,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3209,(R Z7206 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4536,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R Z1549 u90 90),Z6040,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2545 49),(R Z6710 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z7397 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z720,Z4846,Z720,Z720⟩,⟨(R u102 Z1906 102),(R Z6179 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),(R Z6887 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,Z7577,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1153,(R (R Z5290 u20 20) u84 84),Z1153,Z1153⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6382 u88 88) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3086,Z7100,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4209 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,Z5857,Z1388,Z1388⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6611 u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3238 63),Z7229,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4648,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1644,Z6087,Z1644,Z1644⟩,⟨(R u49 Z2608 49),Z6751,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3393,(R Z7443 u85 85),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6212,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨Z2875,(R Z6939 u85 85),Z2875,Z2875⟩,⟨Z3644,(R Z7632 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3878,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u26 Z1242 26),(R (R Z5312 u20 20) u84 84),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2237 u108 108),Z6402,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),(R Z7126 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z379,(R (R Z4250 u20 20) u84 84),Z379,Z379⟩,⟨Z1452,Z5959,Z1452,Z1452⟩,⟨Z2479,(R Z6647 u118 118),Z2479,Z2479⟩,⟨(R u127 Z3261 127),(R Z7267 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4718,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R Z6112 u85 85),Z1783,Z1783⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6795 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3467,(R (R Z7499 u88 88) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z768 15),Z5137,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2028,(R Z6240 u88 88),Z2028,Z2028⟩,⟨(R u49 Z2927 49),Z6979,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3690,(R (R Z7680 u108 108) u118 118),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,Z7701,(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z5146,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2040,Z6250,Z2040,Z2040⟩,⟨(R u113 Z2947 113),(R Z6990 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),Z5451,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6428,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3128 63),Z7157,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4424,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1479,Z5968,Z1479,Z1479⟩,⟨(R Z2505 u108 108),(R Z6656 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3266 63),Z7275,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4751 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6120,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u100 Z2681 100),(R Z6805 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3498,(R Z7509 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7732 u118 118),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5221 u20 20) u84 84),Z917,Z917⟩,⟨(R u102 Z2071 102),(R Z6304 u85 85),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3002,Z7050,Z3002,Z3002⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4030,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1300 26),Z5695,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2339,(R Z6474 u108 108),Z2339,Z2339⟩,⟨Z3185,(R Z7189 u85 85),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z450 65),Z4492,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z6019,Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z6688 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),(R (R Z7315 u88 88) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z694,(R (R Z4783 u20 20) u84 84),Z694,Z694⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R Z6834 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3563,(R (R Z7558 u88 88) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R Z7852 u118 118),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),(R (R Z5260 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2116 106),(R Z6352 u88 88),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3056 127),(R Z7084 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4170,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,Z5823,Z1355,Z1355⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6530,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3219,(R Z7211 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z531 15),Z4548,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6056,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6720,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3353,(R (R (R Z7406 u85 85) u88 88) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),Z4857,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,Z6186,Z1917,Z1917⟩,⟨(R u127 Z2846 127),(R Z6899 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3617,Z7587,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1179 u85 85) u88 88),(R (R Z5301 u20 20) u84 84),(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2192,(R Z6390 u88 88),Z2192,Z2192⟩,⟨Z3094,Z7110,Z3094,Z3094⟩⟩,⟨⟨Z357,(R (R Z4232 u20 20) u84 84),Z357,Z357⟩,⟨Z1394,Z5867,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6620,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7234,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4688,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1656 u88 88),(R Z6094 u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2623 113),Z6760,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,(R (R Z7484 u85 85) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5065 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1998,Z6219,Z1998,Z1998⟩,⟨Z2902,(R Z6953 u88 88),Z2902,Z2902⟩,⟨Z3661,Z7642,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3724,Z7715,(R (R u1 Z18 1) u33 33)⟩,⟨Z811,Z5184,Z811,Z811⟩,⟨(R (R Z2053 u36 36) u38 38),Z6268,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2956 113),(R Z7027 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3978,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,Z5463,Z1287,Z1287⟩,⟨Z2295,Z6436,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z7167,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4446,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1496,Z5980,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z6667 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),(R (R Z7285 u108 108) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4764,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1799 100),Z6135,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2695 u84 84),Z6818,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3506,(R Z7518 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z7812,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R Z5241 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2095,(R (R Z6330 u85 85) u108 108),Z2095,Z2095⟩,⟨(R Z3013 u90 90),Z7056,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4040,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1304 26),Z5704,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2345,(R Z6488 u118 118),Z2345,Z2345⟩,⟨Z3195,(R (R Z7197 u85 85) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u26 Z465 26),Z4504,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u86 Z1534 86),Z6027,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),Z6698,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7338 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z707,Z4807,Z707,Z707⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6164 u118 118),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6861 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3575,(R Z7563 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118),(R (R Z5265 u20 20) u84 84),(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118)⟩,⟨Z2135,(R Z6360 u88 88),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R (R Z7090 u88 88) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4178,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1364,Z5832,Z1364,Z1364⟩,⟨(R u102 Z2383 102),Z6588,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3226,Z7215,Z3226,Z3226⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4630,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z6071,Z1606,Z1606⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6734 u88 88),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3372,(R Z7416 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),Z4882,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1959 102),Z6199,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2852 127),Z6905,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3632,(R Z7616 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z139,Z139⟩,⟨Z1192,(R (R Z5305 u20 20) u84 84),Z1192,Z1192⟩,⟨Z2199,(R (R Z6394 u88 88) u118 118),Z2199,Z2199⟩,⟨Z3108,Z7114,Z3108,Z3108⟩⟩,⟨⟨Z366,(R (R Z4240 u20 20) u84 84),Z366,Z366⟩,⟨(R u26 Z1407 26),Z5886,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6631,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),Z7244,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4698,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6777 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7489 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5070 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2003,(R Z6226 u118 118),Z2003,Z2003⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6957 u88 88) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3668,(R Z7668 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7723 u108 108),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5210 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z2060 102),Z6284,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2966,(R Z7036 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z244 u85 85),Z3992,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u26 Z1292 26),Z5503,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2312,(R Z6444 u118 118),Z2312,Z2312⟩,⟨(R u127 Z3162 127),Z7171,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4456,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1501 26),Z5996,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6675 u108 108),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3274 63),(R Z7290 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z676,(R (R Z4772 u20 20) u84 84),Z676,Z676⟩,⟨(R u100 Z1851 100),Z6144,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2706 49),Z6823,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R (R Z7537 u88 88) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3767,(R (R Z7825 u108 108) u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨Z961,(R (R Z5246 u20 20) u84 84),Z961,Z961⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z6340 u85 85),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3025 63),(R Z7069 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4122 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1308 26),Z5740,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2352,(R Z6514 u108 108),Z2352,Z2352⟩,⟨Z3200,(R Z7202 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4524,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u86 Z1541 86),Z6034,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2542 49),(R Z6704 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,(R (R Z7390 u108 108) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z717,Z4812,Z717,Z717⟩,⟨(R u102 Z1900 102),(R Z6174 u85 85),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2811 63),(R Z6879 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1129,(R (R Z5287 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u106 Z2181 106),(R Z6373 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3080,(R Z7094 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4202 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5836,Z1375,Z1375⟩,⟨(R u102 Z2389 102),Z6599,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3232 63),(R Z7225 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4642,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z6082 u108 108),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R Z6746 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z7431 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z744 79),Z4899,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6207,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z2870,(R Z6918 u88 88),Z2870,Z2870⟩,⟨Z3639,Z7627,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3874,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1235,(R (R Z5309 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2214,(R Z6398 u88 88),Z2214,Z2214⟩,⟨(R Z3118 u108 108),Z7121,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z375,(R (R Z4246 u20 20) u84 84),Z375,Z375⟩,⟨(R u76 Z1439 76),Z5938,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2475,Z6640,Z2475,Z2475⟩,⟨(R u127 Z3258 127),Z7258,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4710,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z6106,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨Z2658,(R (R Z6791 u85 85) u118 118),Z2658,Z2658⟩,⟨Z3462,(R (R Z7496 u88 88) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),Z5094,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2024,Z6231,Z2024,Z2024⟩,⟨(R u49 Z2920 49),Z6970,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R Z7673 u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,Z7727,(R u65 Z27 65)⟩,⟨Z864,(R (R Z5217 u20 20) u84 84),Z864,Z864⟩,⟨(R u102 (R u100 Z2067 100) 102),(R (R Z6294 u85 85) u88 88),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R Z2986 u42 42),Z7041,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z268 u22 22),Z4008,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u26 Z1296 26),Z5607,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z7181,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4470,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1507 26),Z6008,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2528 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),(R (R Z7305 u85 85) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z689,(R (R Z4779 u20 20) u84 84),Z689,Z689⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z6151 u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6827 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R Z7549 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3774,(R (R Z7846 u108 108) u118 118),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z5254 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2110 106),(R Z6347 u85 85),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3045 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨(R u26 Z1314 26),Z5748,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6522,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3210,(R Z7207 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4538,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6044 u85 85),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6711 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7398 u85 85) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z721,Z4851,Z721,Z721⟩,⟨(R u102 Z1907 102),(R Z6180 u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2834 127),Z6889,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3613,Z7581,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z5291 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6383 u88 88) u108 108),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3087,(R Z7105 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4210 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z5858,Z1389,Z1389⟩,⟨(R u102 Z2394 102),(R Z6612 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),Z7230,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4676,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1645,Z6088,Z1645,Z1645⟩,⟨(R u49 Z2609 49),Z6752,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3395,(R Z7471 u85 85),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5058 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z6214 u108 108),Z1977,Z1977⟩,⟨Z2878,(R Z6946 u88 88),Z2878,Z2878⟩,⟨Z3645,Z7636,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3879,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1254,Z5432,Z1254,Z1254⟩,⟨(R Z2238 u108 108),Z6404,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),Z7127,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z392,(R (R Z4252 u20 20) u84 84),Z392,Z392⟩,⟨Z1464,Z5960,Z1464,Z1464⟩,⟨(R Z2501 u108 108),(R Z6648 u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3262 127),Z7269,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4722,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1785,(R Z6114 u88 88),Z1785,Z1785⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6799 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3489,(R Z7500 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5142,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2029,Z6242,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6981,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3691,(R Z7681 u108 108),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29754 ok29754)
