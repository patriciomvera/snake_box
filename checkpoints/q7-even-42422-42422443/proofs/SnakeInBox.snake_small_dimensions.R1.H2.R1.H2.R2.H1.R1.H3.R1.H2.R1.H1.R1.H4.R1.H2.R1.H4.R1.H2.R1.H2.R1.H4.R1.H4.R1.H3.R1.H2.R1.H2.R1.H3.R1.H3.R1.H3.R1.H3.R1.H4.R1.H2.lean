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
private def s24067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 8855256906177794457646) (lf 15637880999) (lf 15637880999)) (node (lf 1522279352254488594) (lf 12818186282) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16577880279) (lf 6936804525309719674918) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206973497100812292) (lf 1080971123422527516) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7852204053) (lf 9298167921729048674362) (lf 7852204053) (lf 7852204053)) (node (lf 14832853149) (lf 1099000916973879352) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606779068) (lf 7674692309255023198258) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537312389) (lf 1135012670153392192) (lf 10537312389) (lf 10537312389)) (node (lf 8389107741) (lf 12818513928) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 828739301008310280) (lf 15638241445) (lf 15638241445)) (lf 3195149)) (node (node (lf 778267) (lf 7600896307069098344464) (lf 778267) (lf 778267)) (node (lf 1486246157188947978) (lf 936830092729516052) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040943791) (lf 7674584206371291693076) (lf 16040943791) (lf 16040943791)) (lf 3227973))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 1540260) (lf 9150449847353957941294) (lf 1540260) (lf 1540260)) (node (lf 1761367) (lf 134153237332010) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 120952453464106) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892722831) (lf 1008901984982138926) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 9298239982621621616704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 122608834936902) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 936849884811231288) (lf 2105535) (lf 2105535))) (node (node (lf 10738647188) (lf 1080981571400237142) (lf 10738647188) (lf 10738647188)) (node (lf 516143) (lf 738667311078342668) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 103358119886856) (lf 16577781959) (lf 16577781959)) (lf 3522845)) (node (node (lf 1564815) (lf 9298122862643030704144) (lf 1564815) (lf 1564815)) (node (lf 120960239353996) (lf 105014366650404) (lf 120960239353996) (lf 120960239353996)) (node (lf 111225898279995991730552880) (lf 7305739396888977145876) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3408207))) (node (node (node (lf 90169886736517) (lf 864770297587589136) (lf 90169886736517) (lf 90169886736517)) (node (lf 62125695688721) (lf 9298167915131978907694) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 120959097602096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 1044932977064558640) (lf 8255135803) (lf 8255135803))) (node (node (lf 82209907429036952849072136) (lf 1008906383028650038) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515703) (lf 9298239994716249522262) (lf 1515703) (lf 1515703)) (node (lf 843877) (lf 1044957723055947856) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 1098981670956761148) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 1117024662070427760) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 945832893937762316) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 101160975794184) (lf 16712016101) (lf 16712016101)) (lf 3244331)) (node (node (lf 1843361) (lf 8264925057125391384604) (lf 1843361) (lf 1843361)) (node (lf 8191291231262545068174) (lf 105014367027236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 801730896981262372) (lf 16846332147) (lf 16846332147)) (lf 3490139))) (node (node (node (lf 145136608681990) (lf 1135014318145765392) (lf 145136608681990) (lf 145136608681990)) (node (lf 1089973376418857106) (lf 8855446061760190873654) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 105015306551346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 108857557303344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013707411) (lf 1080966176089964602) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 105014500835336) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 134153237332056) (lf 1925283) (lf 1925283)) (lf 9482761497348356702400)) (node (node (lf 85837127663780156267462668) (lf 7084333429808762830864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503909063) (lf 1004392886789505044) (lf 15503909063) (lf 15503909063)) (node (lf 137454927306954) (lf 9002677717688710758412) (lf 137454927306954) (lf 137454927306954)) (lf 3522871)) (node (node (lf 1368103) (lf 9150449837458353291292) (lf 1368103) (lf 1368103)) (node (lf 15101206735) (lf 122606686961702) (lf 15101206735) (lf 15101206735)) (node (lf 16980582645) (lf 7674692301558441803812) (lf 16980582645) (lf 16980582645)) (lf 3178857)))) (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 15570616484) (lf 7600896323561772761134) (lf 15570616484) (lf 15570616484)) (node (lf 14430134419) (lf 122607894986794) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7674692302657953431590) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155211) (lf 819750800632234030) (lf 1155211) (lf 1155211)) (node (lf 7852040213) (lf 8855365002464456196160) (lf 7852040213) (lf 7852040213)) (node (lf 16980386013) (lf 990896933999181884) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 9002947954557074407474) (lf 1056887) (lf 1056887))) (node (node (lf 1237139) (lf 1008919577168183374) (lf 1237139) (lf 1237139)) (node (lf 12685107357) (lf 127550328922120) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 828743699054886920) (lf 7986815079) (lf 7986815079)) (lf 3375377)) (node (node (lf 1319067) (lf 9150422809263519252496) (lf 1319067) (lf 1319067)) (node (lf 15772377291) (lf 105013293285396) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 81367082024980) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 8265069182209072152622) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 122607492284464) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 1098976173398310954) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706439) (lf 1116988376039227438) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 8855401038958056620110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 122609103208522) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 990893080339775544) (lf 2056383) (lf 2056383))) (node (node (lf 12349341844) (lf 1008926174237950042) (lf 12349341844) (lf 12349341844)) (node (lf 1564847) (lf 1004393985764278284) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 111055640854536) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 2214830097) (lf 8855446040869469945872) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 801730900001177636) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804368) (lf 8560117993903508357140) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 4764803079) (lf 4764803079)) (node (lf 3959873587) (lf 7084387493895012302902) (lf 3959873587) (lf 3959873587)) (node (lf 189124053770326) (lf 127550328922160) (lf 189124053770326) (lf 189124053770326)) (node (lf 16980598971) (lf 936849882931986480) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155233932) (lf 1116992774085738550) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16711688377) (lf 9150666047623862812768) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 115461539430482) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 1098981670956924988) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 6420169578360718196752) (lf 14698373275) (lf 14698373275)) (node (lf 2654212) (lf 122604942458892) (lf 2654212) (lf 2654212)) (node (lf 16712081641) (lf 1098979471933243400) (lf 16712081641) (lf 16712081641)) (lf 3457327)) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 990882084351082532) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 945846087204601892) (lf 16577880243) (lf 16577880243)) (lf 3318163))) (node (node (node (lf 5033271307) (lf 837759151358033948) (lf 5033271307) (lf 5033271307)) (node (lf 3825623061) (lf 9298239977124063477814) (lf 3825623061) (lf 3825623061)) (node (lf 53332555816989) (lf 1044957721042681906) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 115455969345584) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 927847087293972544) (lf 12013756563) (lf 12013756563)) (node (lf 1126004373065261210) (lf 97862910623752) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1876069) (lf 122610311331932) (lf 1876069) (lf 1876069)) (lf 3227907)) (node (node (lf 121508719730837) (lf 8264925050528321617936) (lf 121508719730837) (lf 121508719730837)) (node (lf 15638077639) (lf 122605478952980) (lf 15638077639) (lf 15638077639)) (node (lf 1639371844329750628) (lf 1098955282677366796) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3506491)) (node (node (lf 10847144912193109418018) (lf 8855401011470265925660) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1843409) (lf 860290894061338662) (lf 1843409) (lf 1843409)) (node (lf 2023543) (lf 9002947946860493013028) (lf 2023543) (lf 2023543)) (lf 3178861)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 32438747488267) (lf 8855274920576303972398) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443482323) (lf 122609505796138) (lf 16443482323) (lf 16443482323)) (node (lf 66528440164409) (lf 91266713583654) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1155205) (lf 864786796906020910) (lf 1155205) (lf 1155205)) (node (lf 11363716799950965997588) (lf 8265123235300205346880) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1810589) (lf 105015977803836) (lf 1810589) (lf 1810589)) (node (lf 1007711) (lf 7305757431078695960632) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 1117005968225271886) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 14966161416) (lf 16980123837) (lf 16980123837)) (node (lf 7986798631) (lf 801730896981164040) (lf 7986798631) (lf 7986798631)) (lf 3522833)) (node (node (lf 1826977) (lf 8043645186436697161744) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 1044916484390510612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 846758097833033748) (lf 70926084186217) (lf 70926084186217)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 734172510832263184) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 8855401021365870575662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 47834326425623) (lf 122608163455024) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315186360) (lf 936852081955274794) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9346855575561) (lf 878304194132918326) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 9298167932724164952142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 111057922941002) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 7453376421863937851452) (lf 1958111) (lf 1958111))) (node (node (lf 3959660571) (lf 1135026965952036954) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 122604942131212) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 134148203610120) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326245)) (node (node (lf 6509830161) (lf 9298239956233342550032) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 1004406082002976804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 9002857866071852417044) (lf 8255348851) (lf 8255348851)) (lf 3277139))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 8043645207327418089526) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398212635) (lf 7248535600) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 1098979471933243440) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 122606552866852) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1099000918718709842) (lf 1925349) (lf 1925349)) (lf 17249050849)) (node (node (lf 51129237069837) (lf 7600761199080276983824) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 1044912086343999500) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 103359999082504) (lf 7449976939) (lf 7449976939)) (lf 3375413)) (node (node (lf 417827) (lf 9297978754052024352796) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 105014367191076) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 7674647265562168016932) (lf 2007157) (lf 2007157)) (lf 3473761))) (node (node (node (lf 10403029131) (lf 927831143905607708) (lf 10403029131) (lf 10403029131)) (node (lf 7852236851) (lf 9298023806540972556346) (lf 7852236851) (lf 7852236851)) (node (lf 1567305453124927516) (lf 860290895269298232) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067245757) (lf 120953527566384) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946329107) (lf 981890282822516800) (lf 1946329107) (lf 1946329107)) (node (lf 35738222026781) (lf 122607894986760) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 127550597431391) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 6863008529720864587792) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1900742) (lf 1004400583371014164) (lf 1900742) (lf 1900742)) (node (lf 1957999) (lf 828739303156154380) (lf 1957999) (lf 1957999)) (lf 3408193)) (node (node (lf 11745419399) (lf 8855446047466539712540) (lf 11745419399) (lf 11745419399)) (node (lf 15101206673) (lf 990896932522786854) (lf 15101206673) (lf 15101206673)) (node (lf 7986896983) (lf 801731996492890150) (lf 7986896983) (lf 7986896983)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 10994736881380117200906) (lf 7896071250339426730030) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16376365266) (lf 127556167467050) (lf 16376365266) (lf 16376365266)) (node (lf 66528305946681) (lf 111055640854570) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 963865988708352046) (lf 3154255887) (lf 3154255887)) (node (lf 30239992635415) (lf 8855446067257749012544) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 108858027212870) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 8560136028093227171896) (lf 2105595) (lf 2105595))) (node (node (lf 14429905047) (lf 981902379597906006) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 860268902083624972) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 1098968476816801800) (lf 15638257863) (lf 15638257863)) (lf 3375389)) (node (node (lf 1826971) (lf 9298023783451228373008) (lf 1826971) (lf 1826971)) (node (lf 14832771213) (lf 1098983322371915796) (lf 14832771213) (lf 14832771213)) (node (lf 62129454063665) (lf 1098959680723877908) (lf 62129454063665) (lf 62129454063665)) (lf 3260747))) (node (node (node (lf 303109) (lf 819744752043212816) (lf 303109) (lf 303109)) (node (lf 130854635823246) (lf 9150566940944269787182) (lf 130854635823246) (lf 130854635823246)) (node (lf 1108007568553951430) (lf 122609505796144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 846774590507466800) (lf 8389615707) (lf 8389615707))) (node (node (lf 44531361882121) (lf 927848737836482614) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023607) (lf 8855446079352376918102) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714698912) (lf 1004418179583852624) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658067577) (lf 8117477222917199183932) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 1117015865977405536) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151800) (lf 1004403881369075724) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621361844068098148) (lf 891813885987192840) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3309863)) (node (node (lf 12953329821) (lf 7084333436405832597532) (lf 12953329821) (lf 12953329821)) (node (lf 114912858267791) (lf 936838888822538276) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986896947) (lf 747687701318516772) (lf 7986896947) (lf 7986896947)) (lf 3277145))) (node (node (node (lf 891803995751956615) (lf 1080971122617221136) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 133603213598867) (lf 8265069186607118663734) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 134155384815664) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 990895278289027120) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570256915) (lf 963877535123947578) (lf 5570256915) (lf 5570256915)) (node (lf 94902964506261946789871642) (lf 81370235961352) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 127558314950744) (lf 1925351) (lf 1925351)) (lf 17249018049)) (node (node (lf 51131384569869) (lf 9150287701274697891856) (lf 51131384569869) (lf 51131384569869)) (node (lf 1468229559387742214) (lf 122604942622732) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 8255266859) (lf 127550328864776) (lf 8255266859) (lf 8255266859)) (lf 3359031)) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 1712335) (lf 1099000915631702052) (lf 1712335) (lf 1712335)) (node (lf 8121131109) (lf 7305739405685070168100) (lf 8121131109) (lf 8121131109)) (lf 3162467))) (node (node (node (lf 909811796654784651) (lf 981891931620196380) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 4094107669) (lf 9150566947541339553850) (lf 4094107669) (lf 4094107669)) (node (lf 1810651) (lf 122607895248952) (lf 1810651) (lf 1810651)) (node (lf 139104664395965) (lf 134148204101680) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537312403) (lf 1080969474624847936) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 111057050353672) (lf 68723570860061) (lf 68723570860061)) (node (lf 958565) (lf 1099005867393450088) (lf 958565) (lf 958565)) (lf 3227913)) (node (node (lf 270359) (lf 8855256889685120040976) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 1004406080929234964) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 936825695555420172) (lf 7449731119) (lf 7449731119)) (lf 3522881)) (node (node (lf 15503515783) (lf 9298239962830412316700) (lf 15503515783) (lf 15503515783)) (node (lf 63227757748243) (lf 105014501408806) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 91265371078694) (lf 16712130803) (lf 16712130803)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 15637880997) (lf 9150404811357684154414) (lf 15637880997) (lf 15637880997)) (node (lf 12470512453668972421138) (lf 14965669930) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16577880247) (lf 7674674288259443916838) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 1116999920441557020) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4093943829) (lf 9150666026733141884986) (lf 4093943829) (lf 4093943829)) (node (lf 1843421) (lf 1004418178241675324) (lf 1843421) (lf 1843421)) (node (lf 1139548161054572732) (lf 9002857882564526833714) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1237015) (lf 1135014321366990912) (lf 1237015) (lf 1237015)) (node (lf 12953559227) (lf 14965997576) (lf 12953559227) (lf 12953559227)) (node (lf 16443547813) (lf 846753699786227720) (lf 16443547813) (lf 16443547813)) (lf 3244301)) (node (node (lf 188431) (lf 7896044212248988041232) (lf 188431) (lf 188431)) (node (lf 14698537163) (lf 1004417076045676564) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 9002749779680795328532) (lf 16040911055) (lf 16040911055)) (lf 3260741))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 1343628) (lf 9298023799943902789678) (lf 1343628) (lf 1343628)) (node (lf 48934106587207) (lf 134148203995178) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 7248150570) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 9298276011418640646208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 1098987168514957382) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 990893079266000952) (lf 2056439) (lf 2056439))) (node (node (lf 101165808402580) (lf 1117010363385823267) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581247) (lf 1004392886252634124) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 97859890708488) (lf 16577781927) (lf 16577781927)) (lf 3359007)) (node (node (lf 1826959) (lf 8265123208911926280208) (lf 1826959) (lf 1826959)) (node (lf 14765605004) (lf 122606552694820) (lf 14765605004) (lf 14765605004)) (node (lf 140753663541480) (lf 7453313349478921994260) (lf 140753663541480) (lf 140753663541480)) (lf 3457359))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 1105927) (lf 1105927)) (node (lf 62126769446929) (lf 9150666020136072118318) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 120952655151152) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599027) (lf 97863783039024) (lf 16980599027) (lf 16980599027))) (node (node (lf 87970662170764) (lf 1008913531129298998) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711622839) (lf 9150593986731289870426) (lf 16711622839) (lf 16711622839)) (node (lf 876645) (lf 114356457824336) (lf 876645) (lf 876645)) (node (lf 8658034785) (lf 8560280145480326545468) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 1135039058432458864) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 1004418175020449804) (lf 1663171) (lf 1663171)) (node (lf 16712016101) (lf 990893079265738760) (lf 16712016101) (lf 16712016101)) (lf 3309867)) (node (node (lf 12953329809) (lf 8855220867485170778140) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297806) (lf 90166329540644) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 828752495148138532) (lf 16443662547) (lf 16443662547)) (lf 3244381))) (node (node (node (lf 145136608681988) (lf 783715955829489692) (lf 145136608681988) (lf 145136608681988)) (node (lf 8929061901273685835922) (lf 9150593966940080570422) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 990896933328093234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 108858899480624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161191059) (lf 1080971125435793466) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 122606686879752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1990851) (lf 134155384815704) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 85837127663781805736230924) (lf 7600842263873569800208) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430036103) (lf 860278798225293332) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 828739301008605196) (lf 68727060930667) (lf 68727060930667)) (lf 3359035)) (node (node (lf 56628540203047) (lf 9298023790048298139676) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948559) (lf 860285396503117862) (lf 16174948559) (lf 16174948559)) (node (lf 16712114405) (lf 8560136017098110894116) (lf 16712114405) (lf 16712114405)) (lf 3211625)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 127555698213028) (lf 7896044228741662457902) (lf 127555698213028) (lf 127555698213028)) (node (lf 16309248211) (lf 105015977410602) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 8560136018197622521894) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537279629) (lf 837765192095219747) (lf 10537279629) (lf 10537279629)) (node (lf 11363464596172407341076) (lf 8043744292016778559552) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 15101304989) (lf 1004423675799896124) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 1044932977333436466) (lf 1056863) (lf 1056863))) (node (node (lf 1237127) (lf 1008919579315667022) (lf 1237127) (lf 1237127)) (node (lf 16980091067) (lf 127558314950664) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 846758097832804360) (lf 7047274567) (lf 7047274567)) (lf 3408145)) (node (node (lf 1319063) (lf 9297996761853464100880) (lf 1319063) (lf 1319063)) (node (lf 14698504331) (lf 990873288258060308) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 828743699055067156) (lf 1974385) (lf 1974385)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 8855364992568851546158) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 105015708942384) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284712) (lf 936849882931986474) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892968591) (lf 1116999921649516590) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 8265123242996786741326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555800657) (lf 990902975072010314) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023663) (lf 9003002001051137835064) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 1008926176385433690) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 105012756037644) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 114354578391048) (lf 66528037642343) (lf 66528037642343)) (lf 3522847)) (node (node (lf 4362346525) (lf 9150593946049359642640) (lf 4362346525) (lf 4362346525)) (node (lf 61028197556295) (lf 1004400584444756004) (lf 61028197556295) (lf 61028197556295)) (node (lf 140753663492304) (lf 828743702544842772) (lf 140753663492304) (lf 140753663492304)) (lf 3244369))) (node (node (node (lf 2617434119) (lf 963859940119330832) (lf 2617434119) (lf 2617434119)) (node (lf 3691405331) (lf 8264979114614571089974) (lf 3691405331) (lf 3691405331)) (node (lf 189124053827673) (lf 127558314950704) (lf 189124053827673) (lf 189124053827673)) (node (lf 16846315739) (lf 101160975794224) (lf 16846315739) (lf 16846315739))) (node (node (lf 114359947894924) (lf 1116999922186387510) (lf 114359947894924) (lf 114359947894924)) (node (lf 16711688377) (lf 9298240000213807661152) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 122609640079442) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 990900775847395398) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 6715317483540607893520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 21744091140) (lf 990868890211549196) (lf 21744091140) (lf 21744091140)) (node (lf 1974505) (lf 891816085010481160) (lf 1974505) (lf 1974505)) (lf 3506479)) (node (node (lf 303139) (lf 8043600157037493141532) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 1004423674189283364) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 90165859450916) (lf 16846315699) (lf 16846315699)) (lf 3375457))) (node (node (node (lf 2885902347) (lf 878304192388087836) (lf 2885902347) (lf 2885902347)) (node (lf 7852204083) (lf 9298276005921082507318) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 105015306715186) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 7248478256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161240211) (lf 927848738507571264) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 122607492284424) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 1098999268176199772) (lf 7315726437) (lf 7315726437)) (lf 3252619)) (node (node (lf 121508719730829) (lf 8855220860888101011472) (lf 121508719730829) (lf 121508719730829)) (node (lf 15570960582) (lf 105013292957716) (lf 15570960582) (lf 15570960582)) (node (lf 1639378441600868458) (lf 6789203536828359393292) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3522875)) (node (node (lf 10847144907794593103878) (lf 9298122869240100470812) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974481) (lf 1004406082137194534) (lf 1974481) (lf 1974481)) (node (lf 8121147507) (lf 1044925280483475492) (lf 8121147507) (lf 8121147507)) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 9150422825756193669166) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832787605) (lf 12818513962) (lf 14832787605) (lf 14832787605)) (node (lf 70926621122649) (lf 97859890708522) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1286285) (lf 878307492130979886) (lf 1286285) (lf 1286285)) (node (lf 1499191) (lf 8855419045659984740416) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 122608163848252) (lf 16980353181) (lf 16980353181)) (node (lf 1007679) (lf 7748479288848530505784) (lf 1007679) (lf 1007679))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 134153237331976) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 828752495148040200) (lf 6912794663) (lf 6912794663)) (lf 3178773)) (node (node (lf 1269911) (lf 8265006115321614434320) (lf 1269911) (lf 1269911)) (node (lf 14832771275) (lf 1044957719029415956) (lf 14832771275) (lf 14832771275)) (node (lf 62129722695761) (lf 990873288056373268) (lf 62129722695761) (lf 62129722695761)) (lf 3162443))) (node (node (node (lf 106501) (lf 878287698908119056) (lf 106501) (lf 106501)) (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426781003799) (lf 122608834625584) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180968632) (lf 1044938474622779434) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 44533509398543) (lf 864791194952532022) (lf 44533509398543) (lf 44533509398543)) (node (lf 1515577) (lf 9150666037728258162766) (lf 1515577) (lf 1515577)) (node (lf 106390194929471083827036192) (lf 122609103372362) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 8117459208518689669180) (lf 1958079) (lf 1958079))) (node (node (lf 6107144219) (lf 1080987066810892384) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288176160) (lf 860285394758287372) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621357445551800420) (lf 846774590507466760) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162407)) (node (node (lf 6510092321) (lf 9298275985030361579536) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 891802892548751396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679251) (lf 9002947938064399990804) (lf 7852679251) (lf 7852679251)) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 8265006136212335362102) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033349713947) (lf 14966161456) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 909830483788398640) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570207763) (lf 878307492936286266) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 12818571312) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 120959097602136) (lf 1990885) (lf 1990885)) (lf 17249050817)) (node (node (lf 33537050976269) (lf 8043483056850111528976) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 1044957718492545036) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255283307) (lf 1044938474622779400) (lf 8255283307) (lf 8255283307)) (lf 3391797)) (node (node (lf 1351843) (lf 7084387479601361141788) (lf 1351843) (lf 1351843)) (node (lf 1513271053890756686) (lf 90167202013220) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121131123) (lf 801730899531415588) (lf 8121131123) (lf 8121131123)) (lf 3490145))) (node (node (node (lf 13624254603) (lf 927848736091652124) (lf 13624254603) (lf 13624254603)) (node (lf 3422855189) (lf 8265069188806141919290) (lf 3422855189) (lf 3422855189)) (node (lf 1567320846287716380) (lf 1004406083345154104) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067049149) (lf 1098999263142838320) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946329093) (lf 981891934036115520) (lf 1946329093) (lf 1946329093)) (node (lf 68723839311931) (lf 105015977410568) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 127558314983528) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 7084369458605781860368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1900752) (lf 860288693830090772) (lf 1900752) (lf 1900752)) (node (lf 7584211047) (lf 7305757406889440149516) (lf 7584211047) (lf 7584211047)) (lf 3440961)) (node (node (lf 15503581351) (lf 9150593952646429409308) (lf 15503581351) (lf 15503581351)) (node (lf 16175079633) (lf 1004423674323501094) (lf 16175079633) (lf 16175079633)) (node (lf 7986896951) (lf 846767993437683750) (lf 7986896951) (lf 7986896951)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8043645202929371578414) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14765670548) (lf 127558314950698) (lf 14765670548) (lf 14765670548)) (node (lf 66527500640313) (lf 114354578391082) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5301739535) (lf 963877534318641198) (lf 5301739535) (lf 5301739535)) (node (lf 65424633258023) (lf 9150593972437638709312) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 122608834773062) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 846777892263657528) (lf 2105591) (lf 2105591))) (node (node (lf 12416376981) (lf 1008923975214694486) (lf 12416376981) (lf 12416376981)) (node (lf 532543) (lf 666609717040283660) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 828753594659684360) (lf 15638257831) (lf 15638257831)) (lf 3391773)) (node (node (lf 1237135) (lf 9150512881256066826256) (lf 1237135) (lf 1237135)) (node (lf 14765654218) (lf 1099000914557960212) (lf 14765654218) (lf 14765654218)) (node (lf 111225898279995991999184976) (lf 7674647256766074994708) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3293515))) (node (node (node (lf 10000375941) (lf 878301992559493136) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 9298140893534214635566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 122609640030256) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 936846584397054000) (lf 8389615675) (lf 8389615675))) (node (node (lf 44533509398541) (lf 963870386754863158) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120705081) (lf 9150593984532266614870) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 114355585351760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 8560199080687033729084) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 1135030262339436640) (lf 10537361547) (lf 10537361547)) (node (lf 9445602264933595545760) (lf 1004411577950584844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 909828284765110280) (lf 16712016103) (lf 16712016103)) (lf 3326247)) (node (node (lf 15100813469) (lf 7600842270470639566876) (lf 15100813469) (lf 15100813469)) (node (lf 131405532717255) (lf 1004417077119418404) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7305658340891777351716) (lf 7718199347) (lf 7718199347)) (lf 3342681))) (node (node (node (lf 1188959098322862084) (lf 1116982327450206224) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837769598262853778) (lf 8265105215404137693238) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 860288695843356722) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 1044938474622779440) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5570453523) (lf 981891933633462330) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 105014366601224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 12818677848) (lf 1990887) (lf 1990887)) (lf 17248952545)) (node (node (lf 85835946946058649289785356) (lf 9297861653864642740240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14430101703) (lf 1098983321835044876) (lf 14430101703) (lf 14430101703)) (node (lf 7181262891) (lf 7248478216) (lf 7181262891) (lf 7181262891)) (lf 3408183)) (node (node (lf 1315106069256880132) (lf 7896071240443822080028) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15101206735) (lf 105014500868134) (lf 15101206735) (lf 15101206735)) (node (lf 13724936103172250681444) (lf 7674674287159932289060) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3195235))) (node (node (node (lf 1155085) (lf 1008895937198424092) (lf 1155085) (lf 1155085)) (node (lf 7852236857) (lf 9298140900131284402234) (lf 7852236857) (lf 7852236857)) (node (lf 16980353243) (lf 105015709368376) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 6936804531906789441586) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537312389) (lf 1080971125838446656) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 114355585286152) (lf 4362575901) (lf 4362575901)) (node (lf 7852564517) (lf 134153237332076) (lf 7852564517) (lf 7852564517)) (lf 3293449)) (node (node (lf 778273) (lf 9150404794865009737744) (lf 778273) (lf 778273)) (node (lf 1486246157188972619) (lf 891794096455729172) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194319) (lf 738671705970737172) (lf 16175194319) (lf 16175194319)) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 9298275991627431346204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1522279352254513235) (lf 122606687453222) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16712130791) (lf 91266713255974) (lf 16712130791) (lf 16712130791)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 12349391012) (lf 9297978763947629002798) (lf 12349391012) (lf 12349391012)) (node (lf 14698602707) (lf 105015306240042) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 9002839861568947552294) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 1134996726765027356) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7852236837) (lf 9298239979323086733370) (lf 7852236837) (lf 7852236837)) (node (lf 16980386013) (lf 105015977639996) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609204125884) (lf 8117459203021131530290) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3691175955) (lf 963883583041880142) (lf 3691175955) (lf 3691175955)) (node (lf 106115557187741) (lf 120952655151112) (lf 106115557187741) (lf 106115557187741)) (node (lf 134155989721252) (lf 738671705165299720) (lf 134155989721252) (lf 134155989721252)) (lf 3293453)) (node (node (lf 778263) (lf 8264979093723850162192) (lf 778263) (lf 778263)) (node (lf 15772278987) (lf 945837291984273428) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 747678905225494548) (lf 16040911023) (lf 16040911023)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1540236) (lf 7896134300734210031662) (lf 1540236) (lf 1540236)) (node (lf 65426915254355) (lf 134155384815658) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 134148203610154) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 8043744299713359953998) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 936859779543466058) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 1044936275599753272) (lf 2056431) (lf 2056431))) (node (node (lf 12349259924) (lf 1117010368419266646) (lf 12349259924) (lf 12349259924)) (node (lf 1564859) (lf 860278797688422412) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 101158828245000) (lf 15503777959) (lf 15503777959)) (lf 3408159)) (node (node (lf 8191210140627507527822) (lf 8855419019271705673744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14765654156) (lf 105014366699556) (lf 14765654156) (lf 14765654156)) (node (lf 132507124957392) (lf 7674674278363839266836) (lf 132507124957392) (lf 132507124957392)) (lf 3490127))) (node (node (node (lf 1543577607) (lf 878307490117713936) (lf 1543577607) (lf 1543577607)) (node (lf 1369155862660497424) (lf 9298239972726016966702) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1549304248956297302) (lf 122610311200816) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599019) (lf 1098976173398310960) (lf 16980599019) (lf 16980599019))) (node (node (lf 936836693155233932) (lf 1080963977066709046) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 122609506025552) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 1044938474891575356) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 1135039060579942512) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 105012756414476) (lf 1728707) (lf 1728707)) (node (lf 1908965) (lf 1044936275599491080) (lf 1908965) (lf 1908965)) (lf 3326251)) (node (node (lf 15100813457) (lf 9150368772665060474908) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125265038) (lf 122606553071652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 891802890870849572) (lf 16443662515) (lf 16443662515)) (lf 3277149))) (node (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 4094107699) (lf 9298167919530025418806) (lf 4094107699) (lf 4094107699)) (node (lf 1810525) (lf 1004423675128807474) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 1044949469739221040) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 1116999922454822970) (lf 12013723795) (lf 12013723795)) (node (lf 1126004373065261234) (lf 12818186248) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1990819) (lf 1044957723861254236) (lf 1990819) (lf 1990819)) (lf 3187075)) (node (node (lf 103914386137229) (lf 7895990169053459496976) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503777927) (lf 1004393986301149204) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930661) (lf 76971719917580) (lf 68727060930661) (lf 68727060930661)) (lf 3391803)) (node (node (lf 56628003266567) (lf 8265069172313467502620) (lf 56628003266567) (lf 56628003266567)) (node (lf 14027448465) (lf 860288695038050342) (lf 14027448465) (lf 14027448465)) (node (lf 16980549861) (lf 9002857874867945439268) (lf 16980549861) (lf 16980549861)) (lf 3309929)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 15570763942) (lf 8043618181331607306286) (lf 15570763942) (lf 15570763942)) (node (lf 133605361377491) (lf 122608163455018) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 846767996659007526) (lf 2039929) (lf 2039929))) (node (node (lf 1187981) (lf 837765199141748782) (lf 1187981) (lf 1187981)) (node (lf 11363716799950966112292) (lf 8265105220901695832128) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 139103322218653) (lf 1044940129527726140) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 9003056040948131495986) (lf 1007735) (lf 1007735))) (node (node (lf 1499287) (lf 1080977171206242382) (lf 1499287) (lf 1499287)) (node (lf 139100906021021) (lf 12818677768) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 1098959680723648520) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 1319055) (lf 7600923328666862616592) (lf 1319055) (lf 1319055)) (node (lf 15772246155) (lf 1004423673115541524) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 1098959680723828756) (lf 62129856946281) (lf 62129856946281)) (lf 3227975))) (node (node (node (lf 73733) (lf 3506559) (lf 73733) (lf 73733)) (node (lf 61026049810471) (lf 9150512897748741242926) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426915254295) (lf 122607894986800) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315284664) (lf 101160975794218) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7600842263877932630150) (lf 1135002774548742190) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 8855446074954330406990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095537232) (lf 1044946171204460618) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 1044936275868319800) (lf 2023647) (lf 2023647))) (node (node (lf 1946378259) (lf 1080983768276009050) (lf 1946378259) (lf 1946378259)) (node (lf 35738222010417) (lf 122604942082060) (lf 35738222010417) (lf 35738222010417)) (node (lf 66528037642341) (lf 5905973256) (lf 66528037642341) (lf 66528037642341)) (lf 3195173)) (node (node (lf 6509830173) (lf 9298167898639304491024) (lf 6509830173) (lf 6509830173)) (node (lf 43435743043599) (lf 1004403882979688484) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 8560136008302017871892) (lf 1990771) (lf 1990771)) (lf 3162451))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 4765048839) (lf 4765048839)) (node (lf 3959840787) (lf 8855274924974350483510) (lf 3959840787) (lf 3959840787)) (node (lf 51133398278219) (lf 7248273456) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 990893079265738800) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 9298276029010826690656) (lf 2039993) (lf 2039993)) (node (lf 13060808272824844976162) (lf 1044957723190165586) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 17249050873) (lf 114356457766992) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 6862891436130552741904) (lf 1286173) (lf 1286173)) (node (lf 21744091140) (lf 1004423672578670604) (lf 21744091140) (lf 21744091140)) (node (lf 2040041) (lf 936852081955274760) (lf 2040041) (lf 2040041)) (lf 3522863)) (node (node (lf 319523) (lf 8264961085922410414108) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 1044925280483532836) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 90167201628196) (lf 16309182643) (lf 16309182643)) (lf 3408225))) (node (node (node (lf 5033517067) (lf 864780749122306076) (lf 5033517067) (lf 5033517067)) (node (lf 4094058533) (lf 8265006138411358617658) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057693) (lf 122607492759602) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 134148203937840) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 963875884313002048) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 101159298072584) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 1099000919389798492) (lf 7852597349) (lf 7852597349)) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 9150368766067990708240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1704134) (lf 122605479002132) (lf 1704134) (lf 1704134)) (node (lf 1639378441399517284) (lf 9002812825677532119052) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3350935)) (node (node (lf 10847144912192639614982) (lf 8855419025868775440412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712273) (lf 909832139229970470) (lf 1712273) (lf 1712273)) (node (lf 8121147479) (lf 90167201955876) (lf 8121147479) (lf 8121147479)) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 10994736881380318601250) (lf 9297996778346138517550) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443400341) (lf 14965997610) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077785) (lf 101158828245034) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1171471) (lf 927837191689322542) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9150566950839874437184) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353181) (lf 1098983325056270396) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 846777890921480248) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 12282159239) (lf 12282159239)) (node (lf 16980091037) (lf 134148203995144) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 846766893925957640) (lf 16040927463) (lf 16040927463)) (lf 3277077)) (node (node (lf 1269903) (lf 8855301925681393827856) (lf 1269903) (lf 1269903)) (node (lf 14027415693) (lf 105013293449236) (lf 14027415693) (lf 14027415693)) (node (lf 62129722695729) (lf 1044916484390125588) (lf 62129722695729) (lf 62129722695729)) (lf 3195211))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 2483200005) (lf 2483200005)) (node (lf 104465350049934) (lf 8265123225404600696878) (lf 104465350049934) (lf 104465350049934)) (node (lf 103367511432038939215052822) (lf 111063492804656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 1098981670956531754) (lf 2056315) (lf 2056315))) (node (node (lf 18143082815497) (lf 878307492667850806) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362543159) (lf 9298239990318203011150) (lf 4362543159) (lf 4362543159)) (node (lf 123709890896033) (lf 1099000918181838922) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445859000902036996286) (lf 891816087560699964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644179) (lf 1080987068958376032) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268019740704) (lf 1004400582834143244) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598311524) (lf 1098976173398310920) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3211559)) (node (node (lf 1319069) (lf 6715398554930970476572) (lf 1319069) (lf 1319069)) (node (lf 114912858300615) (lf 1004411579561197604) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679219) (lf 9003001981259928535060) (lf 7852679219) (lf 7852679219)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 1008913528579162128) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 8855301946572114755638) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 134153237332016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 936852081955274800) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3422740499) (lf 927843788759089210) (lf 3422740499) (lf 3422740499)) (node (lf 67623924949035) (lf 105012755791880) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 122610311200856) (lf 1876163) (lf 1876163)) (lf 17249018097)) (node (node (lf 51129237020685) (lf 8264843985735028801552) (lf 51129237020685) (lf 51129237020685)) (node (lf 1468229559387799623) (lf 105012756578316) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7315742795) (lf 103361341259784) (lf 7315742795) (lf 7315742795)) (lf 3424565)) (node (node (lf 1368227) (lf 8264979100320919928860) (lf 1368227) (lf 1368227)) (node (lf 1513262256791076880) (lf 122606553235492) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727597867109) (lf 9002812838871671652388) (lf 68727597867109) (lf 68727597867109)) (lf 3514795))) (node (node (node (lf 13624270987) (lf 963877533110681628) (lf 13624270987) (lf 13624270987)) (node (lf 7852154917) (lf 8855401027962940342330) (lf 7852154917) (lf 7852154917)) (node (lf 15101305051) (lf 1004418177973239864) (lf 15101305051) (lf 15101305051)) (node (lf 141304224719037) (lf 127550597431344) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1243008891726479364) (lf 1008911880586788928) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4094124061) (lf 122608163454984) (lf 4094124061) (lf 4094124061)) (node (lf 893029) (lf 1099005865245966440) (lf 893029) (lf 893029)) (lf 3178761)) (node (node (lf 8117414157133615890572) (lf 7896026197850478526480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 1004403881905946644) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 7748479264659274694668) (lf 7584211023) (lf 7584211023)) (lf 3473729)) (node (node (lf 12282290311) (lf 9298167905236374257692) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 1044940128051331110) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 891803990382477350) (lf 7986798647) (lf 7986798647)) (lf 3375473)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 12684927117) (lf 8265006131814288850990) (lf 12684927117) (lf 12684927117)) (node (lf 16376283284) (lf 12818677802) (lf 16376283284) (lf 16376283284)) (node (lf 113643749955258445950943320) (lf 115454224236586) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5301985295) (lf 981880387217866798) (lf 5301985295) (lf 5301985295)) (node (lf 65424633159703) (lf 9298167925027583557696) (lf 65424633159703) (lf 65424633159703)) (node (lf 778327) (lf 1004423676470984774) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 9002857885863061717048) (lf 2105583) (lf 2105583))) (node (node (lf 12416458901) (lf 1008923977362178134) (lf 12416458901) (lf 12416458901)) (node (lf 516155) (lf 1004384090159480844) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 846767993437601800) (lf 16040911047) (lf 16040911047)) (lf 3473693)) (node (node (lf 1564823) (lf 9298086833846011674640) (lf 1564823) (lf 1564823)) (node (lf 120960239353996) (lf 860278799299035172) (lf 120960239353996) (lf 120960239353996)) (node (lf 111225898279995991999184944) (lf 9002812830075578630164) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 837759150552727568) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622097) (lf 8855446057362144362542) (lf 35737416622097) (lf 35737416622097)) (node (lf 1108007568553951382) (lf 12818513968) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332443) (lf 945853783786012720) (lf 8255332443) (lf 8255332443))) (node (node (lf 44533509398537) (lf 963877534855512118) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526455) (lf 9298167937122211463254) (lf 12953526455) (lf 12953526455)) (node (lf 9445746397716005126304) (lf 990906273606893648) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067553) (lf 8560226102284798001212) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 1135030264486920288) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231151776) (lf 909804096918732812) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016103) (lf 936849882931986440) (lf 16712016103) (lf 16712016103)) (lf 3162411)) (node (node (lf 1319057) (lf 7895990175650529263644) (lf 1319057) (lf 1319057)) (node (lf 113813078204559) (lf 945846088077295652) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395719213236274) (lf 9002758795676143108132) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3359067))) (node (node (node (lf 1188959098322862084) (lf 1116999919636250640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1089973376620322978) (lf 8855401025763917086774) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 860290894866645042) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889492573) (lf 103361341259824) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10134659219) (lf 1008908582051905594) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 90166329114632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 7248535640) (lf 1892515) (lf 1892515)) (lf 17248952513)) (node (node (lf 85837127663781805736280084) (lf 6715398548333900709904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503843527) (lf 1099000914021089292) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 666609713886167052) (lf 16040943819) (lf 16040943819)) (lf 3424567)) (node (node (lf 1351813) (lf 8265006121918684200988) (lf 1351813) (lf 1351813)) (node (lf 16174948559) (lf 122606686912550) (lf 16174948559) (lf 16174948559)) (node (lf 16712114419) (lf 828752497295687716) (lf 16712114419) (lf 16712114419)) (lf 3309923))) (node (node (node (lf 15944059559947) (lf 1008913529384468508) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825508373) (lf 8855446063959214129210) (lf 3825508373) (lf 3825508373)) (node (lf 14832853149) (lf 122607895412792) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975676) (lf 828760195219259442) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286293) (lf 1116998271643877440) (lf 1286293) (lf 1286293)) (node (lf 8389140541) (lf 115455096930312) (lf 8389140541) (lf 8389140541)) (node (lf 827429) (lf 134148204101727) (lf 827429) (lf 827429)) (lf 3326217)) (node (node (lf 221207) (lf 9297978747454954586128) (lf 221207) (lf 221207)) (node (lf 1486237360290619402) (lf 1004411578487455764) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175194287) (lf 6789140490831622602772) (lf 16175194287) (lf 16175194287)) (lf 3178821)) (node (node (lf 12416508069) (lf 7084369475098456277038) (lf 12416508069) (lf 12416508069)) (node (lf 1522266157846519826) (lf 1098983323579875366) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712130775) (lf 1098969576328527910) (lf 16712130775) (lf 16712130775)) (lf 3506545))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 127555698213028) (lf 7084387489496965791790) (lf 127555698213028) (lf 127555698213028)) (node (lf 16309215443) (lf 105015708942378) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 7305757421183091310630) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 1135014318951071772) (lf 10537246859) (lf 10537246859)) (node (lf 7852236821) (lf 8265069192104676802624) (lf 7852236821) (lf 7852236821)) (node (lf 15101304989) (lf 122608163684412) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 8117477217419641045042) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 981897979403911246) (lf 5838921751) (lf 5838921751)) (node (lf 139101174472891) (lf 122610311200776) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449944167) (lf 801722100888010760) (lf 7449944167) (lf 7449944167)) (lf 3326221)) (node (node (lf 86441664369572614215221262) (lf 8855274904083629555728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 1004418175557320724) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 6936723450620822208532) (lf 16040714415) (lf 16040714415)) (lf 3342661))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 12617810060) (lf 8043708253324154880046) (lf 12617810060) (lf 12617810060)) (node (lf 48934106587159) (lf 105015306240048) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 936846584397053994) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8265105228598277226574) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 111057050468426) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 101162318233656) (lf 2056415) (lf 2056415))) (node (node (lf 12349341846) (lf 1135024766928781398) (lf 12349341846) (lf 12349341846)) (node (lf 1564855) (lf 747674510333100044) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 103358119936008) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695)) (node (node (lf 1318945) (lf 9298140877041540218896) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 122606552743972) (lf 1695823) (lf 1695823)) (node (lf 140753663541456) (lf 8117396136133673811988) (lf 140753663541456) (lf 140753663541456)) (lf 3539279))) (node (node (node (lf 2617319431) (lf 927831143100301328) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 9298276001523035996206) (lf 1466419) (lf 1466419)) (node (lf 189122443157590) (lf 127556167467056) (lf 189122443157590) (lf 189122443157590)) (node (lf 16980599003) (lf 846777889042399280) (lf 16980599003) (lf 16980599003))) (node (node (lf 114358941237388) (lf 1080971125167358006) (lf 114358941237388) (lf 114358941237388)) (node (lf 1581241) (lf 9298276025712291807322) (lf 1581241) (lf 1581241)) (node (lf 876647) (lf 1098992666073096272) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 9003056046445689634876) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 2654308) (lf 76972190007308) (lf 2654308) (lf 2654308)) (node (lf 16712081641) (lf 101162317971464) (lf 16712081641) (lf 16712081641)) (lf 3359023)) (node (node (lf 15101075617) (lf 9297942725255005323292) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092016033906830) (lf 990896932388569124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 936838887815643172) (lf 16577880275) (lf 16577880275)) (lf 3342685))) (node (node (node (lf 2885787659) (lf 878301993364799516) (lf 2885787659) (lf 2885787659)) (node (lf 3825623077) (lf 9150666024534118629430) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057755) (lf 1044940128856637490) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 114356457701424) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161207443) (lf 1135014320964337722) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 105015306240008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 120953527591004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 121506572181645) (lf 8043564121643404345360) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 105013292908564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 76973062094860) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440955)) (node (node (lf 10846928735012479320070) (lf 8855364982673246896156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 132506252353743) (lf 1004403883113906214) (lf 132506252353743) (lf 132506252353743)) (node (lf 1135043461982863588) (lf 936838888352776228) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3342697)))) (node (node (node (node (lf 9518673074317735018500) (lf 3506553) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15570763940) (lf 8264979110216524578862) (lf 15570763940) (lf 15570763940)) (node (lf 8929206034056095482002) (lf 122608834625578) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440295513) (lf 9002857875967457067046) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537246853) (lf 864786790262095907) (lf 10537246853) (lf 10537246853)) (node (lf 11363716799950966112276) (lf 8855401031261475225664) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2072797) (lf 1044957721713770556) (lf 2072797) (lf 2072797)) (node (lf 1007727) (lf 1098976173398786098) (lf 1007727) (lf 1007727))) (node (node (lf 1761431) (lf 1080977173353726030) (lf 1761431) (lf 1761431)) (node (lf 12953559197) (lf 7248535560) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 90163174998024) (lf 7986798663) (lf 7986798663)) (lf 3490065)) (node (node (lf 1564833) (lf 7896071233846752313360) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 1044940126843371540) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946225) (lf 828743699055116308) (lf 62129856946225) (lf 62129856946225)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 9298086850338686091310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426781003847) (lf 105015977410608) (lf 65426781003847) (lf 65426781003847)) (node (lf 1121531563521933496) (lf 1098979471933243434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187857) (lf 1135014320159031342) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9150593980134220103758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 1044957722653294666) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 1098979471933669432) (lf 2023615) (lf 2023615))) (node (node (lf 1946378251) (lf 1117012567442522202) (lf 1946378251) (lf 1946378251)) (node (lf 96718788228421268288241712) (lf 105012756086796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605860044900) (lf 7248150536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309861)) (node (node (lf 4362346513) (lf 9150666003643397701648) (lf 4362346513) (lf 4362346513)) (node (lf 100948774286038799349235726) (lf 860290893927120932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986913395) (lf 846758101054357524) (lf 7986913395) (lf 7986913395)) (lf 3227987))) (node (node (node (lf 11208351879) (lf 981874338628845584) (lf 11208351879) (lf 11208351879)) (node (lf 7718002739) (lf 7896071254737473241142) (lf 7718002739) (lf 7718002739)) (node (lf 67626206978123) (lf 12818677808) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 101162317971504) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 122609640243282) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1099005860212736104) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 7084252365015470014480) (lf 15944730714125) (lf 15944730714125)) (node (lf 21744091140) (lf 1044940126306500620) (lf 21744091140) (lf 21744091140)) (node (lf 1925227) (lf 945859281344233480) (lf 1925227) (lf 1925227)) (lf 3244337)) (node (node (lf 352291) (lf 8855256896282189807644) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 1044957720103157796) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 1098968476816900132) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3440993))) (node (node (node (lf 9597722763) (lf 878307490923020316) (lf 9597722763) (lf 9597722763)) (node (lf 4094058517) (lf 8855301948771138011194) (lf 4094058517) (lf 4094058517)) (node (lf 1567320846489067610) (lf 1099000916571226162) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792886373586534460) (lf 1044956066809086000) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1220629) (lf 963877535526600768) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 105015708942344) (lf 4362575931) (lf 4362575931)) (node (lf 860261) (lf 127556167499880) (lf 860261) (lf 860261)) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 9297942718657935556624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15570960582) (lf 860285395295158292) (lf 15570960582) (lf 15570960582)) (node (lf 1639378441600868452) (lf 7674674273965792755724) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375425)) (node (node (lf 12282355879) (lf 9150566931048665137180) (lf 12282355879) (lf 12282355879)) (node (lf 16175079633) (lf 122606687289382) (lf 16175079633) (lf 16175079633)) (node (lf 8121147447) (lf 1098968476817391652) (lf 8121147447) (lf 8121147447)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 10994736874783047434250) (lf 7600923345159537033262) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443482261) (lf 122610311200810) (lf 16443482261) (lf 16443482261)) (node (lf 66528306077753) (lf 103358119936042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973579) (lf 927848737299611694) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796951) (lf 9298140903429819285568) (lf 31339772796951) (lf 31339772796951)) (node (lf 1826911) (lf 1099000917242314812) (lf 1826911) (lf 1826911)) (node (lf 115457138689183988937637950) (lf 8117414170323392626744) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 1135012671898730652) (lf 134155384815624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577798375) (lf 90165859352584) (lf 16577798375) (lf 16577798375)) (lf 3326229)) (node (node (lf 1564827) (lf 9150449830861283524624) (lf 1564827) (lf 1564827)) (node (lf 14832722061) (lf 122605479493652) (lf 14832722061) (lf 14832722061)) (node (lf 62129722499121) (lf 81371108605972) (lf 62129722499121) (lf 62129722499121)) (lf 3244363))) (node (node (node (lf 172037) (lf 878297594512916496) (lf 172037) (lf 172037)) (node (lf 130854635823270) (lf 8855419035764380090414) (lf 130854635823270) (lf 130854635823270)) (node (lf 135804116164807) (lf 122609103093808) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 828760191729549360) (lf 8389615731) (lf 8389615731))) (node (node (lf 26939175837705) (lf 927841589735833654) (lf 26939175837705) (lf 26939175837705)) (node (lf 8120639543) (lf 8265123247394833252438) (lf 8120639543) (lf 8120639543)) (node (lf 1153045214564942032) (lf 945870277333106768) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105473) (lf 7748542341442337062972) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 1117015863829921888) (lf 6107389979) (lf 6107389979)) (node (lf 869299194305118368) (lf 860288693293219852) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1621361844068098150) (lf 846777889042399240) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3227943)) (node (node (lf 10805813393) (lf 6862972507520915324956) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967751) (lf 909817291058266148) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986896979) (lf 1098959680724369428) (lf 7986896979) (lf 7986896979)) (lf 3211609))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 13356032135) (lf 13356032135)) (node (lf 133602945163411) (lf 9298023804341949300790) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 134148203995184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 945859281344233520) (lf 2072701) (lf 2072701))) (node (node (lf 5570224147) (lf 927848738104918074) (lf 5570224147) (lf 5570224147)) (node (lf 67623924883483) (lf 76972189384712) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876131) (lf 127556167467096) (lf 1876131) (lf 1876131)) (lf 17249018081)) (node (node (lf 51131384569877) (lf 8855139796094808195088) (lf 51131384569877) (lf 51131384569877)) (node (lf 1468220762757849094) (lf 76973062479884) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7315742763) (lf 1098981670956531720) (lf 7315742763) (lf 7315742763)) (lf 3506485)) (node (node (lf 1466531) (lf 8855274910680699322396) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099088) (lf 1098983323445657636) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8389599349) (lf 6936804524210208047140) (lf 8389599349) (lf 8389599349)) (lf 3539297))) (node (node (node (lf 13624369291) (lf 981874339434151964) (lf 13624369291) (lf 13624369291)) (node (lf 7852154901) (lf 8265123232001670463546) (lf 7852154901) (lf 7852154901)) (node (lf 15101305051) (lf 105015709204536) (lf 15101305051) (lf 15101305051)) (node (lf 141304224522429) (lf 1099005860212703280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220755) (lf 1008913531800387648) (lf 1220755) (lf 1220755)) (node (lf 8389107771) (lf 122608834625544) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 1099005860212703327) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 270363) (lf 8264961079325340647440) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 860290892853379092) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 8560136003903971360780) (lf 7584210991) (lf 7584210991)) (lf 3506497)) (node (node (lf 15503646887) (lf 9150666010240467468316) (lf 15503646887) (lf 15503646887)) (node (lf 50033618214931) (lf 1044957720237375526) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 936839987327270950) (lf 7986667575) (lf 7986667575)) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 12617810060) (lf 8855301942174068244526) (lf 12617810060) (lf 12617810060)) (node (lf 16376365204) (lf 14966161450) (lf 16376365204) (lf 16376365204)) (node (lf 113643749955258445950943288) (lf 5905973290) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745239183) (lf 1008901980485435427) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 9150666030031676768320) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 1044957722384859206) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 936849883469054008) (lf 2105567) (lf 2105567))) (node (node (lf 101165808402580) (lf 1080981569252753494) (lf 101165808402580) (lf 101165808402580)) (node (lf 516151) (lf 860277698176778252) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 101158828195848) (lf 16040911015) (lf 16040911015)) (lf 3490077)) (node (node (lf 1826967) (lf 8855401004873196158992) (lf 1826967) (lf 1826967)) (node (lf 13960298636) (lf 1004393987374891044) (lf 13960298636) (lf 13960298636)) (node (lf 111225898279995991998988336) (lf 6936804515414115024916) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 878304191582781456) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446959) (lf 9150593962542034059310) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553853078) (lf 6376063024) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332411) (lf 990889780730806320) (lf 8255332411) (lf 8255332411))) (node (node (lf 82209907429036952849072140) (lf 981891933365026870) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12953526455) (lf 9150666042126304673878) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564843680) (lf 1044949469739343952) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067521) (lf 936852083834486844) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 1117024659922944112) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 936825694683004940) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908967) (lf 945857082320945160) (lf 1908967) (lf 1908967)) (lf 3195179)) (node (node (lf 1581217) (lf 8043564128240474112028) (lf 1581217) (lf 1581217)) (node (lf 8781650092566125297862) (lf 1004418176631062564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 90165859401764) (lf 16577896691) (lf 16577896691)) (lf 3391835))) (node (node (node (lf 145136138895364) (lf 1134996725959720976) (lf 145136138895364) (lf 145136138895364)) (node (lf 1089971177395601554) (lf 8265123229802647207990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 1004406082942500914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 1098981670956531760) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10403094675) (lf 1008913531397734458) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 122606552645640) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 14966161496) (lf 1990891) (lf 1990891)) (lf 17248821441)) (node (node (lf 85837127663781805736280076) (lf 6862972500923845558288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893165191) (lf 860277698713649172) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 6789068428839538032652) (lf 16846250187) (lf 16846250187)) (lf 3506487)) (node (node (lf 1876133) (lf 8855301932278463594524) (lf 1876133) (lf 1876133)) (node (lf 14027448465) (lf 105014500917286) (lf 14027448465) (lf 14027448465)) (node (lf 16980549875) (lf 828752498637864996) (lf 16980549875) (lf 16980549875)) (lf 3342691))) (node (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 7852204069) (lf 9150593969139103825978) (lf 7852204069) (lf 7852204069)) (node (lf 16980353243) (lf 1098983324787834936) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 9002839868166017318962) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1220741) (lf 1116999922857476160) (lf 1220741) (lf 1220741)) (node (lf 68723839311901) (lf 122609640030216) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443580645) (lf 134155384815724) (lf 16443580645) (lf 16443580645)) (lf 3178765)) (node (node (lf 221199) (lf 7084387473004291375120) (lf 221199) (lf 221199)) (node (lf 1486246156383641610) (lf 1004413777510744084) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16040943823) (lf 6936714443421567451156) (lf 16040943823) (lf 16040943823)) (lf 3195205)) (node (node (lf 15637733541) (lf 8264961095818015064110) (lf 15637733541) (lf 15637733541)) (node (lf 1522279351986053138) (lf 1099000915765919782) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16712130743) (lf 9002812839971183280166) (lf 16712130743) (lf 16712130743)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p24067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d624e8434875f127c1d743b3893e0eca257c499095d12b624c84ac9f8706cc7e14fbb864a3eea787c4a31e1d0fce25083f29f4b0c8c7d2433f838e0cfa7d7c4a11f5d3e262528f8885cf0c941734f6d83623db27a8c6cb1ea13dfe2ad8f7e9ed717347b54f1b83ae3c6a7a6c31d1e993d5e2518f569e230ca47884733864a1cca11bc329046d0f1e25383c688b7128c22d439186860e42773c1d71dcd0f0625383c0877f129c1df43c5894e0f12155c32705550abe19382ae85630c9c15842eb864a0baa172c32505c90b8e19282e283f707540fd425b83ae096a12fc1d704bd103e1a2840e88831294220443f894a10fa21ec4a508790aa619382a8855b0c9c1564fdb81463b92182c3250609098e0eb826284bb075c12e426183ae09821b3c34106cd10e625284388877129421d433986460ce219dc32306750cde19183368977128425d44638946118a22fc4a308bd1176251845c88c3128c23044b9894212e225bc4a1096d12f625084bc9f930d047e44fc5858a3f127b8c1b91ee13c662528f1882eb075c0ba4f25864e3c927ecc4a109063eba7ebc4ff0bcd3f5607e81209fa7136c2f3475d901a1d727e8c57d0b4505b609e816c9f9f06e419e4fcd837e0cf27e5c1c1024d3f2602b852506cd3f1e05380a300493f1619385ff021a0ab27e1c4990d9612ba7e0c48509753b5e0a28ed69f63043c7d84fbf83560bc4098815c9f7b06b43eb815d0e431dec3904fbb8c920b92259c49909653ee6193810d05513ede3e7880b901a202a7dac69b0d4619ea7d9c34508393ec6252860506c210fa7d7c1c109753eb62ab8067099a085c3ef87458eda1d12291c5230a3e1ad27d5c1b5023d3ea64cb8a9f1f4f090451042e78c920b9a7d2c6d306753e8e28580490a6a017c3f286fb8f921bea785c1bd024d1d1e78587468de7026411845b98a2216e414d84cd03da1bcc3ef42e9864a0ba27d0c3250c920ba27cfc13d02e13e7635c85d70cd508ee194823a9f370c8c0dc83369f233e4425f4f9989de14d22c2c2370b0316142c084e69f2f108c22444bf839e019c10c43f387e61b6c25f4f9586e63b8c1b8433f8dbe0cfa1a6c4ef06993e4e0e981fd055a07ea7c8cf050dfd3e3e7c78d250172358a7c7c0bb017a34027c6c6a30d3218c27c5c6bb0cd53e26087843c9f0f0c942e085c505d53bf62ad8efd1efd3e16019834a9f0706240c981209f030c942e085c505c93dfe0e7806d04313df62e1841a8e7b13d42ab81cf00ce00cc39e47858f921e127bdc1890326049a7bcc5030bcd3dde3c387178eda1c5a7bac6df038e0cf27b9c5770642090404c822e9ee30c4c369833c9edf1afc1984f6d89321b1c1e884b0869713d41a547b189e61ec2094c6df0251032e0368216818f032c0c680c6825312840e384be818b06f405080c4824b04940c581289ed703b420742a1863e0a827b4c02d0696016c37bc6f70efd3d4618d8f509ecf00b41a54257804a044412b82ac9ecb1dbc7b1c8250e8d3d863e68f5f90361c6a322c10f024d190e322864309cd3d762ae85889eb70c8c19f4f598266115a7abc64b0816117a7aac49903663d442588f538eee1f4e3ea87d29ea306cc19a4f4f821a06fc15f81269e9b190409b82da82eb1734076825e82e705cc0c481749e77133479d856c9e97144c02683589e9305040124f4783b601747a2c72d0def205437b4f438afa169a7a0c05706e118ce1cc83728c5f18cc34d862e9e7f0e541b94f3d8cbe15b23f6c3470de31e14378872f03b51bae3f686eb0f020d1a79dc7e910261f6279cc5950ad13cde2aa85689e6b155c2b44f33837e048a798c50d1e5f16542994f2d86963cae2b68f298f023c9e40287ec8e7b0864372c73d0dca1df41a74f258c1204641564f23816e02023c9c79310261df2790cd41016e392a78fc4f91e3b00dc1a74f1b8b96194c1304f198c12046421e4f17835a061c2578723104a1f2a38ac7f30e291c960c387bf10361c9278ac0830f26204c37f408582aa0212789c18d031608ec35582ae9e2315f411d4f0f8c8e117a2b7c4a1097d15ae2b784c30ad53c1e08e85ab823606922d2c5a50d3a16aa770c5550ad91cce32882e481bb037c06e81a48d0b3c1c3994239865208e2341c6830d321a1239dc1d71dc10f0e25383c28de71bcc39d47918f921e4277ccef90e793c3634b85a110463c2e41287f49e13204c3c947898dca1e22783c8130fc13c16409873c8f171e2c3ca4eff8aae3bfa003c0070006155c10b47b18cc215b2376c6ed0f611f8e29a86e78dce1f8a781c5350992176a3c5c6e70f153c062aa837e9dff1fa42b64efd86fe1e6c3a14efb8f263be640987e88e6b205439a4235865208d23cdc6f10f353bde39a88150e7d3bd640987328e8320143a04ef38a1a14d2778c7d10e1b1fec3864eef8226045c0124111822a04440124eed82160424012433d86460cf2775c099047a0302182c30503720cf2774c763104a205a199c31b06653b9e070825e9dcb1a8434e82389dc70f641b34ead8b32165c7564ee181c2171412f4edf821a049a0edc1cb03b53b5e350869905d1229e45388fb108a090444948a79dae229c11e88589dbb08fc76dc24312bd3b6676c85970b26396a76cce5d0b323b1276bc23f048620da027c04f00a6069276ac23f048625b2769c2c1021a0492768c1b30661) (q (ReplayFast.packedGroup 6 0x9d469850ed87621e8e3d187d09f3f024c1848f9e82730fa425c40f9827203e40b750eb84923d32870c10721c143a6070825aa1cf043c21f50e5895e438e7f4866aa1c3127418e85f704920a843b08822897b1af425e50df9f8e08ea86ec3450686117286dc49101fa0c3c86cc09302e5435e2fb82a0a1ab0c3c19e50cf87d2433a869c38b028e1182868c127024a03fc77650cf890612e2865c3832195433608385f71edd432e34c869d08c206541e14a798c7618e453c471d81821c740ae50b7857a3d6c34d869d216d4326410815ea18f1c7c3b450c588f2430e1c1839aa18311e423050bf86ea01ec1cf502988f240a238dc46d0e3542f60878f16a177065423044cd9f321b9c26650b983de42d611b82350d5642d283fc3b30762142c83f8380a16f07bc11d90b583360aba859c25d04b603a47ab50b1880a3c62857c13505b541b6181906ca15b00cc855c34f215302043838786825b1e1c1a7400f801e1d0a078c0f10259429e29a90a58dce1dfa851c5d107ea1072818c647206142861c184b9096e062434c8460884f1db40998639030e109c22a509f891e1a0284ec10d0245402e0d9900a9e9305147a4509b8f7e1f3284cc33302be425e38f8776a12b026c05f506f8d9e3d0a836d06f067a06240c6906ca127063419e506b82620be48355091827e05c2393c70d0e4d1e863df87a0a11f1fd42cf508d8d361a8c340508b8e0e1fc2844c6010d69421e2bc83b08b93172435a50858dba0cf2117c579045d420e03d83a28e5b1b9c39650818eee1f4c259507f8f361ca283ec65105d141ee0da81269eb302642bb8f58a0f308e40ca8fa0a0ef0bfc35f8332a0eb11b4839c6bd096141c63698fcca0df1a6434e82e9032a08e2836c2390d4a0ba2835c63b05b941a6199866d20cf200c3b84fc18a963f8a07dc0fb1f8141963d287de891b1b441f4848ca0c7122c0dd90618dbe12ea380c0830a6a1b9c380505f891606ec25c4ffd9ffa167a82ec4051f11416e1ba83b0a06f191c81b50598da2122425b502f89121b4481750579ec61c2282ac19b023d414e04e83b2a0031b4480050518ca6118a827c1bf058e3d6a096c12d02b941360de80c2a0970f44121900aa0930434156504786ea401e2ba9006a08b0fa40945043847a0264820c333203202fa12cc64d02820964175503f8ffe167a81ec54b0b4920863908820a077177c33d503989221062810c18d033604827f5c10d055d12f67f584b0891b06ec24684bc8db71b6c8105037880a116a81ac575076140ce099846b08af18e422b503187061182807c1ad201d40be0e384baa05b06d407e816ea0571ff42d050298706409e0a4865308c140961ad83c50d5610fa811c08d019140860e38efca03f06ac80ec6c90665406e1f680c8a0331c3c3bb5017813e08e280ac6cb0665404e03d901186ea0e8a807cf6d201b3d840af500b8d960ccc804cf530961401e04d83b0a00b3ff42d050038ff21682800c4891f5d1ffe3bc87fe9fff07141f884bc9ffb3fe42594ffb89623fe63e987fc9fef027c2be82389feb15e41184ff38f3e0eca38ec70d0e393fc637687829fdf18e422a4fed8336049a7f5c66d1fd3200c3e64fe79eda3f9677880c09fc70fac2d2433f86460cfa7f0c7850e511d163a2872a9fab1bbc3e54fc181f200927d6c00f0e513dbe0c387de9eb302fc2cf8f558e221ffa7a3c465083d3cf60da8fd49e2f0d6c21f4f1381360302781c57d046d3bf61f4856e9dd71dac3eb4ee381da17341304ed18cd613cc336482f839e3eb212bc32704ad20b624c8f16905713b478145b9839a16e22c2c3290b0920a60158f46810b00bc042482789e63cf2412c31b1ea9206e2508fc0903300b41a6481580da3bf2379c3210de5204e18d8f6e8197156c065480d89363d62402c18f1e251fee27881da866b0c6c19a422f864208ba10ac1cf042908660e782188437073c10d4217839e085a3eac1af1dd512c624c84b085470c7c15141ed839a07b20f4c1cd03d107ae0e681ea83cf07340f34231864208c214fc31f053d1f2618d8ed086630c6c198432f86360cba3e0c3411dc51dee01b834888af126c22b43b1893e0ec2391c77b0e451de63bd87788ed71dec3b547618ef61d823a6c77b0e991c463bd8710830f1f540c3471f8faa1c7a3d2c7d50f491db63ea87c08e1f1f5438747318eda1cc2383c76d0e0d1bf63b686fc801f1f2400747058f921c123fcc7fb0ff11e8e3fd87a28e931fec3a445bd901a16f23aac80d0ea9200e40d88188f7f206c3df476590361d923a9c81b0ea51f6e41287da8ddf209437747bd904a1ef23d9c8250f651e7e412879e8ec720943b14759904a1d623f9c7f310051f163f987c48f731fcc3dc47c3900a1f0a3d5c8050f551e5e40287968e9f20143a74703900a1c0a3dbc8150f6d1ea640a87a88fb3204c3ec46e390261b8a3d6c8130f591a5e4158696904720bc34b4801904e1a5a3efc82d0d2d1f7641486968fb7208c34b45bd900216f2266c7db09991f663ec84cc8e571f7c26647298fba13320c3c729030d1c9e39381868e471cac0c346ef8e46061a007c6ef001d1ba6374800e8dc71b8c007471b835a126425887cd10361c6c098815d103218ec33587cb104a1d8c13b82da9fbf0e447eec3b507490b6618e82d885b70c7416d42dd863a0b7222ac49b08a9) (ReplayFast.packedGroup 6 0x8fc4c751678d62068c252823912c94136046904ca22f190488b90ea9553129c2528aa9034606441e483cd22ce03244cf516799821294253917719ca0e5c6798caf09ea45e41e8916706dd45e625284a715520f341d48c9f22cf3f24585916717ed45de2558cd8a2eb1b241975003a0061dd28b9c1b30d9618e423382fd2286419c3354be397c6018a0f5c50d008e08ac0f55171894a128c2d685b3168645be071840e96bf0d147b5405d8a662d7c02e516989de44ea337c6bd0cdd4596329814905d141a635f863920d1454e2aa910b89ea45b2852c1bf05963d6a103c1d503a6081a84ccfb70c41344616082ae9a0f42942994cfb8eca0b6a67accf504ea09dc6824cf59a0e0a246884c7f87fe002c1ac4c7b8c8e116a610c0690101302e09f846297af143402381ea97a301a4780474f8c12442a39bc14505c509160f582450e9e1cda59bc295166d2f1e1158c3c975f1d1456d4ba1835642625ccc29518f52e5606d85bb08012d9e5ef87de96bf09040f54b5b89fa00e41a74b2b8aae15b258fc779102129ee53d8a8108d22762262c4c5069d2c6627a80371e592c4e362833495b72f4427a816915b6454c579c04722ad2b5632b856c82d71d148b78ad5163e0c94193832321d209745af85c517ae2e845798b19062e05ac5898bc70cbe2f4258ccbd716be195c589cbd10aae45a43f7856c95e72f5c5af8287175d2b568b78169039a0c94193916322ca2e5412e85ad15aa2e645ad8c21043a155c64a827918fe080c5898cfb19e92b568b18ad505022c6410e827b16ed2b561948b9522ca458c0b486a90d661a8456a8b1916e62d9c10e82030cfa2ddc5b58b8f0b461984115859514892b56192832704ba16b45ca916f15aa08745794ad582d2073459b8b2b0406155c56a8cfb169d2bce0b481cd050e31c460582030aae2bcc6468cfb903214347f04b95a2ca33ec8b18b9522e20a0463d517182d2080c5868cef189e307402388190a1a08ac3be8ef503d545be27c8325064e13d40b88cfaa2db0d3c8b5cf290ad145a63c28f1ea2cf011c7b45165864a0c9c0b85163864a0c9c8745161808e017a8afc7310ff5209e2ab882686ff01a41bf515d8f0a0d1a8adc02d00662b528acc5950a1614ca8aad1550fdd422e041908b1dc145563828bf097b71d0c3828a7082d305a48aa8bdaa2af3d141a7515582d208043f65153807200b456d47ed833a063c0934745807213f43f6455b8ab61d147bf5149805a3d163c386fd00bd2ff61928327130e09244bc4bdb97b60dc2298c6e70a611d1e12090f10e8e1bca5fcc4df0bcd2fd6024805e97e3019c040472d8e5a14ca5f4c5570fb12f962ad837e8f1f1bb43c74be39e8a076a5efc49f013a061a5edc32706522e76292805703f52d8e2c98568964b01b42ad838095c30c9419380ed0b9a098a397c74d104505a60b4872f00662c92397cbdf02d2000c3978b9d064a0c9c10e8bf917b62fa42ab8ae116c643a45f1826505a22f9410c82031e0a2fd43f48bec82d305a40ce818f02412fb62758f3895c30c94193828704de2ff45f181718b8a09720b4cbf902e22ff4193832521d22f8c5f6817117fa13cc0b483250e5e2e7419183170cae08745ed8bdf164a155c033856d0fde1c1404080b715c105a65fc8327064a43a45f1817117b61cbc5ce814d17fa155c8a4821d02d22c945f88067104e422c041514997fa2fb61388be894e3019c041417197f2454c3978b9d09ea0d2c3be87811e0a3c9c0b8821d164a2f6c0338557229105c65f48327064a43a45f1832302e22c945ef8bdb05a2155c7bf821517da455420b8bf10cca29c411f856aa2ab1aa435083970d0105c65f48327064a43a45f18171082e2fc24e8c557097d05c603d86a9064a1a840c78197064e11940ac866502e21a044e8824913b1454e5fc91138e0e1e1c1a5472f95c200ac889872f09fa076a889cae100561e1488951518a16453e0248358a29b142c7cc514b8b76036c1ff5149864a0c8c2b68083228f195c0a68316a28b1a84357862aa1e315dc878514385fa204a8a0c31d0c761f6a89fc2f3020e17dc12482b50542204c3ac876ea27b1b240d78243208144ee01c87eca273075411b51378dba413a89ac6d50a92168a2e4c5cb0b9144ce2f78249056e0a7a898c63b0cd944be2ef85e50b0144b604e9086a257043c0905129860229c2871c4670c721af40d690750602438a893c07500de0e7a876c1b1013643b42595125837e0cda891c047005a017c37b8348a2370524329845ea1cb1af48724487890e1b5c88d5019a0320cd2890c1310c760b6a88fc30b1f41447635e84670961446e0dd84baa12b06c41e69094a21f0b24887511988da057a88bc76510014456398872aa22713f41a751119fd219ba887c6d91eb544363b087d6a01b06b40998469201a12ba151c5ef0545442e08c8440a21318e425e51078bda1882073c0eb01ce0692882c40508712ace09e82e89337266c56489af079a2aca4cdc99b07a20f3c557499b93560f2c4cd50d7820e435a853d0a7069d40560d99014a20712543405101827a0b9a4bdc2b512f543fe24790c2a11f1f6c84750fd813606a41e690751de33bc405f50fb820e17dc0c3875f054143e607b80ff00491c9e39380bea1ef101421e50f5808e07b2879c23503360ac2878c2410b3d431e863815ca1df))) (q (ReplayFast.packedGroup 6 0x31b42d682d109de156a2c8c4a101fa1642266c4a109462cc46298c45043a13ac6188c030e4230dc1ca8093099a30e2390c5571dc201b43f48f051e123dfc1c082d1089a30a48bc8c3a8b231cb44fc45319966113466744cd8b26132e65489f888a72e345cb812d163a001435886a703461a7c0c8821d011a2de43408b6d0472168c19e86650b2a2a84522823d136104b6229812d000a14c42658b690aae13ac7c287811e4e2d8c1c98b82899704b4298845316d200145b284eb06ea2e340198b11214d04b6298812d08a600142658ba3099a2f2c4138bd90066155c03384eb1e5a0d3c39e877d0f0e0b3c3d687072302020c5d5846b172a10545df44cd9746155c2758033069e1e04793839316c62eea265c00508a614c42668b0b0996105c61284eb00660d3c3bf86e70c2a0e4c60885930a71132e002853109d600cc22984cd069e1e0479387870e0e1df478284cb08ca1a7c24b86ad0946073c0338557082e337c4e880811e5a29c42b487d90c560c741678a7902620be40d4858d0b2214240ae87211045132e20984eb099616b4019834f0efa3c145ee85b30b76105c6378c2501c22744167826097bb13ac019834f0f023c9c5b1839319712c2e2098b0b199616cc20b8ce29617305427581cf0aae3e143be87d90a1a142c5f744cd800a2c2c266803309d61294253834f0efe1b9c853914d0a1a303c7e48bdc899b2c2c00284cd099213ac01990a6899b2c2c002855700ce13ac24b8033099a141c284850d18360d3c796873d0efa1e1c3c0865d0cb60c7478287071e4e208c10b8bf11e721d3437944cd8aae073c27584cc99ab3f847c24b118aae019c01984eb0942125c25184a71e5a337c1a7865d0cb617ac3be87870f023c143838f2713a2085c5388bf116c615a418e846b08da02642c68aab20ca421a585c0051616185460a8cd5104f46144134b0b800a2c2c60a8ce30066155c30684eb1e5a337c32b85ad1ef12c2e002861b09d62c445858c09068e07f43bf8c0317ba1b9c7984b0b8a06001430684eb0aae33942f38657161533962d6803319bf155c0e784eb069e1df43c087d91e4e14ac2b44b1189d63094019834f0aae1e047938f3918b114c60198530848b08ac1224531800a307c0338c530a622c4266cc4a5094e14342858c9c9053011c4144ccd8f0e1c1c5f84ca9958a1cb62348aca825b00c400284f1025a00c48af80048e3b1cb40ed4453806600142298ca90e3932d637c8703010132a6276834f0efe1b9c66f84a5094e18547cc914d0a1a32725beca6f0482281a38ed08316fa114c20b8cfe8a6313bc05b90aa88a72df4841800508a6105c65a8ccd18b1114e002845309d6131c2aa8c37195216547c286150a621dfa229c00509d6114c61b859522d63e12229d08316fa0014275841308ca01a41a791530e3a1df43c387810b2616542c68f090e0e3c9c61d8bd10702308404187b108a6026c05a837102ba0d447f987188e3b01a4275834f22a61df43c387810b26165478487071e4e30ec5e883811842020c3d88453013606a438e4ccd8b2a454a657c50d0a162dfe5cf8fc917692df65cb8b7f000a00cc8a9859516d92d9625284a70a1a142c5b28fc916f931fe26584c718fd3286228844f1edd326e7e4837097df12942538bef1f92326a64ecbfb1f923282634c4a5094645ba60dc4a5094e14342858bcf97e63f2464e4b938066020c383812c93d311345ca47dd81c20982200c70701050fde8898a7082b3187440587dc81a33edc312400582b232bc679855507ee33940688ccd089a1ebc4f48cf90b661004006800507021e4e3c9834a93d3034466683f719ca0564657844d19e61ebc5ca8c6913d22e4c5e7873a8f5f15543d786ed0f2e1e0c1c0800306952f3e0cf819116a70b040934a7b8cca15b24f4c3f719ca03446668159195e11346798555006e0d2c3be8f0913d20e02068c3f719ca33cc25284a3068a3dac6348bcf172600dc068834b0f0e1c5c07a815502ae09cc53d8b52979f0fdc6728cf309ea05646578555082a33e432f8b0b9e560d1a1fbc3f702b232bc4f4c06d18350fde0cf8191024205646578cf30aaa3c543be8f09070227a42098ccd19b20fdc5e7802d16153c566798c9f89ea0d1a647c77d068d2fde78a8380979f129c25289e90846327c7e48bf7039a1b8c0238b0a94f729ec647415982b23cfc5a94a7b843a2f3a0acd17d172633cc8c18ce52312056219dc23f1475056660d86a70d3e12840c88199094603f48c58c8f05d219940ac8a7b05a20bbc63489e321d20afc19d518b81fa1a7c827873d059e0c5a8c4ccf31836155c32b8033230f13d479651858fde1e147c2518387260dca8c0c0e10b8a09828bfc783069145f6077917b833e064409043ad886210bc1d683ab1edd45de1219176a2f312942518b5ea09b13dc89d422f813a08ba4f4c9e91eef067c0c8812695733fe425849e9957227a2660cf7701e9312e22387b78f6e1dfa55cc6b10d3e168a554c7030df127a625084a5209a2ae46258aa9198227a4547917907da267a8bcc4a50d62068c11e8239146127a625084a515721a7c0c882cb067a0c0c86a8abf05da0c4453a89e90d861c6c56051778d9215d40d783cf2007400c19a51678d8e0f447b68ff99ff21682826c2c718961ac40d184a5209a459c1208243047228628b3c4a522ce) (q (ReplayFast.packedGroup 6 0x12ba8b8d1410c760be440b866aa18f2fbc17c8131218d2d8e1ad91208b07160c5b1516f9d4e165c2ca8e9f06d23a928b5c69d1fb137ae0f8805897c717343a7402b97c600ac6f55167859a459a8b4c345068210e285bc5dd09cd17360eb83450b9a139a402c2bd216e07bc40251678d3a1aac2a68630a2bf0ae464e468983aa322a313ceef087d101e2038f888c47189c3448622a2b3123c5a15121880e10e21f9c1c107e544462eb86c3222144660d6894ea22f11fc2305113849217bc14691170ea205f48895117851a1d443a9876310120b6c343861ea2271d645cb5111895a44263e787cd1016200c310868d1f3943ee31c81330cd620840ae50ed89220e9286ac46d08ce253c5c68990a0ef41dc31050ab8bde4502853c49b1bd14296159820ea1430464158509986024032843c6c30bae3cc27dec7d90de93cc62368be9060244426f4c31f222d37467de84b09b0311a45ca4b6d96da37a46c082771ba1058e0b18f30a107062422f508188da0bfc66250098d9640243e450779006202283ac6c70965419636384ac9ab319048704c7f8d8e31fc2594be39ab216546ad402b80562f8a755c6650cc23aaa715c22b1c55418617d8cc4a097046415750439e0a2f2a820c7a5076533d60d582ff10251efe3df8770838b124481640c9838a0fc4064416383b233d468682731a6905860b0817702c540c62eb8be91f6e187a806c46d17d23d840b14ff395422a644ef8a6f0e371af438d4fe189220e8a7e1c2b712e53dae20480249eb311fc33d4f4582920baa37bc6f700c53ce61f483729bd737ac2ca8dec97af1d4c3ad46858a1a2f5c34285329e6333d468c4f2f95120f3454c4f2d86622c7c3124f2b8bae42642594f1588f2101420c4d9b84922e5a688c6b90bae1882683c78719f31bf45fa47919e520d2a39cc7390f223d2a679c02d230d33b60d98cb899cb02f47b44cdf805a2eec66cc0471e892bce0168af2999f0c1c1304ccb816e3da2662cfc31ea61f2265cc6cb21021f220e1c1c31eb532ce2868c36995f01247b44ca9891e19ea068c0d1096532762f78624991f3edc2594c8b813e08d263fc7d10ff2166a636caa10bae2a7a632c5d705763a72629c4c717d93116074825e9877341c1a74c398a1a00b440c805d808e1df43c3877f1dea1bf4373805c986f13bc85345818b0208e2619c49d21f530c61208f58983f06bc820425789c6095a60dc4eb1e5d305e2339108982b0f3487647478aee1d1a608c1ad2231303e0d790428e370bdc38d4b69835a2da25acc1b116b12cc62348b3083b700c40ed4c0389de3c725fdc4f51dc12f7e1908bde97e706c48254b7f822a2dfa1f2c10d1a2103161f280c497df0be48904beb835641da5f4c1ad20e92f8623f903090371b4440d40cb839e032a3e4c6cb0f912d761ed8b5c97bb03bc0964bcb80ce155c10b4bbb89f20d3a5d5c1b921a92e3623e8b8c972f17bc1504b9589621e8c1d94b8d880a04fc22f4b8380a206925bfc1f5055d2db65b6827305123a225b6cdb304ea366a5b4c469095d2c462218b1096cb09241474b638afe139a5aec47721412d66120809907a23bc47b648258d9620925a6c09b079e15d41d94b49838e41825a1c69d0d4a19ea315c6cd0c552cee36c90a4966b15d48b34b3182662c72596c1ad02b92ca60d883cd22392c760d6815e96231b0c8834b0b851209dc5d54af786a20dc2562c42322952a5e26a85e694f3170c207452f8a5e1f861a887e0924717142f347b38f66201a3fdc6c320191a7e000834e8b2300a45fa452f89de14bc40c877f0dce133434f8f2f0b211f8629483708e5b0f2c8714721894a129c5bf46f1805613c4797915f0fcd1a7e25284a71939164625284a718663f245f0456780561fea266c50d0a1614bc0c8819f099a14c60778120899b14a409684cd0056206426086f08a5f12942538af71f922b8a266c4a5094e32ba152c2a504b90cee25184a700e60e420d1c12d16c245a4002412d834618cc0d1812d000a1a7c3568b1d16b213ac2668b3b082e2d748b8862b1692185419d8595166113365ac8005094a129c7e48b2909d6105c5ae9171191e14340f48b2c88a71e247a5433b8a16104c5a184a51692108c29789230fc21e243d68c7f0fb107a60e784eb17d1068e09680050d4e1a7c2528199094e114c0d186570cf61a0410e911f165a2d6459891810aae13ac2ca8b350ace1fa43f58ef50dce0cec59c81e916523f248ac8b3a83d31434115829503d10cee275821d03fa3cc459441a388a604b400286b10d4e068c34f84a10332128c19d8f770e4208742d1823905d21334298918103fa16446748bfb18a6324c60f8c6d04560b445068467141d16460cc86a705d2068c35882390b2231146328c8b182e2fcc2ca82d1045628422c8c1a30d6208e425084a30cca30c45f5859118191c8600286b103461a7c25084a3169a2d640fe8239165a168c5988b290b2308ac2ca8a3708ce28f2298ccff19da199464b44cd899a197c3318b59043a324a266cb4d19d2198410e8c8a8677114c09680050d621a9c34f81910332168c266833b0a622d34674821d0b2a0cf464582e915420bbc542433b8d62068c34f819109462b142ca8b59043a0cf411c833b152d14c626684a5094616442ca859916b23364662821d072a324c60f8cb30a62073c1a28f6b18d2) (ReplayFast.packedGroup 6 0x14e2a58353018e296c414869d0ba626a47e58faf23c204940298167040a121420b821d108247948ea85d706023a72420c243047a319452245d3812606c42a588a70a8a14a403d86ab0ba6470c4208b7f07ca07fc5278b4301a22a3c8738d8106d23a7a5a1c6ab079a2a2412b8582949f06c435583d101a22a3c8738d8122dd034636185ed08860342420c5290ba614543558a4f143e210487390bd06d20d8c54481fb079a38ac70148419daa210422183c91bcd293e8f286c30a2a14a4355824107a227f42f790311082439c85e83690b123a8469e854f19e5210676a8443149d174e36186ab048608f44e182fb231a1ddc38f8b31146e15fc8408b43148915fe221905d151d0d4e063854b14b6229c2a288290a2a01ec35591db17c625ec15d82ab16fe043482491e1132a25844d480fb129e0d4c4c78f890afe04947bd8ee3131a03bc88f83cb1c210d4e28a8529088617b415d88410d560aac2b881ad04ae160c273898d0a9e0f2c2598c7f0f9e1f2c405879f0c3a414c2ec85d70ba60d4c79d4be3818e152c52d88290a521a747ec89a9114e1aac5f190e7217a3e24092836309ba00ec07180890049384684c899897c7229c3558ed523ce0aac5bf810d17c603ee04380fb1f552f8e8ed84430bda18944088779101e1f4c70891eb129e06b45f184b2a3d746348f4c23f1291479e76a84430bda024c5278e1117c7165c753457f8afe0d6c5f14257855602240488256a3c304347e54fc3856a280a4cbd1e114a925ee4bd8fc3132d25ee15d897a8cb31f6c32c861ca3cb277c8f1c241137147565508241144525ce4b991d512f1478612089fca3bf0bf417d895aa3bb120c1cd51db8d8a1b044ca51d990ae08fc42151d7847a28028eac23f12b938464ab8e111329474e7d4823f2102255a414c0931051469e4538443234e2a3a8e1c8f9048222428d3c1b50d56439c85e912b06c6137407d4fa992de08fc4d84829a2d620a2708c1ab1c213b56547898f931e25924d4ced513512a3e8e18241047a2a3a414c07b10520b1c10182b3018e15142a588a714b63ea46c08ed59daa090c8d34d818ae21aac22186c30362474c120823d0132277c47c8a8f16c63e248738a89080a0d441e68d811525474e0d885710d56470c7c490e706a20d6c11082ed2082287c50b89b907a2026c2028b9523a311a450d504184861f24515877701360f3482051c39432090c5184fa99f5226a68ea89a89f5315c435584430d863e9c4c78f8921ce0d441ad822105da267c4a78995131a06b4202809d079636044c8499f847e1f244ab8777080a1c7c59889a4931f263c11f899e9f4f25844a48965231a0bec7c484050eee259c38f8b309dab2a6411e8a3c94b7296c76a8a9f047a290a76aced51f4d296e8e989ae90530b1c2a5820304020acc29480c70d560b0452d88290a4608847d482ed1ab602f44d4899512f206cc8e85197932a46344ab4fa99f5202f44d74a5b8582152c159852907920da48738fa9149e465c52d8a991326469e1208a1c949f1b0c8d381b109661f3c4058625193a17b48e18243149d469e36191a7101e1f4c25991b5836644628d3c625193a25d62f689749f5346d48d38fa89c230bec70851d592d208fc4c951d39daa265a5b1c6ab16c6160a8e8c5ef1c2141367719181083520a66ad859710513b361af80589bcf350405e8e9e9ab73b348268de69053356c05e8828a0771a9434e903aa39f170c7bc51038d4a1a7418a9102a39b1b2419844dd89ba13842c451cb8d8a0cc28e4c51d06cd471e75f85951d79031e1f680c6a38b171412f40a181420f02796d1af14de0bd44ef4ea58d861b1454c4e118d8a3cb2414cded09fa20a268bcea70b2a3a92291cd17209a356a029c0530a4520a66ad8ded105238428e1c5ed0bde29728e0caa10602277a8cbd19713b946ce26791b2a37f1acc355851f1f2608328dad1b513c146f65bf82568c4f45a431349d985de0bec17e89d8a377077c28251b983a6088a8dbc6a50d3a11ec34040c7811a031a52dc6c5056646343b9880b22be18942f68a5aa34f0acc8d3500d835a40328d3c2fb234d46d64e2823f13ed465e8cb89f0a36713442c45197847e2702662c5ef14b52d0e66287c908ca1dcc5a1880b232d46c62f28b42a35313d47b44c6585fa319284bc1ab05f6463484b815aa34f33b48d391a8a35f0bec17789d6a34b469411f91ad85f60bf44e351a585f60bf44fc46b18d661a94358869d2349148e35986a50d621a7429151ab85d60c5a8d4cac919da2a7a8d3c23f147d469610782090582148a8d1c07100de0692291c52303f542660d69098a3131b0c3af87590fa6201c8c4451f8a2a147c10651a18836107c2e185e6a33f0d1420c4f6b868a3daa7c3cf870bcd46760ca82eaa33711e422d5199855622ca8cbc5d10c4546560998186904318e42358133104120b623481331059464e23c911aa32311ec50d5189895a18842329188a1e707540eb90f2a31f1e943bb4f0b821a0b04785518d83560bec198518b83620f3425950618576418226dc4db09be1622410c15d10423e728acc5df22b146262e88b42a30b062419e51798d7245e2337c4af21ca1f3c3e6868d1016200c30e85950cdd460e0c98f0ea2fb09243e787cb0eba1d8c899822b05b145e60d69108855707540eb82aaa2130c0423685d72212)))) (q (q (ReplayFast.packedGroup 6 0x184618b822485bf184439982de8c231a9439642df818e1a7482780f9114e00ac8dc86ab0cde18441f2904904aa2dfc0fb8253044a088c16f81dd03be00942c18f5d00f2063476f46118d561a7482780c714b626a412b861103621a942e982b70ff6110c5478f891ef605d4175466f8d561a7482780c714b626a407c82570c2206c4453802b23721a9415982c10ff6110c54790e71f1242f41b18175236636040ee8f4905d518462eb823d04860aec8b989c322f215fc51b425784ae090c8ea40f9818e1a7482789a90eb603e44cf9103018e1a7482786b1114e296c01591b90d4a1aac38b82f50cde26544c7861108ca11a433d91b11322174411181d9134a0f9482481f71dc631fa4d2c6b114b625ec2e990b30492444c2ca8e7c8c23031c01591b90d3a413c52d86b10e2e19bc4c7899505ea04c48da831d0d86126445385710d5626941f2904903ee091c771822303b2077c0ff8b4318fe26447a686410ed21dac41187d30c2212ba63fc6a508f6295c22d855d09cd2d0e352869d1d5a12c43e787cb0eaa1d8c1468f4d0ba23d644c849a5932a258452d86c3093225ec2e985ef22fa37a425889910b2e11ec754498f8d3a413c4b086b10e2e0bd409891b5063a1b0c24c88a70ae20acc16085d30bde09246f4899108f6295c8d88583131a0274619898f021e2d0a337c69d209e0bd409886c30d560aec8c687730ede1d543ae87630cde174c1609049048e088c0ec828b01de0492337c5ef049243ac89982a121ae0b64081898f045643dc4b340f9818e1a7482786b11352296c01586ab0cde0bdc31d80f9134a205c7ce846508ce2644636c13f2059269634e904f0d62269436184990ae21aac8a085ed0bde263c2e990491dc63c624d2c63b05ee1b0c24c869d209e1a942b882b30582174c2f790e12282263c40b90d51f3903e60da869d209e1ac431d82f70bae1b0c24c85710d560aec0d991430ee61dbc3b8880b2282200c58885ef1f3a263c2e98465080e0b0482480f904c11d6e063869d209e1a943558c6d133e19bc396c309156519be52d85d713521b0c8da871708da0c043ad89950cde296c4d4875b132a175c221898f021e42f487b898d0e5a26423adc46d0bae0aec8b990610886263c08790f70eb62692636c02b06160892632c5ef0ba51c5e38b89568d631ac44c34be39fd23e725c6c44111dd295e23d903a949f2c7c68849e39ade02dc69e421f83a6087a4cbc301133125ce12488010eca2fba420c04d03d909ee11e827b146e2e3454747e785fa265a3adc991047e259a399c30b0d4a1a7484f4717a3d2253a358cedd12fd188667d875a8c2f11d45a445d3908225ca28fc2f505ee278a242c7170fcd03ee04d8099145100ae07d802a86a70adc12186c10482286c6ac8a0684f7175c35c81af0576450c58f91068057031c34e904f00563f644d44257a3aa08f45224053856e295a015c0fb0126014c5f1851f04ae06c4015869d209e09ec2548053090a174c15d82b713be21041078353043a47547f991c118da11b4872863922ca2a4a2e9c2570d3a413c029802b0a3e09ec31085d310820d4e35590490d4a083c10e83528a3f095c015869d209e09ec02986b30d4a1aac2218a8f0a3e083c1068f7b21ce043c7c4821d05d20d8c7718f92890b1a74827825704864794015827b0d86014c03d80c70d4a1aac107821d0d620adc24288410c2e16548248f3123aa0d4e52785c50e65095e049802b0d3a413c13d8053018e1a9435582570886263c1078f7b21ce043c7c4821d05d20d8c77191be84af031c34e904f06a600ac02986a50d5625ec5bf904904ae083c10e87339da63dec17487dc86a7014c01580c70d3a413c13d87331d5a26544ab835320c211a44d291b7043a083a399c0c70d3a413c8da827b0d8612cc3eb8779232e1ac60298d1700571a74827827b0d86014c06386ab05660b0401588410bde18842218a8f1f62439c08790bd1f120d441b1858902ea1ac410e873318ca021c8d34c6598fe0f446324c7f893215c43558f2d18fe29bc87b8de9152531fe11e904098cb06c42b886ab048609048f28a1701362e5487b91d08c43024c5f185ef03621a7482786c30d4a12cc3e7880b0c42174465485d38362174c3fd402b80a600ac5f1c3c906e500ae049802a933f3ea44cc402b84f6031c34e904f058225cc2f782b30d861264029807b0d4a1aac0158443131e3e9c873810f1f120d8c0ba86b1043a0b945a1823f235e267a5a1c5710d56253c4bf90f705ea37a44c8402b8d3a413c8da82c112e60acc36184b30fae00ac3bc9196805717bc34e904f0f9e1f5c4058779193a344431091eb0a5a26642e8802b149f1a9434e821d0cf9265e17b8a6e9083265c12191d690530bb434047fb8d86479488491d48ba7469465c4353932a474c4b5427b818e1a748278a5b01f73f8c029c69d209e20a429480c70d5615142a58a5b06a6014c15b82bb132e2dfc07d91e1135103ee52d82bb114e1aac15b9199132e043407d91e5209201ec36181b1090a2d0c2e98ed50bda110c25987cf0f9a202c7af861d050209ec636815b025604c488f8a6e890b1aac15b82bb132e41241e885d3090a3b522e9c6ab1f1204947bd8ee301de426488f91d4890b0f4412081b10d860aec352869d0bda110c25987cf101618742e885d704f647543fd91910cf5) (q (ReplayFast.packedGroup 6 0xf2463cc48303f516a61e484b70936126424e85a9156d31463359067239512de25b8c79026a0f2462844b798f20d6c63c8ead096e31e47d6849b093240fc7f8892912560f242c183c503360e147f984e6a07f04d41e484ff06d53fc61e4839a9f5b31e41e487a987060d6c3d44c7998f212dc24c849d09362adc1e490c298f312dc24e8499093611e455b44b7890612da628c4110c0112de1e484b698930b2c19c4bb78b2e164c624491b963e187a300c35b176d11061a184408b531a7434d8fac871f151c2d44135879204d4300847503f504d609a8c510c0104d61e4836d068a31e43008135093a12641e4835b06ba246c2d3840b0b06139c1c783c3032a43020a1c14300493c5e24c849f093a3c545534c79893e126424e8aa71e2a1802628c4790831310e1c4919a96130e0c1e14601893e126c24e8499079218045848ab715560f545dbc43b0872066c35583c496c71b5c7ec4b098c02120c20c46018c022c160e090ce8c03126424d8929093e2aac24e8ab7068a04d41e483d516c60f140cd8ff31e2e1aac30083bf08830e1427343c1877e0f04355819b08811ea61df83c10d4a42ea367c14920a1169e325864f09cd13a636785a68007127c24d8002888b1b5c25b43d5893e126c24e8499156e0d6c55543d38b32314209ac13509d20f5422283d280071e343c487970efa0df4001834e888b127424c8615068e1edc22243d3893e12641a3877f0f520f4c2c98cdc87ab04d4584850118862c141ea8b0f15ba00e47f88afd08260a2456c43d58efe1ea43be8f09093e126463c903107aa02e481f8b21072e2eda81fc4e922752d062098b40988713a47b38b0f15ba00e41a54b058f061f146218b0f08de2c12621c7830f8a13a463c846f207e02f46214c79a08231e405e8c50961313a4584903f017a3122820d04119e1412e24d849d0b660fea820c50117a540fe24f849907aa1eac1a3446f893612642374ff1893612742d98ff1069511be32f846e9fe33fc41fd503b8f5a1ed2818c49f093615541bd50198936127406983fc999b01241ab4c79893e12645ad87ab07a9308e24f849918f104d662b849f0932308c67e85570b2e13d42b48ccd07a501ae782806b043204d43714177892a05da804c6d306710e062aa8380a00b011c8a44ffd88da0bfc5f94faf8dae3eba7fdc6c709613fd60d9900889730c9c2ff86b483f7070425c404f809e07ea7f9c605087d3fa62e4825c98f32d6c1e987ab8f561e022dfc5c10b7e1ad2324c64905d531de04e8ff48bf731e463b81a48bf317ec2fc84e69fc715d41e7859e9f5706bc7d54fcb858a3faa7d6c35b1e2e066c1e24faba03203027d4c243195114ee29d8fa880c71b1c0314fa98a82190a366c6cd0cf53e9e36083d100c61f3c3e8880b0ff2187434a85a080c706c41e884b280c3018c00080609f2b148435a4f93856e174a0b7cf8302dd3d7636b84ba8477075411d4f59835e36ea7a4c343074529e620f8a7908351cbe0d783328aff127c19085790e5e08c2245d019017d06ee24581bb027105e61e7913c82ef0c5434140b382f205dc05942a18ee61dbc3ae87630afe0a82795c48f0d05395676c8e548a5f14bc002456f83821b5c2b7432f8d9240fc1974eeb8a921b542d44ab98d8e06b455c4aa18d8e1af45504edf80520d3a752c6c11d493ab63009120977715e482944f7805a2eea0edc4f703b5101e30084069d431824825430d861a4402650c49b19410eb624f83ac884f126c2134e7d87b243fa715c9a51f29384636184ae999b1ea43f54589806633341a745158a2a1622701c19308bd1f0e3e1878088b301dc22c814a88a7114c3be4df58d8e3fec2cf4de7836640121dbc51d076e16226ddd01d0ffe2df25f2c06d17c936060268fac9adf011c0248dba9ab30d7c1b64d1787763d72688ceed024d33ee7b386f7805a1bda662c049008e37d2596c13308d22cb265cc87f08d224b2654c6c9066931fe2f68cc4988b1d146e54b7d8d92167a5a1c6c71ff92a3e0d986cb09663d4c80a459d8d92167252bc7ff203926961a0837093230d041b6498f811a0e7a3fdc639026611ac22a40c9811a03223adc0e30b9d1cce5f48eeb20d51cb61748c4505c91c5e4088779231918863618f2a86a7175c16fc6c30886323c588402b9f8200aa13dc193033601e477640f984ae469418091e4816718845cb402ba2d6031c34e904f14b600ac07c82df04f6440c063802b0d3a413c52d80f905be09ec059915905821aac82487dd1da502ce34e904f01f2031c0158a5b13520b7c13d871716fa479417a8131063a06c48dc85d30bde0adc124872d03be0d4c081810f172e3b542218c3301664622396c02b04450d4e2b884990d862df42f78de9114e1aac1a9858304920adc18e81b10e66090404c872d15251cce50b8a1b01361cb661990f7151d0d4e2b886ab14ae101c54983531da91c5e34e904f114e46e4355823d04860aec8d78a110f921dcc3b7875d0ec61c5c2e982c107ca41240fb82471dc63d3451b8c7f03be088a38bc24921ae2e5c8758a8f020643dc51b427b8d3a413c4d486c3093215c412b861104f62df417b863b0e2e1ac42e9810d20f51ac618e85ef056e1ac238bc31d05660b042e985ef0d63092441187610ed619be5cb857f82fa0b6a13dc5d70d4a1aac11e8243057645cc51b857f04f5) (ReplayFast.packedGroup 6 0x203466b886f108a15f434e8829163b360447b4829868a0d0c22d88f3026606a447d8cdb11d60f3c363846909621f347af8f4900f63eb458e882912053eb647d86c708d206a466d88eb079e04cc25887cd1ebe0c046084cd78686335c406c80d092221ba406c80d1f37123c4814f7f8dc61bd402f480d829a21140f5857d0906195c7bf47a1a06a1e844064f338bfa45a21f7c341068a17bc2f688b50e9e23ba0f5c1eb06860fbc1f5c3eb07350fbe248846519b623ac42281eb07de23dc1e681b110de3ccc7a1906f0d6e240c7cd84b09e670fac0f543ef89060fbc1a1839a83d707ac1f4834323b907ae47d884519b623ac1e788f703623ccc43781eb1f5a240c5f48f9b8f9a3d7c2368343068a3e6c1cf4fad86862e36247839a83d7211447b8f3310de23ec1a18f7f03d610be24783a283d70d0c1a2807b073207ac63d88f283d71b1c0d88cdb11d615d41e7809b093e0d041a2813308d22a348078b950f961f4c176908d20f2234c18e86410fbe1bbc0f5842f02062e327bfc8f710de06c447d8cdb11d60f3c1a18345120611b45f487cd1ebe3dfc7cdc07b0bf6234c36788f306022cc27bfccdb11d623ec1e788f710de240c5f487cd10063d7c236834307460c0423c88f30c722cb47c58f5381de17447d94f3381260d0c7f04ef98a9a2692772c341068a3b3e087843a9b030fa41cd4ce98bc2467a66dc58719b5338646986390d9e23ca66dc341068602ac1e34cd781260e8a669c13f21b92df61218b7c873b0fa41ce4ccb87ba0efa664d09520ae08ba3d5c2c521390f5e3d583d682db0c240b64c85857e3ee2630c1ad08d2374225ec46d035a12f2629c0770721314634d8f5a97f313445fc4c4992ae08f44e140ed81da3c6261ec18d1dc92a46204841a8227044c5484c23861e3e6a609c3d10e352f6e1c2836697a72b245308acb14fb12dc53e4bcf9db2471a5e3c4ef068d2f061889070976f3e1401990a89713123c20f4b538bfe0ac25a2c34106c2101c2734b0789de143461d4b0198a614ca570cee31e492a660878a918bfa10f21d6c321075a2eea045c08b20352a360d684690961201e18f85ef0fbd1ec630490a08eb32f6c4e843f980921e2437183f922a10a0e3ac827305063a0a3accdb104da367239ac09b03560c6c24f8fa922ee1ddc8ca87348ea307040868b528e7f17fc7e547358eea1fe43bb87a50e1e090c36481af1fc615d404d84eb076202fc2aa807d0ada3bec1c0471d858e4492389c2f1203d1a462b68ef91efd17ee09882f902bd085636c8c4883d706b42348ffb213611520cbc22b179505c64ec851f13a5001e66d8325064e001c670819702e231820cbc169033a06840c7819718261a4410a873f0e6a1c4c5e0821d190a09942fd8203187a335c0f58b00842b1a44609871317821c742ab816905a22f1c10a471383b22eba348cb450066304c27a8691029a08940b4832506460c5c32b8b2b187a1fa411590428d2305a453886ff1e0a2f1c5e541e5808e332a003cc130d22001c0f28cc88d232e2413b871318c1001e348800716891a46413841319a5001e3488bc109ea05a43a887e90fde30f478287850456001c1a741e58d222f043898c610b6a13d40b480db03ca0d3c7c28b45187a08ac0038f050fd21d420f2c55709ea05a40e6877d0f023c143ec8f270ea22d140338bcb03ca00cc37147518aae1ec438ec21d19091c4e2ab84f502d207348b18ae102d62e24664803300ce3e1406985b30efa1b8c78287d903ca2f2a348c325064e0a2413a8b8921d23182345c31106790e863bb87a5079e15d404d905b01360f3c3bb870f017e01ec1d0466f849239ea333c4a5211117d620291928bab090c1e78dba8193027c06445bd8ec611b431d813120d60be48a091311da230442f985f5105d169e09882d88aa317542b2866682f3026c0bc4543879a2fa229ec311201112de17b8034894f09042bb86c700c60f447fc44858a7a150c27342a189ea13bc27c8ece853f152436a82c30c610a362ff8fea805f00bc0a980828397073c03386e2820b33a4583802d09ea3d9c3c386fd020a017a0c2c1cd1b0106068548f66820b1294253804700922f3a059c42322a100d615b82490bde18ec35c85d7096e1d44403881716ca0a3430f866909d602cc3b382db03021ac42c68507006a1c72059c5d70c761ae412482b7096e205c334866b0bde201c30f84eb0a521d445b2828d006a03bc15080b310261d7414f8b9721ae14340818185020a1ac42b8858d0aa212142d381cb058e3cca0e5c1cb006a2a6454685a30d363e2487b83f5152216f423587d90e2603d22d3c1c10241121623680f5090a14ca059c2b7049202ca25bc7590ec619ba240c46d035a43921e9c0631ea63ea20bdc5e3216d04d609a8483079207ec09ac4b7026a127c24e8499154e0f4c24089e50b4a0d8c1b0849f09361264555890b1212169c24e8aa70d2205ec3458405121624242e8810f1f1217f45578bb708be119420b847b0242049455881bf056631445434bb7828e43e47c14143828e050a2d2c3c906d9120625b849f0936126455584810b492ab608781b50241169604983c907490f4e09a850309fe16946788bd307a6308a2d2c13509fe2edc25b8135079213fc24f84990b4a2ab22d4d0c90cd512de2d484b7079211e48654c5185fe31422d4c5a91d5b))) (q (ReplayFast.packedGroup 6 0x3e6a0b2c08b12060d0c24783ea8117022c43784910116028443740c9884a1152050c0931e91022e1a181eb11ee022c0d4884507e2263a045c08b019223fc35c8305053e00d4449832107de07ac47b81a710021d945f78247104604c40b28343068a1c8c05088ef020e22d41b588f308ee116c35182c120910dae01a88930642032447f83ef0d720c1414f81eb11ee069c411808b0262059439180a111de1f7c3b6834108d61154213843109063b2a0d3c49b093e23cc5ae88ea8117022c0d381eb219e23da045c08b060a0d141a188d30d9e23cc2358133019223fc35c83ef006a224c190829f09361f7c3b6845508ae1e9441181eb11ee059439180a111de3ab41d640a1820612b2045c3450686234c36788f308d604cc18280c911fe1ae41f7803511260c8414f849b0fbe1db422b86970e9207ac47b834111d6022c1ed88fb0142211440a8f72860b0d0c1a2863b19c107ae14f80c911fe1ae41f7803511260c841a18345093206b423681eb095e1f2c3e987df2282338214fc03511260d041a185710aee15e447d8ccb11d507ae2218ee511dd03260b2803511260c845b188f709321af40d6846d1e6623bc06488f3026618e40f584270ffa0a7c47585790fbe1094216872508a90a7e01a834106860f64050836b077e211429485470ae223ec45383d10b4107ae0998f3311de06b424c803511260c84257882d0f96041c3de88b508aa17fc21987db053e15dc47d4165806a224c1a083430132027442288eb07be0282064cb6311ee0d041a183450d9e11e422d90dd0d4a06541e388eb11a60be4236814d0cae0d041a183170e363acc1d48eb881170d041a1857b07ce0efa01ac03503d6336c47580c911ee022c1e58ff711f5022e01a808b02ca07ac437834506860c1436788f30266240c06488f70d7a0c040d6846b1ba23d4c8714305860a03260648034860b00d4045816503d6234c481886f068623dc38d83c9131d07ae827869d202d06de4148931110d059601a809f8686123c1f6839a811700d40db809f011500d60f58165006a11fc2488304830b15540c24305858e0c1489b888119b621cc1e784650a8614f44434543867e21f41a281bf1eb6443c19b869b11060bb415b911108863e2443a447f806a07ac86d880510cd00d60f5816508fe41b41828cdb006a026c48b88d71676150c25b8912806b336c836830508ca00d42a1c46509c6008c59d8261057e22e446588cf11621ae42eb863b05f219ac40f87d308f2120c45f8b2911850afe0df82bf021a3144156403599b6150c8368343068a0c7c01a812b026604c446d88e711ae118c59d86350d32239418086b90bde3e7415b85d7103a205c40587db0c3e15d42948fd111c5150e1a08345093a127c7678904806b41b40d48cdb0db21f5c59d86db0206041c36e85bd167615f417c80351272150c48946dd86820d1421d88d88db7138c26a85e7063e1bbc0c387190ebe1da436d88e7060205740778fb28db73f844a382b71b351b6618f906d03521c8c08385bd16763b9446c84b7124916f677289268afb2cec08381031eea0bb425688d9006a2492256c341068a10ea23fc48f02c90c16182848310a90c16182883308fe216436e8fd1095a218429e8311210a06341008f10895b1b74256906d0e3620fa256c3c91e8511fe23f8b3b10b911fe256883f063a1b1c2328305106606b466d8849079612c43e688031ebe1f4c3e58575093e08a4402883b0b7a17bc43087df08fe190442844ad8d8e11941828833035a336c42483cb09621f4c2ba849f095a2014403883a895b0d141a186cf10a218e42478860860b336c424849f08ca0d0c1a2880510760c7c2be885d0d8617bc18288590aea0f2c25687cb0fb618d460588510c72125443044ad8d8612b42218ee510990c1636e8f71060a3f3c43c88608afb1b645d5416583d62034402883b169215f442e85ef02ca1b6c42a86c319b6212424f84e300460d041a18f711b0220cc428846919a60bb46678307107e09246f48e8507563a1a669c6dd1f992d260b286dd1f9a21842be885d20da21e6176883b006a20fa2bec1650afa44d20b2cb3b19b6212442c8575093e0d0c42e86c1100a20ec43c831f0bde1f6c5a487cb10aa0f2c77282c70e3a413c09283a3109a3dec3698165088643744308829095921e6271802306860d1431a845b10a2190431c883f10c2097c43c486b9066334c428480d83d620347b8886a99af335c49c86c71281335e36086c3126921ae0dc910f10d53046049822690d7138c26a83450bce1062406c1eb1e92203443549319f5a24f2406d04520da01ec7e5880d126230445e088e698232fa43e68f5f18220bb438e4c1198222cc466b49319f9620140d481310e360bd449884691662403c38c8f5f0ec61f3487584b1118e1b0c2be9135119524c61a18345178224c4827869908b5203640281a920da01ec46f88c3178224f440685fb0e321d8c7f0c24917dd3f2e1a18ff090d741b4402886710d63f2c59d88829f972f0425b8886928b2514471871b12693eb623489309b030d0c1a28c7a99af236c09590dc90f31b4c183918505cd2036836880c905320a4235846d125520a643e846710f12036402880d10fa21ac4338467096e21e444190dd0312443a406c46b08da24ac46f88c321ba12dc0c4910f127107ae1a181eb0d4a) (q (ReplayFast.packedGroup 6 0x6a44c9434583ae194c1754343835606a442143418af61b541ee838e860f20e4421885f107a44fc425409f8d92400a011c023013d0b2e1e88c308387090469241b7859214f2064c54d0419028604d83cd1fca462a045c02d22ad00d624f803481031b0c5b440358af22d9a011cee501020d140508341060e3ebc43e84190836112c2e880ef127a0c0401a8935004606dc495808b0e3e207c1e383a8811704cc36a83df02ba022c0d482cb03862152011c34101020c1c7d78035126a112c49e80a110fa0c041a2841b01de10642e884e300460d0c367845b11be09847e288c304922fbc3b3875516ca0acc2a48f8c806b0d0404083071f5e112c49e8035014221f4201849d09c6008c1a18345085a1aec06486cf08b6237c13086351f8a230c2fb897281930d0404083071f5e112c49e86bb085a028443e8301068a10642e88035080612740db892b026618e47c5881f102e1db406487da860f100c21385ed06821274050808109c613541a2841907de17442f3887d1b0224ac4d285290a9624d466b842d060e022c0d582fb0576246c8e54307837e0b1c7a78fa511860bb41838de911bd109e1a083ef12710d0620180a10102138c26a834508863be44418419083603bc2f38d81125e10cc0998341084e1b2c2d28c6088ef11a40d686bd21f5112e0408ce8880702840408343068a21d420c841b0ba203bc1f7891d035a100c2f0892708da1af418090fb12321b3c46c9181218e3f1412488bc8807028443a83ef123a06b41a28081083603bc20c84e309aa24942f386c31b022464099846908063744219c2fb084f2f0404544258da61a2a201c3410b490fbe1a280810832138c26a81c11eba206c2f343e78aea1752050c08101410b9e15a9142851b1d146e1408181020d041cc836c810302042548ee5051a110c173842710e90b9e146860d09260f9a146cef9051a138c26a83451106124c2f39038851b020423284e300460a3412f82e71e1621744d28f4f0a96022c4a082fb17e50b9e271802304be088c161873f03fe049420b862e851b3be420182b3010206b414684a908ca0d0c1a283ef0d9e24bc0998991134a3dec09283c90a960b9c0778cd7128e0c046e8440384460a344d2820308061c74219440386820d1473d8e911d263e5c21180db0b7640ec1ff43ef91ca0bd41f7428d8446138c011834508060b3459d8425083a18bc07e81ff1ef60a3412f836b05d6123c18b4425859a105c092440385da0fbe04084a9044611944c889a50792080c2a5812519ae03bc07e83ef110606b46e8813308f224ba1f7cee5010212a4232844310ea06b46e88425026611ec48c408188ca120c01a8ee5123a1274247893d08f224ac31c808105da0fbc49c85ed0d723f047ce8935102e10b43ed43ef81020bb424184791256124443e848f127a088c2328b3b059a022c35f845701de105c1ef862f1ebe07fc3b8828d231a0ad446140818906124443e84791256123c772891d08ee100c019808108960fae3db8348810300cc1f78069127a18341a487870e0e0fac07788210352020223bc483091e24f4248830110f9115e166812488670bec045403586360c8401a88a288631b2411f85a0885b15d42bb890b19b6228a212c479123a109448c43e789c6135407e83e6884f24742478479124e24641808425924e06b43068345084a10740778820884b138c54b440386820d146b984231ae90fbe1a08343068a3ac42118eb687d7138c26a83e7868a179c20e43df835604cc0ae43c78c721afc335413d827a0b8a1d6c49d0936100a1d4cb3b011505ce248809301fa05ca182c41d0cf2106a14fc417074507be27a8f66813f0d041b8854b0a9a14a44c883c9068a0fa41f683d919ae027c49a890f10b225048c581b10f9e202c0f7915f118e1d3c49082bb01a107be1a083710a9626441f483c901160c1438e416589ea15a47948f66813f0d041b8854d0a9626441f48cd707b20fb429483c9013e05940f78035106e225c14f88a283df0d0404f8e611a5a01241b8854d0a9626441f48cd707b20fb429483c9075207bc4248855235215d40d98b428753244c49c85751bcd07be0b28341013e3984696804913220f641f483710a520ea448581ef057245da1d4c02d1f4e13e48ab41ef9216228c461917703de0acc85a41658682027c7308d2d00920dc42a6854b13220fa466b83d907da14a41e485770b421fdc40583a9094e0594485893901160aec8bb43a990ba3da41d484f90c39059629484a71272138c3a28dcb040614f449e8f790bae39b204fc34106e215342a5899107d2335c1ec83ed0a520f240b288a7013e215412088a2813f027c253806311561f3c40583ad0bd217b48b4889a875b189430e82b30a7a175c457409f8932212442e88370aea0c841d483ad20ca027c5e08860875b1f3c3e587d110161fe42cd86250cb20acc29e8860875317a42f691691099059601a824310ba21540d990750f9e202c8af816510750dae35186990c590c16187831106062514440429f80c615d47fc41eb889a2c920d3c5131081059616090b8813f1194236846710d5022e0b2808b013e240a0b2c34303d62c74045890303d6360447981a700f600d40b288fb112621145ac8469012621ba0f5c1a700f6059447d8845006a224c23281eb16b223da0f5c08b0912240a0d3cf490116) (ReplayFast.packedGroup 6 0x7546424095842616e2018c0c5012a075c0ea8031046a065489c86a505d6237435590f31182063405588f501a20c44887893b096e24da055c4fb018a00c4055809512121a24429842d1266124c0bc409580620754645809481a3075489c8235015f1a74849409581a20a643638031015e0f240ea8235012a0a0c12184fb0926307a141c1d7006244e435281d5046a065417586ab21e6066c04a80d1065602bc41c828303ae0bac41e83c905ae217c14b83079062024c8dc42d783ae0bac41e81d308660882169c7c3068d082e0e981d50415034601880af0792074c0ea91390d560b4c42181b1061a0acc8b3820911fa14a41b480d121ce23b2169c2d300610a66018842d10ae44e434e8299209e23e214cc0310a8e44e42a1842d015e0f241d882f305e2250c881887e815f00c424380af0d120f9c2a183cd085a215a057c487006202bc0eb81d50d1244e478182350d5615c434e86a510ae02540ca819b21e60bac82786c7108606cc41e883909320a0c14c843310be0c1c15a8ff508ce0b5a14bc63b03660c7c24c813117d211b43e58ff50ec61bbc14b82da886706cc18f831510620ad412481311fea30cc234884b05af43dc4274299863e075c0ea8e811c620a64704428385da10cc14140af83a6138c01880af22721aac879869d05ae413c45943b3887e22ea16bc0312272075478180af090e0b4c47c81d70d4a08d40ca82eb11a21b1c18682491c4e0acc18f819b012a15c435581b109320b3447e85ef0d6237a416b88f1186643dc476430d83aa074c10242d3a2721a7482740af890e06c40578499006202ac0ea830d0766090c2a4823b202a14ec89c82350d5615c404a90f305a622da2a4c031090e0c341d9824303ae38ec1688e1a8767074c2a1842d09c60ec604d81b103a6075489c82350d5615c43528195033643cc46283b1056608121d8c6cb06361f247fa877708ca1e941d983b106a20dd421f8461123e24b42fb810719410c360188487061a151e0eb81d522723c0c11a86a5233a23822a1c0ab03aa3c0c486430d836202ac0eb824309f6402c80a853b11aa0d14483846908ce21c418689148a77119412183a089f7074c271c2ed0441121e06280310156242421689330aea127c0eb81d50d1244e411a885307ce1aac34e86a5012a065487982eb11822374169904f11e90b4e18f81d703aa090c36481af1c76386c6fb829985a60b5414c829b1edd10b60ea8f0287cf031401880ab07ce06f60de885287cf031401880ab05b30f441e789088507210c41e82f1106108ee5f9900b037b0f2c423417788da402a0afc59d0ffe45d209ec1af07cd02ae055858704750316018913903aa08d40c6869d1df900c67e081bd027a00c40bb8862806304f4256888d026210b444881ab114a1b2417d848706621ddc3e9871f20022284018815f17e63fec03d80c5106900c609e803120022284077842d11220bec0de88a503ae074c0aa821f106a05e41e8889507b22db210fc08d237100c6216889105f606ac45286c9090e0cc43ba87f90ede1d8c3b98755027a12b444681310cae0a0c84b82db05160a3c16c86350d1e156427d803100ce087c10b88a10e863c1438287e917e22cac1e88b7c895b075c1858fba850710b444882fb03562294364848706621ddc38f8fbf049222240eb81d508ca04f40de810d1f6a0ac210fc42d11220bec0d588a50d92121c19887770e3e3efc232813d037a1b4433d413d837a10b444888ad027a218c0d582ff09c61ddc3b7871f0ec612b444e8345111a0c5c5f7821f01de09dc14144ad885a22440d584e30ee2200c3bb876d0e3e1dcc3ae848705fe0754099846b0c720f1c7ce815d08aa22a413b83f50e7e2a6444490d71131087e216889105fe06ac098815b00f6087a243c42d1122075415d82b511521cfc444413d812622b42168891027a223417988a5018e20d40dd88a117e611942338c6d113906f645281bd115a1744216889109ca075c26b81d50bce0bf425688a10dae121c43181ab09c61dbc3b8876310060f1c44e834508ea223425d8bef0492062c5a98888878f11ac1e344ad885a224445682fd0ba206cc2568863027a223431d84e30ee2200c7c5846508ce227409f80932059138e216889105fa075c0ea881305660ad47dc8888827b075c184813c895b10b444888ad05fa3ff441a84ad111a0d1444e847722e603bc26ac2b3024912b6046814d085a0b3c18b821e837b10b444888a50d9206f425684af10c606ac22d830b111a400445085d103a6075426a88a904170b342a6820a89ab10b444881d703aa0aec19887730eaa202c58888990f6244ac44480ef16c912be18a845a895b10b444881d705da3eec177888c837b2294216889103ae0624324888d0382228417781bd036a218a0dec1d703121924446842d112206f441a8bf304860f442348713113a1ddc3238be1222e1e948238894892701ec8dc447f8622116e0e9822088970c3c219c1d3182110b60eb81d5085a3214444442d967610b419e888d03ae22a41638249096e0adc73d8311115910b619e888d05ea0bdc4568f7110c50a0e0eb81d30506379219ec1d706060b8c0c482e50d320cf21a2c149068903161e580c51129109e3618c9c8807008c2f086a30a7618aa1f7c1b3079615d404f43dd806e33041a743a98aae33ca1c7c1ad0356))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac257883108d2012e5928f091dfd007e00d80350d8e1264018857708b60bb4190801f108e012c11f823b151e40540d98dbb08ce196c3bb876f109e1f6c3d285e917760d4421491051095012e421844b1062012c38d883c803f00d400d80f103621b1c018806d0596026412085770b3e1ff438780c1004e1fd47b187a51bea11b422d82ed182e007c079406d80da00c4236849316b101b601882410aee026436380f3030a40ac0188241013215dc0d881850e9608c47b985630aca1b1c24c806d0f4e1c4406080bf008e071a036c031048202642bb81850e9608c47b985630aca1b1c24c83210392401c5a6806d009a08440e3909516b21c24233865b0fb641fc2f985f1034d0846018874b1ee6401c0368241013215dc118850d0ac6159436384990642072438984670cb62c9483f87df0f2a17ac3f141c78ed2116c176803106420724013875914e218ec37f87df00d602520c2c56303621f4c38787a5223a030405f8027200e01a45fb40f388b621c418788e881e300c400d82410aee00d404c86c70932116c17683211ffa3d6489e823b151e405414c85650cb61ddc3b787750fb61c3c7b187f90a221f547b98431004e019c3078700806b00c400d845b05da03c404c8185006a03cc47a4035830a00c40788099003600d422d82ed037603cc4364185806a061422d830f10f506160c28031003600d4114858b09ba418c018857708b6221435d83030c2e21a436f84a10646116c17684e509c221dc32a86b50bd2429c0558864830b00d422d8185062640bc43d4185806a116c0e38185062a21c20e3c45b062a21ea0c2c03101e2026400d8241006a116c176848d10da1b2489e872f00f61ddc3d2900706ea12241ce40f1860e00d6018801b0b1615dc0788035108e214c41e900110be1aec0c282d7029906160e380ab107212dc887885a829b04c4018809d093e116c17681d703aa0d0c42183330eee1dbc5ef8f632282040c11885e9053a0ac441c403588b600d4188801b029a400447a414d8062026422d82ed01e500d600d80f1029a00d48228908806b00d4822893a806b00c41208035208a23720a6c0f1029a0c5c22d40f3892644f2078c01b08b60bb401880f101e609040d48303095a24ec48089150d921cbc1f48483074103ce22d830b10bd03c600d86bb068a0b3c01885770b16116c176832106060b5c1a180f1108e213c421849f013a04cc31c846b20d20ccc3d085650eee1dbc3b687a51ec61f6c7f78bbb045e143c07940f18d760d140a6845b05da03c4232829708d623c4483872f07d20e82078c2cf01e22c1447a40f38b6e10b2078c03101321aec2bb845b05da07247ac913d0e5e158c03e807f0eee1dbc38f870f1ec603c43ea8f730462011c00784be80970d1442784690266116c1768303095a210c42f86cb1fea438c1408c60806b124c025401b9f82006a00fd12d177608bc5928cf90f39006e00d845b10ae007c43f8035061e0b5a01ac45b006a0c3c47c4035926612bc4a186bd08b60bb4018900b181e119c03d82131259007e0188857003624cc486845b05da00d400f894308fe23e436590152016303c3bb846500f61e94808912c803f116c176846d201623e4181801e806b116c16b83110606250c00fc71b11c1006e00f80310452006c05681bb07e613744869001128600d416b833f067a0b2415e88e1127e12dc46240359286215c43f81a9093e00c404c84a106421394010801f09c2061419181c70dbe0cf4470863b0262185c496814b0caa069435a81030bd2061c01a87690d72175449f84b91189012e09881a9093e00c404c845b05da0c840e480bf0e4e1c243858f630ec61e7c7af822f18ee2fbc89685fb02b60844025824d08d603cc3748797164906164a1885710fe06a40188579093e116c1768321062e23e41a286bf050624b460787770ede1dc431c846b00fa01fc38f876d0f4a3d8c40187db0cd619b40788ed120662eec63b85110b5e06120dec2d903791d3e31581208e9301545c147398d76175c15d866920ce45d2205c5df08161062392c0a900491c8e20290f708f6460a389c3d103623f9a36ec05900491b6e23a84bb031643da29cc0c1017e0124013806900be2aa404141a78e72069a29bc539098214da36cc02900bd1b5628e8f948d9f0aec52791428047008c86f4485804612120bdc02302f5050e01181428bf3008c2fc46978046344213dc02304f5160e01185828d17008c897458180461602324c02321f1191e01190d08b0b008c2c246438046190a088c023022118ae0118eec8c4b008c777402580460092273c02309cd04e60e081388bef12447cf45d585ee43aa2dec59722a50f1e17f83c6886315dc21843d383660f4a2d2c0a71bd510fe272843e8b3b06bc7d4459b8d962a822c3c135170115f609a8afa8ae304d465f455b826a32f22acc1351771152609a8b3e8a8f04d46614543826a329229dc135196d147e09a8cc689f704d465d44e3804608a40188fc6890f06b46e8443f8c0646f2219c6bd1e6110b60e7855a87cf0c7c61943b185de147a16ec0a91d990b5e01882d7047a090447c42d7a3b200c214cd0151eca08c214bc29908da0a5a14cc87708ce21ea14bc46b12510a0e35f872f17d620c204ac2db012a0b72103c54d040d084e09f847d2059034677884b0818b06e484840ab83ae) (q (ReplayFast.packedGroup 6 0x1c848918ade803f007c7bb41e38a320d9a0edc42304161e3c8a541c983c6325c1368c6e837b080c5ee401f803e0784100852e803f007c0de8745000a13345d384ef068e1dfc37385330b2a2f5200fd17b040e007c20a8629037a1d145cf8bd5177e2f140e484f5068e1df43c087891e4e082c5da81db06762b545fc421196062b8c57f820b88463d2a103c01f082a06f41038745173e2f545da8b23177e2f147c2842308a5081e23283690749078e13a828518bd071e05c8180826b2bac13a8b168253128c252812916be04d45c340f38e8a2f6200fc745040e007c0de8bd9173e2f545b084f3038e07340e480f303c6457439441db88ca076a079cbd917aa197c0e384f308ca082c5da8369074a03cc26f833a841707240e685131e75081e0778f4683c711942898bb503b70da41cd41c98aae2e8a0e3c5ad0b6631a45df401f800a06f40e380d30e8a2f5432f801f1789071e00280d322762f620e2c95b12a6119c4aa41bd84062f748bd418b8e8a2f120c2c53f09cd057e802881882b301147bf414d8366110c2f686ce826f321c5e2828519c504d66688289177d04a60948b9b16c209d45b84129961631bc1398bd881e7107c634841881a713b42788bd88153029405486488157034c1ff406b89fe18a4491401f8c2a0d1c3c1877f0fe61b9c415401b8036007c1f1903c806b075c0ea8128804344540ed401f83a6075410480ab10ae03cc18682b308b60bb4035885b058e210c8ba87750ff21dcc405876f0042007c36080310aee14a401a815f086204d416082b310b600c419081c9107217bc0f187db0c3e01842a985b10bb23ef2079c30d015601ac42d845b05ae0af441c83110606217c25b883c80d702ac01081d71f8a2cec41c82d701e60b3403540ab83ae0754105813701562324094c2c11f7102ae055802102b204a2055c159026e008422d8311029a175c05588cc829b075c0e98e451b9e099c0a64159826e00c416b82410156231209bc20b08b600c409b8159048224fc1888303128612dc4704159826e0084079814d858e01aa079c01f03ae074c079413780420b5c094c03505ae0084891801e81e70a54722827f1b81007e0eb81d303aa007a01ac1d703a600d2035c1d703a639446e182751c6d0086010806b05ae116c27284d70622179c164820680d703cc00d857b00d503ce1a0801a80d70f8c03540bf81260712010c0210036074c1ec80a18e8a371a04ac1b1017d01b636385a080430f2427284d7004215bc82c85e680430f2400d80210af63bac03540218792006c22d84e509ae0084499820b127e179c361867907360e941c1807b095a24b4470813708b60bb4188831511f221fc65c8ba08043074c0ea8209006215dc09a83c90ba2006c22d82ed09ca075c01084d703aa14a42a685e70cf201b41e889370d820e6c1d2838300f612b449488dd0c8204dc3588311062a230447a887b0f620aec84b80ef14f101b60188577026a0f2400d845b05da0c840eb81d510a6216c363839b0706213c256883d0c821ac441c87b1109617b4221815880d7139426b84e90bcd00d668790ef1a45007e6f88db904ea37f200dc035003e006c7e0890d079a2c144994035803e3f0442b401f80360f240de801f108e00d4800885e806b00c42bb858b0d7604a416b812903ae417c7ec90cf10621a640c4814d05d620f200fc0310aee04d41e48241079e400448a86bb003e04a4474401f88b60bb4397876f2002245400f856f1221007e0eb81d51fb2433c34d86990312062c15882eb116e42ac46a401b88b60bb4018801b0aee00d400f806d04820264050806b1eb244f480a82990eee1dbc3ba870f1ec61fe43ea8f73012a10c2050c1b10132090436385770f4e1e7c3a687110fea3dcc11880c1017e43c42d08095808e009c2ab84eb0ada1fbc37d805e80d7006c00f806d030a00d40d8803104821b1c24c8577200e2d34079806b1bea2d0c2278451042501ae018822f06ee0de404c8241039202547b6871316b22cd43e58027009213ac28587bd0ada3cec3f4863d00d60fe422a4095806208bc0d8824108d2113c2288095212a071c38687d120e902560d880310132090436384990aee116c17683210422129c83a80a109d61f2c01380491ec61d8c3ed8759012a08c2108c3510d8e126401885770642075c0ea823b0b423c343fe87f50bd210a45ef8f6302060844118423b89d6142c77087e90fde1fac3c487050dce29c429a800108860d62117c3790362026412086c70aee3dcc664874b1ec61f4c38787f5151a030487885a1004e13ac845421386a200c412085770642075c0ea87470b3e423c3fe85e908522f7c0818211853a0ac41d941c7836200c404c82410d8e12642bb8321212a1c9c384842b1ec61f6c118829d034d03ce036801b003e0614803803500620904363857701e61d2c3fe8f7321e21684275804a830b061422d40f38062116c0798185922a0c4447440f383620264120870f017e030401386c70fa612c403184990642401c5a6806901e610ac0c3815108e610043e340f3813209042bb80f30fea3d8c7b98231164a1e2c7a540f3848215dc87885a107021e2c8a8406d803e116c42f806d0622210a078c405087501b600f885f108e00d4018801b0aee116c176823f047640540d98dbb0eee1dbc3ba87a51ec61fe4896822f0862) (ReplayFast.packedGroup 6 0xa9213dc07904f61b72072c0e504bd154e07e81248aa31d146eb453587b20e7a299c18d1fd914c61b180588a5f3e3c4f18e488a373d042928e2a8a2f0fac224450f805a00dc684446388d6268a1dfc583077d0cd665483351d4a2b220d3c423034d03ee07d8faa8883118c22089ad079e2ac2220c3cb07a226721aec35d088113f63a28dc4868f1aac1a344ed899e3f4a231c9b115960f3455a40e581ca118a274cdc51b922b146e044e587ee3852246c54f09190ac62ae82b089c300dc0198d5c89bb181c3048bdb0595135e7208e7704ee3652266c9e712ae0f344f844cb8b060f1223dc41f083a11d420742e18aaa0b821bcc4a906f1102e23d840a804744e401143f780660fda257c4af0b010f762578584845f1b041ee41c98c9e07220a3c147045d12e61e790068217042c2d242638b96098a10fc21f003512be344801a895b127486644a7879e1cd20c0c02d030105962ab8164894b1b042a8416f836a05ba251c55705c112862da882e892f39ac70f873d1ac912361cf839108f20e92244c48905fa1232088c2ad055604421fcc345062d0aa61fc81d50551124e3a28dda891b0c044ee448993ea0bec54e433f867e2a72240c5d713e511fe1858ee3060911ce1b18f6a88c703a40694245808e1434122445d88ba0bec17a8a6c88bb277417789d488ab27d44e684b713a9114e52089ff147e12dc50743b1876244a2228c6250879113e3a28ddc86270c4c06c426d84da139a225c6a50d0110b68aa8f3485c313d437585688327064c03c811084c70b84074826285cb0ba40a0812d05c9027604e857e80ab0154087836687af0f5c1a5442b86c60092214c049008e381a200c5170c150ffe01b8d7a87f30b2c15643f5859641221f9c0bd19f5013e0df83231e9e3dec02743e382ea10721eec6c30d722b2a1d9c4f909fa13d46f7431185d61934188413589fe04d42f3404f8a36013a1cec9e1056e27221bcc4cb08da119c4f643778d561a7431640ed81da3c921acc64d05d50d1e351856105950d163298f4486871a8c2b04341870e0f0a19fc5d71535030e0c781a101850cf67e4833b95c23c62199c48f07490b665648a7d14c10b5e33982d6814f029c16c43138cce1814273427f84fe2a6a047c5ef056e1882020c08f00810c4632884e6861b02dc67d4307816e018216cc64902410b5e33b80d88597181c30184e68593105c1d2414382861182158c55f01b10a962f284e68347068c762400b9dbe0f743c3800b0dfa1b6214ec6f70ef50a660238ce4852f0384096428f89de30ea142c0e100490a0e32f86651cbd0a067c88bf084ff0adc529427580f20092139c6af0d4218b2136cf570721072e5f881cb0dfd04b6096825e84cf155c348423b9dc6409c5af422f87161172109c145042305040124207804e3c8a0f4c18d20a9074600e81471e36118a0e4c4051885071e1da8fc8837b00b40e341a5996a01820d1cdaf1aaa3ad42c886fd0f0e20646aa419f89da3bca0ccc63b05f21202002c0050e91064600286d4831700147f44137800a468a09ac0050b7d013e002804e825b00142e440e7800a039a094c0051e0d041600285aa81bb001406e40d9800a1ad2069c005034902ce098863b0b51017617f8ff480b704cc630401f89ea02dc6574005833e06447bb8005037a0482002c18b0252007c06c800517b22efc56f84f9005a0d3c3be87870f061e243d686fd0f72082c02d4005833e064409080ef003e017417680d3045e00e427e834f0efa1e0c3c487b9000a33441478b17084602cc7cb87530092111c361880906b2143c30f400589fa00e41a787830f721df43c48f77020a2bfc1088f970c2a0804002410589fa03ce01c8d07069d03663a2820681af185461b405d80ba007e00f8105082e45ea02ec0d700ba03ca06bc0d700ba1d145d840d7850a01740968129026e2b7c27b87830f721e1c37e877d0f5a1e24016916100b72b442d9801f092e1c8413380491f2e0ffc1ab844700b6184c06b80d901360f340d88fd5096104b602e8129177e33441428c828253007c08283f50822104c094405d81a604b45758135000a14bc2668f77037a034c5b8802909de206402e8c28825b3ddc10186a703320ba40968005099a3ddc0d18c25162e20640fe8cff0efa2ffc77a81e921ea16b4149825c83473ddc35685c5054a0f9412e412d826a04b41438c0d094612947bb81bd03462d7c09a812d050e324c64185b3000a13340f4877d10322bd20d1c0d318be0a1c5b8413584063dda007c067039e011c00740d3845e007c08280d304e209bc13681350346105c5ba413597362f6409a8bdc8347068c101801f047604120d1c01f020a105c0d140d38322067c2988247045e07240698b7503a21d145b041d18406068a069c1d1045e007c082841301a61d141098c75175a036c0ff8af1043a31f45f38b39181230b4023802700ce003e0078196842708bc00f8105082e034c3a2813504062f141018adf003e04142098bbf005a13dc3be87870f5a1bf456291610e4104d6640820317b1034e12380d304ea007c082841718b200142668cff0de204d2069cbdd178a007c082841717ba2f6400280d315be133430a85350fca1e1427b41c9845e31cc10981c91762080c096421384262de2133cbbf08461c8211dc41716c108be1598f768427007c20b8104840f))) (q (ReplayFast.packedGroup 6 0x3cac07c41a1843a077c2418413072e001c0d082711e56095a138c02b14b6006c2eb8ec10e4a043c18981d3868610f20d0c413072e077c00d81a1040618ca0d0c37706d618bc2b085f90b9e1212003c07b06460ca435786b3064a1aa43888fc102d610c43a28adb03a6087425d827103420e5c33e856107e2104c2e7800704e6077c2738a5b02e214fc2d443f1985e31546138c01189e30d427c82d10cc2099a0d0c4310342063c1f8902284e310c43508fff0d4201ec3a28adb043a1c44354867f097605ac7e0832506520c8c393825704e205c432f44bb831e10c43508167097509c603d874515b608740b5871104e110c621885bf843a2eba218c4311f821c440ce86af06520c8c2df8baf0826001c21e82730e4b031c4d48ed50886296a139c273040645122dfc07b02d61c943888c5488632ebc03d816b1f821c4435483250d420c9c1948323043a19fc04687270ba626a412b827108da1cd404985bf08622532138cceb18c609c46444735864a0ca4191846d0e6a1f9c32fcc950cbe324239ac1730b051c9e62a8725984e09c461745a98b523252390c203175d1c467e08baf0e22080c3f6471384ca309a388c08d064e1cec388868582d20c9419383290646174c342822b183a301460c8595049229bc11e8bfc8d0b0c9c19183290ba605a4389824915ce31ac63384eb0b2a1a12389c32506520c8c5088edb140d1c460b48c470c7f2b94627804709d6022a2bfc57f1d3a3a5c32f8e9a84a318fc12890ae84ab0b8c83e82550e07139c37fc1f7059510e60da85f6854f084c7d0412d8d360a9c09642e585ca10e2278cf9314b5064e0c98347055d03ce27880f2830306043a28dd48303060410e8e8f1ada391471485571a6a009c05b8bf10dfe1c1c78287f1032e2fb46ff81ff1d19128e2ca8b0683033a0c0c08d6d007a128c746850103fe1c0c73f8e451c5237fc11591250e220cb47478fc10e26287c2cb8e888e2706046b684a31d1a3f0472281ff0a023a0c01e8711012602341cc868301f11c463818e7f0b9609e46ce44a39c8a3a3c2ca84a31c51060669a81811d1d1c2e05b84f519f51c0e74782031d1a34d40168702830338a47228067016e0602381ce45051f1654275828f098e45b2041c0670e821c0c79389d101060be459544bd8c760be425e4709862a05ca380c3d907491bee313842b881210aa378c6c50c3d1ba62b082a48dbf1f0c1a744e59c9e13946b144318492317210cc557043108fe11f8a570861112e34e844a8dbb0dd425c46db88ea101436d84bb0d46420a331d1871b99147628e8d168507198c1418e788b8f39c43308e72886f10dc29085c70c151b66346861e8da32f3c72a467d8da219f20c0c4f503011b5663d814a83ab075402b802481d31714074414182823e042f346cf8bc23caa35ac2b50576299a1c5c47907160e8a358c0eb07451ab634d86a3211a105c33e46a7a2463832091c62b0c92048a131ca65139a11ac52f40e584c60392320c5ef12e917ae101822088a317ac6934409803a102422845b38a9a0dca2d8c5b31e5e0f442d8412d8c8204b213bcdfd1b0a09dc6f8469193c2277422189da8d1334c4340d1231bf901e67bd853300f119de24c849d093e2a9a32cc47921a519567268e4b09563922302c4ef187108461718737042116b62a6862e8b57181432a4285895216b20ebc1d70509157635c8658848b1654122400f804e003a256c2fd0e710c7e18f84ac851f00b4147434199360832052c3d9014a0d021afc55d13e627ec23389ee8673080c1b940a586be029219bc339187a0cda2d2c94d13ae0f444ea44cd899a16941e884cd0b5616922aec55d08da11a4563467383260ab212ec20106e503a612f825d01d23e82336c2c12139167e120897e83eb1a6c2cf411583ea045416e46678362446232ac36108710cbe347832e827704ec03c45838486478a1e2c5830785029605283c48c830c9412d4341804a02941a045b38b66265212bc257133d18f61ee82590c4102be11a80af046d16ce2d98992815b014405644358bde110c08384350f66109a2c2c585004918963a28ba48c43138c11a461d8e8a34522aec55d1599185e0f880248c2b26ac4d68977096e26122bcc7451a1d03e607c85788c2702440124609805a00dc6824607801206022f9c7451b9d17c601f81fd0b9517ae69182711a6117666f882711bf9172e11b83dd046a1aac35284e301c21d6a2e4cb9d06e1029e6f991231a4d028e11a818d0336028c05345bf86460c940b843b180d206020b8c17113b20ec22d9c3cb07a226322d8c3cf150d16be2bb87de86f30f441bc45ad845e1af43638ace814b029439241419f76447c0a091c48b570f2c4a843b980ce060213ac35f07720ed413a45a98c2a323226dd0e91dce172c55944598e8a3782189c10f087a0b9634d86a30d560c4a084cee704be042409040eb81d61162072c0e504ba136c0c540e585d20b940ca84db01c916962668955079e27922cfc6a30d561abc189405380a62a8a2c8c6c3191e1b0c30e458b806e00b4685427f84fe0ad415d8a628b0b18ac02c42cb85963faa0f4c0a903d115ae3c8856a8b033c846b8457f9d563abc3318ea88af7397c72e865f1cb115e68ef8997129d15be3a28dde8adb00cc88545698aae442a0c9c19b0325157e04990ec8abb11ac56142a58bbe) (q (ReplayFast.packedGroup 6 0xb5a09ac0070269001600380048323001c0c8418b800e062a09bc007026d039e00380e68253001c0944105800e041206ec00701b9036600380d881a7001c06941cda1ee101470141cb88da06b45f48f610bf50706024808a837b0b142ff86d71f5e07043d584170c59067607e8aac8027004c00e862080bb11b402e418f896a107a088c01504a604420b5c35d078905a6149817482cb12dc4fb40c39a1636bc6c880c303b636b2061cdaf09ea3d9c3c386fd005a1d146bf81ff22c2361a05ac3210b5d02560f88620811b090404c8094800f02340b4863f000d023600385290d661a84046807b02d6168c0638684811b001c0b484ef011a2d540f28b0c811b05a4003915b0945003e17a897e800f003c06180071832089403d816b175e023405a4007801e311c0b28007031e080c113418f985e059461591630e25059639081648187003c06180070449030e0078221001e063c1018c8d171e030c03d816b04de319a0c7c00f031e030c03d816b033a2ddc638826918b906760b4822b033a2dcc1378c5a833b05a4193832906460cb413c89fd052a2dba0c7c00f02cb2dac61782791855030e112800f8496003c0618bae816b080c60280b5180d030e101819d031e047a05ac169064e0ca419182951f82174a007c0b50496003c31240b582d2001c125800f165e313c8b18c27040630ac14a8c0115ca011c0e584f50aae16e403381bd00662b4c176826b0186315405a841702ca073462041cb83ce2f2a061c281049a072a007c0070186458c0b4832706520c8c14b82031f82174c153822d001e0a5415a8c0515ce08ac05b8960801f05a462d8c07001e2bba153c169166e2cca14bc0070445092e623829700660a9a0cbc6e5032d003e125800e8557031c27842a782d20c941918cef183213d40cb87431e0a1c143f48a71228e2caa14bc5bf169d08fe063897a845b05a45cc8c6a839b05a411681cd064a0c641938323047e292416a824d1e1a1b8c32e8efe840f0c1c5548206851f359c05c8e66850702340254273816e02f46bc427188863842133c55704c109963758b2a84c3165c88542318aee08c212fc6870db1079e77b81e68227044c78c825e84b7458c14b425588b60a9a122c4f51e6d07ee0169160828b051417541f58366031c33341d99ea20cd20d0c2ab0ce506162f086cc82831d1414840c18a8a0612036c0c11eaa01b2096c5e30a8218ba051cd0d1b3236dc27a80a3061a3582051c7451b0604b46db84f5069e1e0479380a3043a36cc6c68db10aae29ec1cc8db4825b00b468640a39a1a36dc6cc85970145039627786071ed1037e27a842c814713d4016916d0aae3632043c46d08c501be2bd82830b8d012e10e871d0095016620486a30d5615840fa404b809607f47e0803b00de07ec02c406f809607f410181df1f82087400d8007058203f408d811d059a03dc05181370c9201bc1228f3906e20b740ec86e101ca0012037c0071e56123c0a0841506e60dc41ca86d50009012e037865701be08740258e5d1c2e0ea4693404b80de087435680871ef6447c8c09049082e105480085e10cae024c06f8fc100363cb422e80890c92010c096804b072a19544bd837307a207fc6fb91231a55012e02581a0825b04b4721404b80960324694404b809638f470e82d109ea099a025c44d0096384c3d789e88097113427a804a834339341328e3e80df022404980df043a006c32480431ef606840b8806f05c509167bc86491f02010c0b881a19a4e3974064c4f50115021e10e80df010e032471c821d1cbe09ac723408783420874795806f81c200ec03790e904c205c4043843e80df077c10e801b1ef601ba0d0c21d03423dec17141a1843a3cac0d041fb81ee1882096c2651c9d037e0448fc100b2006c01d81fb025a065406f8617046907ee00d8fc100b2063411a81f10c9104b600d8fc100b200ec3158007025a034a0edc02d051d076622880a7224617620d0c09302e104b607b84e280b308740ec80ef00b2091c07081a105660b341608a5b0056174c39d817509b604b47c48f2b1daa095c07c90d70bae2f5c14841a1819201620b3c08903ad032607081df043a006c01d8f7b00de098412d8089087d01be17482550c9a3b9a02cc1df043a059c049806f0192076c0ff8271048a10542948a5b003600ec7dc853301ee174c0d08073072a18ac01281fb00b226a41a88363086a3b520d0c271048a00ac1cd801b0a7e0da40d080f90c861ba2138cfb909e10916341857f04ad076e03781df003608341b98371072a2e741a39048819301bc7e280c88297277c2c1894e819315342e480c880df059c0378139135101be10181fd0566024c0b381df043a0764003807b01de046c16682c1023a296c09b827100de037408281db1f761a0c0a5841518f60e5419c41db8ba6296c12b80f903b6175c76c81411c6a40347648e0f1d8e355c2c1824484e309c412b80f90bae0a443ab87550e3e1dcc3e489df08da0582138c4a91f761a0c79685d105221d5c3aa871f0ee61f244ef8a6f071e04c40ad406f843a059c04982c10ba60b3452d8203032a0b8c03d80ef03b6423434182cd0056080c0fe806f031a06540ef801b000e19240028527054a190c19c83950ac1076e12b80f9096e3b6476e900d13a5068674a8e7b1c023a4c0ed8e9082cf105c0b3821d0342) (ReplayFast.packedGroup 6 0x143c1a587811e4e0dac6a1866517f615ac69d8597072a34f21b5c397073234ec2de8d3c832f34941ca8d01006613d468f836b032e346a1b5c1ff04d103460d880d086c30b1c08f435d95ee0eba1abc3cf1e250d56239836c83a303f422b414383ae3c6c0a1841303a10d1e38f876d166242fc81943438bfa10aa196c32d17d50b4623282ed2015052e0a582d1189108f676e8a11047a261a125c64b0c9e092a19ac61508a609045e9416b82d6132a138d0d7221a09c2018c22900621a2c06640c581260312196c7bf20650ca61ec8046864f110c8838fb704e10c1e27a84ef1d150abe18382ae82f7200c0bd405380a60ad415d8a6a864b137c20081e686470e1c29a4313859a16b2186c4d3061902361e8808c822f045c29840958022025206fc03301bd00d601a831284cf1b2413343198592248a088c01d02210b5616082d480b3005402c41d986560762189c2c10e05084622d8210861b137c2e283f480ab06fc02a8126860f3ee430187dc85d31ad417442f785ee0aec7e142f793fa0adc51042e994aa0adc54f40d38806123c0c24077a24e01dc06942db8c76092417b82da83431ae483b866a81430d1c0d040479a56399c05082e31cca07fc6fb804701910b96284824485c714a41b942d783ea0e3c4ee42619a823a9c227802d1c960b5c27a834f0f023c9c10e8e2d1d2a155c53d82611d460e6474f42d79d4e35c42c08e2d09ea0ee201cc0390c11073623a81cc84cf1b1435f8ace80db06c4036417785fe05da00fcdab003e099c6d282d70732357a16bc033003e099c6d28d0906961e1c3838d8f016e0e4c6108da2803f363c6d584f505ae357c019834f0efe1e043738f27003e36a42ca8b00803f099c6d283691a12007c6d042d79b4e36ac1338da5072a368c2aa82d7043a367c332850f230d099e6c58d09005a363c1338daa85af1d146be42d5818e006c26784d90dfd0aa62e682a885a7110c031428f9e1e13b2139c7451bd905be07e816e838b09cc1474087838a021c4d3846913590b462c191e885930c2c8c0847e858b0e141df42b193360aec2d842978af200b43a28662816b1d146e64001800202d2140c001211d09e6000855c848b00048b841fb800245020c3c001030d07be00086ee82f7000440040db80021f6a066c6750ce20362004c4b9202605e2003c03907fd000e07e849521b10006003800100060da427d40018002000c64c4007800e000c3a28bc2800f001c004857102f60e545c88cad006e0b546784009800e000c27d8c3f072a329c66e85950489000e0018037093a126414b400383de000c20a858707d200045bd83d500060ac41ec85868007000c17180091709000e001849d0932312c5ad4009893a126400484468007001c00182830ab1000e001800102f62f341b48bb28013126c24e87b50f721eb43c184c507f5000e0f7849b093a000c2be8afd02f62b745ad877d0f5a0ff406d80cd00122ba20bdc283000d000e2778007005a0d3c3be87ad00060a0c0f7849b093a15645de83fd01b603345d48009a3020b148e2400389de00b41a787870e62159a000c00702f60e5400087890efa00243c68797093e126c00184c306f5002664f8cb08003001c0bd8395093e126c24e827906ae0d54004800109820d3c3be8f0906fa2be20bdc4fb0a8e13d4140400785d2126c24c849f02f611e41d18383000e0ac420d4007800e0a7c0f7417b85922aaa003c1fb07b207ec16881ef082a0b941f48f19093e126c24c8a591556242488d81c914e60b5c0038499093e07ec16881ef082a0b941f4849b1556446c53981c912123c6452c836102f60a9416941cd8db61a6c0e642e585ca0ba61f481fa85cb126c24e84990cee0e0c55b42d783de127c24c85e30bca0b4e55784b715610b461c981fa85930f640fd42c583de127c24d849d0932105c20a911b1e322adc1ed8aa483f707bc0fd82c90b0d07ee0f782c50a7610440fd8033093612642ad815508e21f148bf42c583f6406437687831f0a151a0e6c699039906463388675032107ee5a3849d0932111c3dd87b90dfa1e0c5ad8b2103f62f1c5a841fb83fe2b5c0fd8b2681b716ec06d83ac852f0fac22341ef85a20b5c14b80c705a20b140f78ce705ca2e2c0258bc900720b4a172c2d119ce0b1401b82d385aa0c1a0f7cb0f03de13e4169429783de13e4168829716ae2d2c169c2d308dd0b5e16b802d058a07bc17482d505ca0c1e1ca8caa85cb13e417242d783de0b5c66e42e983de13e414b8b5716960b9636f846e85c700b401b8ad885af127424c8c4b09ed0a0624f849d0932111c3da87b90f121e0c14042d58f2640c2168c2c5052e07bc1cc839316ae2cf481887991e121bb43be8f1f1636412c5a042c5858a0a5c2a4854703de15f401684f3069e1df47849031072e150a162c1ef0a8e13cc2ad846f0f8a1e0c1a7802d0af90a5e14b81ef0a8e13ec2798033069e1e0c3dc849d0932111a158c4050ced0a9e12080ca852f127c24d849907d20f6478b8aaa85031a7c1ab41ef99fa315c58a851f03de076c1404245a0623bec12241ef99462c5424f849d00920d5c3c4877d03dd0a061b48cf684f3127c24e8ccc84d31d1468942538b3a463c5a6424d835e122a007c00f129d092e2428f8c810b02dc042422d82620b6a003c00705c9089e003831283cf001c15841e5800e)))) (q (q (ReplayFast.packedGroup 6 0x51c3eb8fc1047a10f454685f503a504261b58b05047a060c221820b080e0ddc22881ed05da1f243bb871f033a44ac0848295062e03bc1a2418383da2c1411e81b306d61b140a388110fae0ddc22884b3084e0f24171414786ee11441b582ed0ef2051c0f691cb0f9206ac11e81bb0529051e3b5876106ee11441b582ed208a08f4361830f0606116c14a83d5172e435c1168f4d035a060c081820b0d1e074c89b840508760d441b1835b071610f45ca8465028e0fec20d4345965a0d140e9445b860609241ea4451856e0daa192c1af0649087e055825707fa12dc2084165939e27e40b289d6809b087c02641e9843e07a20bdc21f02f5031e10f86fa8157031c05540d9818e0362056c0c70159050e10f814286ab087c1aa4343843e0d0a069c21f01a50c3610f830c8497087c1254335818e0cd2227c21f0b090ac606382b08143087c050444d818e1852162c21f05890b5e06382d6810f031c043400f818e003a038c21f00e1030610f80c08427087c109414b818e052a02cc21f00b1064e10f8192888f031c3204441818e169221fc0c70b61029610f80a484af031c12b4227843e089a13ac21f04e903e606380f8854b087c1524311843e0c42165c21f059509ee10f827a887b031c2204435818e1332218c21f0e9d100e10f8402871f031c1c7442d843e2d12215c21f0d2d104606385d28813031c76a4401818e26a21ffc21f0c4d0ff60638a5a87f7087c32443f7818e266a1fac21f0c8d0fce10f864287e3087c31543ed818e257a012c21f00490fae063898687b7031c4b843d7818e26221eac0c713150f160638982877f087c27343b9818e259a1d8c0c712910ebe063895c875b031c4b743ab818e25821d3c0c712d10e4606389808717031c4ce4387818e258a1c0c0c713190df6063896486f7031c4b64377818e25f21b5c0c713650d66063894e869b031c4a6433d818e252a197c0c712b10c960638954863b031c4d742dd818e25e2153c0c713610a5e063896a852b031c4ad423d818e26b2105c0c7134107b6063899883a7031c4d340c588fa03120d3c31d047903d601b80f50e2a1e0c601834b1ce901360e982268097012c6818d551f0a1dfc37381a71aaa1d1468a804d010a07f46938d1d0a1a306a0d3cd370096340c019804d010a354430d834d0efe1b9c29b8d27009a02142ca8d5482d31084715404b852e1d1468a8d5507da012c02680851a4e34842ca858b0ad1013630e82031a6e07fc68e82971aa20a740268d57082a0da46a78d4b034e0a4c14a873b1a65013614b83ed053a012c6818d51040634dc0ff8d1d04d634cc1b48d4b1aaa3e14289804d0efa1e2477a820b03da05a46a7429d8406049214bc7451a2a0a5c1418224852f35546a6858b1a4e165c2b48d20851f164c2b440b797c641ca042cd531d8a0b7414b8d77072a0a5c042828f018502167198e5b010a3a64762803706961df47828ebb019608ac705874503fa378a042c297064a030c01b8ec506961df47828d53010a35dc1ca8ebb1cb638cc17082a705390216762807b010a0e8c05b8e5a810b3b1419280c3006e0d2c3c38d530e0e0a5c1c98ec3010a396a192d0a51d8a354c063804b1aee0b763858e5a816f354c05b829709ea0e4c1d88eba852f3b1475e84f51aa60fcc72d428f87da012c3a28de2824719942b5401d80fe15947d1401b818e006c00e80190245025600c809484db1194049816e847b04c40c3416b895a0bf41974139867a2e7209acf851ece3402034cd4700d23402085c0ff03ad041625c87a31ed903660b8863d01f102ae11e8a070b3e08f453740a9818e006c0088017003214cc2c2407781b21474230407387b2314a036c1e7074501ae1e8806c800b01cc2f58629000a105c7c18fd700d60b1c2488359062d01ce2478005800a3df4101822109fe18a42f38077000a0804063801b0cea19c416080c107ba40840548073064a045c5488612815318a42b0802b052d01de101822280e30f640b540058402031c00d811b023a001405482dd020a19240388700800b001409c80ab0406088c16380ff01ee047408d84150a96031c00d8629026e009403b83691d9e042c392407781ee03fc063801b0236047409b80250a960b1c314820106da0d8c02882350e49001609c80ff01ee03f408e811b01de152c063801b0c520acc09a836d008e0b1c7f885b11336133403b83a51d4a009403d80050256425a09ac13901fe03dc08e811b0a960804063801b06d209b409b8585052e138c28a81350bbe030209ac54b0c5204d416386e084db031c1b480ff01ee047420a84ff0c52080400d83a3052e0dac1c58585032a0a3c1364297840618a42a78bf90cae0a5a1b5cc53072201d408240ab8272031c10186290a96080462280ff01ee03f400d85d10a520b1c055836b1ab6004c27183690b090dae06380ab1352296c16081f518ca16420cbc6f1163e2c4a0bdc4dd072a0db2055c2b1133616c426686231d4a1c5a034c3f71a3d00be0178d3d1a8e0dac27a8d01006634942978597215a0f5c8858065074e1232017caed0ba20dac680803304c2065c23283931a8e34ec034855506d23e148c3910b1a721df43c386bb1e121eb43838bd107020eac31c84170822007c69f802f084602ac7c585b702f5065e6a3836b032e0e8a1b5c2691a8e08741418d251a6e) (q (ReplayFast.packedGroup 6 0x6473b84ef014600dc0c080290aae002c6b4803d00ce461c885824f17261aec2c68cd502aa0b9201ec73d1ad100662f98d3103fe1a02007c2210017087402b828303be002c79585df095e0f740c6819b03fa047a005c28300160a7410e803d00ae022401281df05060494247908d08963cac2ef81fd015a3cfc02c400b843a015c32b806f00520a0c05780950126123c225803d00f6006412a809d0a7a1b4c15e8203031609bc00783070016348a04ec057043a00f400c82550cae01bc0148283015e025424787091f8200dc8c385570aaa388470c8157072a011c11e82ef0881025670b85571631024e8008056801f055c38482fb05ea003c5e0845c801f1c245e08fc11e5a003c5ac8a0680df02d47e08057043a123c225803d1e56177c28180890d9e1c241ca805900de07e40fb81fd03e6095407490090156052c155841105ea19ba037cf2b0a06177c247844b00b242343678237178214fc06383d91f820ff42e8870907d23f0420483c90802074c16f82b3068101661f98561077d015e01e821d00de0224049805700b23f040ef80a1012a03640b8802503e6027202ccfc100ae024c037821d0e3a03e202bc0cb0186022403781df043a015c0ff804b0d4e08740ef806f0112030c0658057009607fc02c91231c11016602581ff06d210a40644057850600f4042820d0096076c75f81a3072a015c0ea852500b21f02065c06f043a080c0fe80cb010f012c04281db010d032e7e081fd007a024c03781df043a1c7406c40c3879202d619c82830249021e3028e0c80df0a0c0378399010d027610980b4810f0ce4092406f8052087414180870186385c72c8557006e0d2c88591870efa1dfc35d806f0cb63c1478486e701ae1b4404283951ca62f9406581eb1cae473c3068f991966142404e40d783fe029a043c093011200a40ef803d043a0a0c06b839523423f040238215088a05c424491650a9a021c7108e6f1b2600dc14740d7883e106c2e191cf042a05c48b280d70476103c00c821081af0d0c0c140b584b241f41df40af9b1213d413240a1815e07f419b408b8a1a035a014cd2f016a03b40fe8e4f0052022c73a861b1cd500a601480b50506359c013803f011639d462684ef10321df43c1877f1e0a1fcc373815f186e453429b8dfb098e132428485071cc6015c0508e7901be390c0eb80651c46176c35d8cfb01721d1c140863b0435037e05080df1cf102860458e75016a04640af8dfb10321dfc373914d1cc600a41418d67004e30dc263877d1e0a03940e280290a060a0c6b3803f1c46019c10b84bf04520b3c5ce813923020ed40504119816a00a41418d67004e022c73a81fd196637ea06fc5b5011639d405a88190efe1b9c0cf87830fe61df478284ef00520a0c6b380270bb6388c2c48067017230dc29b84c70d761d1c10b408b81be0da404540df8052037c14180b481bf071401686f70691022e0458e628053037c0148e75040637340028e790512365a076d1231bf500a62778d971e3a1e1c37e8d2f005203b48b08dfa81db037c3a281fd1b99037e7358d2f1b2e00a406f8dfb22c21bf43c3877a81bf037c7318d971c9e03b413e81ff1b9903b66cb8d2f0a4a015c0148e750c3605a428b40df9a5e022e0458e7909f20702045c049005a39ac5fa808b0dea1bf426087890f0e453c3bd84231b2e105473440ad86ca149a041c109051901a62a981d28067149402b8369041e071c78c811901da00cc28182a9071a077401240338a4a0da410781c71e32046407681dd237607541c682a8805f01d4056401f9a8e00cc00f828304d1007e0198269003e01a4106802f010501a6134801f00d2020e6a48287043a012a034c2690a1e01a410e8d431a4a012c164812280d30e5c03483991a7901a60178d450b260b8469d40339a02347c27a803317961d0c3c28134806701a46a4802f1a8a340468f8033058a037a019cd1f1a02155c01981c3221501a616b8d1f1a02209c0338557039e00cc27a8f850ada1cf40348bb70efa1e040d481311e0a3c9c041815d17962cac38c8241013215dc35d90c71ec607ec2da82310a22335216bcd011a3e019c2ab8f1f0ada2edc3be8f0503862f2a164c59503fe3512162c5951a4903ce1ab917701e6094a128c6b90c7211ac335881d102e202c06d858d0c3d08662ab8067004e017c7bf86f50df23c143ec808304a2086214ac5e10b59097e7d8825e830b100c0c2425f854a3c5211ec35913ba0f447e089de813f1a5404f422d849e3cea00dc6c3064d005600a801a84170f643d440e9859203a2017c005005d07c626881f081670be405941f189be0b120f6c2b704c102961dd80a483a70e3c0fa832505ad021e1bc80868357095c2eb83fc830717f41ff41678bae203c40f825f1f39048638e87248213152c2008545021204842a584010a8a049429980ff095e08d411c81ff03e21aac352822302ce173c07180890049059e07f81668243152c20090b90a7e151409285331ef603f439d84af046a0c440ff82210bbe0c5a084c005040608041118235031a066c04885cb024103c6084904501e10426078837708a20dac11e81090886082c0a3c1bf058e1912084c2c704c103c60f68b05047a0dac36281470fae060c221820b021e04240c681b5052a0c5c0d5835b204a03c41e48a8d03a506ae14a836b0d8a) (ReplayFast.packedGroup 6 0x2f040ec8a1501020b1c89282ed209e1a6434d81bf007a018c3e5876303da281408682bf16fe091c7a68a3b0cb20fec1b0408f8886051c519408180ba0eb45e0837b00ba0eb405186c107560aec04783b105f646343bb87d30102110c04b837c8103028c6768081017f0f240a98170812f028c04b83c902e20ccc30080a501220d5204bc0a30d822a340e483b8811f017438483ac80bb023c1bd80970756028c2eb814d057645cc1be83b9017e0ec402e8479041605c204bc0a321b60ec40ec83ed0e360f2400a8170811f06c404b808f016a0f4406d81b918460c3c15e8a03018a28e488e87cb0ec617542fb8a1281b7023c05a809714420bf41368bf2811f04fc04780970aa604141e881b10566175c16f80db033a286206dc5d707a206c435e831b16260f4c412816b013e1dbc32d860f01b50416072814d033a035a047c09721b6023c04b86570952039409081f105760414676412182b20582047c09703620f44090813f036a03f4336808f026904fe86d8096824312a486d8105833a048a04bc097138a0414090813f0bae1f3440187cb010e1af40ec81470e3a26dc4de82ed0bda071a090c105024204fe04382d3028e26f2090c08707a206c43e587d10f3e1c3402383d91376026c5a685390971041632b89b9010e160c1e891ad008e05741ec89ba81b7163406d40978242059c04b80e502ee0f2405bc0b902c1025e0b381211ffa28841e8846d027e3db43e587630f9a200c0c28a07111e06c418085d7210e02dc0c185650c6e025c0829029142d061623686bd0c760be40e58733097a2fbc33584a50941059e0908167182606140d8846d07a20c0405b8637210e159460981d91116025c023810507b228220b3c46d036202d42eb814701ae006c15b8f4f00e9048623681b10d7a059c09080b50bae1c74181809d0e3602ec059412182ce0c0423686bd09520f447b68c130f9e1f2c3e6880b1006051c0cf84330cd6163c2ca868d0d26061413c812108860c0c505419f8bae06160ec8a1282cf0c0423681b10cae12a408c81ab030a03940c183d11eda421c05b87cf0f961f4c2c785950d1a1a4c405827902ce048c85882f6830b195c0d5811908da12a47fe82bb20c245cc02e8123006e0f240f38160830703940f48a1a82c30f440b0417187960f441c34161879a0362041c3d10105057680a8bf302f21ddc232807b0f4a1b741d1415782ee3ff45f582ff07920f2c3bb8347070e054e86283b8819f11ac067412f8d96028c0d784b302ee2a34221803d006e072406b40b997d60bfc3bb8347218a00da041c6cf05a2061202ac54d004f0f2463c83c9004e049405281ee804f0f241b68519024a03bc2a982ed00aa067c0b880f902a601a4130801f23961ddc38f802708ca12ac1d2821d0105009e0ae8161025e02e401381a4828b05140c18157153507c601e82fd01c9065e07b844e813f027c0cb41ef9ab20fea0acc3d90abd033e31c87fb21463e2a058c0b103de033c0ac41eb816a00f404e84b700e900be1de802e83d30f4487140c1874603041ba835c83cf0e0c1ad81f107821034060836e83c30aec1e941c98392097a0edc3d92189034612085770e961ff437985a103c214a410640978ac604fc363872b0e521bf43cd81db21fa034404b8f0083b73db43e8870d0f961e7c0d8807f06fe2d345fa835683b30c0c38e413f8a5615cc55c40bf827e02fa0ebc38d04f501262ce917704a6142c02484eb0ede1d8c10c41cf86560e6c1cf8b8d08ca01ec2448ba0814b02241914015837e0b1c7ad812503d200541b6869d01fe02941e141c78c7607ec2c78668801f003c11241c5870a0a92039c30b060606aa011c1e700e5005e011815e8023004400b842a82cb3f040b241219f8204820d5cfc10355070e7e0821e80ef3f0403b40ab9f8202aa0d1cfc10669067e7e082b083373f0416c418b9f820ba20c1cfc104cd052e7e0814a83033f0415541719f8210fa0b4cfc10a39057e7e0825682af3f0414241559f8207620a9cfc1086905167e0822e82733f042cd41379f820eda09acfc10821048e7e08724823f3f04200411b9f823a9208ccfc107f903e67e083f681eb3f0437040ed9f820faa074cfc1150503967e08a1e81bf3f0454440d99f8228aa06bcfc1146103367e08a7481973f0452e40c39f822a4a05acfc1148502be7e0831c815b3f0416e40a79f820a9a051cfc1052d02867e08a4c813b3f0450840959f822afa049cfc11479021e7e089c280eb3f04500406f9f82299a033cfc1158101667e08aca80af3f0453440519f822a1201ecfc1148900ee7e08ace806f3f0451b4019800a0064141803b0236047407b8137006e07541044019806e088c20a80fd00320b0416382cd0e763de45fc85c1082e00f4028911b1fbe0a7a028c0fd04460064163800503fa05c418b8087014d00f60a28610803300f420b8018807b00f42ef85e1044607f402882c1022e0d94152860b053e079c33a822480a3088c20a850300a2015c152829f071a0fea02bc4d9044d01461b391c90a420334112403d80a20fec03a829e806f00141b840199fba0a7a006c5f3003200dc72f800b1cee028c2778d6902a62e4c00680f4806f00a402b824705da17cc00c8e7709de028c0058e250aae00dc6b4803d00ce461c8858b930c7605545f78ee91f15015e71281cf0be6))) (q (q (ReplayFast.packedGroup 6 0x1433886750bbe17944fe837100e217bc21b8a1700ee15d48538a1a804b007400480030042288400782ed011e0c544dc830b00c60eac07286c70262123c1e881b100b6286c0e481db1432285c22182d30aea30543e683751ebe0e8c03d815a8043000c00482cd00420a545114021803a000c00483ab01ca0f440078657013a0c244dc8be90f961e7c2a683710b660d441ec8b4d142d00760018a1d001307640414003960a00240018a3f01b6023a001c01d00420aec001800901020f4c12183d108860ca40018009010216743bb87a50fa6090c0478025039200cc4dd83ef0fc22d32019c0030012020412183d10d920bec54680c4804b000c0048081048626f451282fb02b9008600e82bb0656074c00186c906360e9c44f811f1382167417d87730eee1dbc3b887550e1e200c0128a410bae0f1c51a80330042076c51480fb02f203cc03e807f01620a42019c3a700060f3c0ed8a28804305fc2eb82bb0b3a1dc440187730eaa0bec364816b013e09342b185650a5605440a78f9d052218dc01040258cae00744e083a70576000c012817d0266129c51a8e7d1451009600e89c105f60cac01280630616012c32b82bb00060e9c08f889f03a61b240198a2907b20dcc0e78f2b0a7e0712019c59d0eee1c3c3b987550ede0bec18d8179094e03cc03e807f0162011414580d51efd009632b82bb00060e9c2ce876f0ec61ddc3d2870f003a270417d832b023e227c0e9802514520f3c09e817909722d34789917700921554285852d045a169a012c9c102620bec195811f00061b241ec8e7d146a43ac7a689ff048e0dcc0e78333022a043416082ad0a8a05ea00ec00903760074384808f1481007607e81b50376002432b805d0cda10e42294009804a15340018037048606bc00486cf0c1a1b245b18a4105fa021480e87770ee21dd40e8871f0e1e1db43d288030ff227040198a3503b628a41e78fe31e262d3400e8178804b00dc00486cf004a05cc00183d1048646b40ae803507b20ce422c4035800626ec7fe8a2e804b009400486cf013a15342d68f8d0bba1cb2012c03500121b3c04e854d0bfe0b0c5bf863102223b5c01281dd0aa246b40808040806b0024367809d056616b409685dd007a3dec83e8034807b0ad401b80090d9e000c50281d11ffa26d201bc10f03a2002436783ad16c60e9c1d882ff0006153404281570b2a1664219400981a6002404e8309007a0eb401b83b0807b0bb40698009013a0c24001824307a2057402383d9145e26ec01bc2ed001206cc2a680031ffa00dc8e682e705660ebc09285ad05aa17fc7e28b7f061a10540898e2a806f000c7fe87770ee21f4c38f876d10062fa401980be80130bb406980030d920cac5b18a41023e0e9c39787770ee21c7c3b687a5100600dc0e889c1006628d40ed8009145100ce2358032806f000c36483a70656047c397877110061ddc3b6871f08ca124423c89c1146a00ce1ef80ef019d000e019803d01a600cc01e900101261b2c05181af016a0aec00182ed06160c541988063010e1dcc3bb876f0262202c38f87a50ec6123c03a80ef165a425c01b807b1cfa102c217816101b20e2404d80c080eb123c800809317123b4c2e88075162243ac06b8097006d000e019803d0166000c04340b3816a028c17d804b016e0f2405e80b2816f00cc01e900101261b2c15d918d0eee1f4c17d80a3035e12c45468ced08ca00dc221908d0e46035a019c0b700ea195c019808f0ea2024a019c0b700ea17fc1608657037a024c04e811116fe02e404382ff1f8a1cfc2a6831308ae0dc42e880ef0b6611dc01b80ff0066050a05bc293016e02d415c8657011e024c0dd808719ea1dc440187730eba0a4c2eb81eb078e00dc3298149039a035c86b824705d502e621c81bb013a024a05bc54d059a0dc45ce820c816731e404980a30abe021c059803d05f640543bb871f0fa6034c19980b500f604bc59881611cfa00da059c0930146157c04380b702ed027605980630106057c51180b9013a271a05cc03d075a0bc45f98469147600f41d6815d03b628ba059c08f010604e4031809d03ea041405180e5010e1c6c23683c902c202e405d80b3021f174418941058106018c0878105182626e2082cffd020a119423389bf059a092c32c83f503120c4c22b841508bd043e03183b10e360f242d9410585e62fca04ec1d1011d020e59d8bc10106023e04781048107018c163912505da411486d8bc1148228fc4e084530c760afc1238ee317de1d8c40b8f9d08ca413420c40638106284c031808f141e02740dd89b6813b0fb404e8063142a043c50380ab17d606a40418a13011e283c24183e91fb2433c1d0839b0d3a0634504837516120cb4506410f8106284c031808f208a283a031c09d0106284c36083ed2002283c1e88063140e0aec0f0859d08861ddc50587d30e1226dc54681c91419020e5b18083021e2852041c1b70156281c04e83ed2002020c507410f813a0fb45078b3b140e3ff40e889b6820b017452340db978204645108081016a0f4438489c505f6402c234815d147239f45164097880a025c39185ab054a3ed2062c15d144d025e1c49036811f018c040805d144600f40f0805d00c6288c0af8081007a0f442218a33021e3cf415d89c7235a20942328469147605741058a2e80c701745e0808f00ba) (ReplayFast.packedGroup 6 0x15342a98027160a004c001808700da088c03d900d01020c2c19d806f0a4609cc1d4804880272c1400080050a9a001c006802700261514299855301de0bb4042823f031609fc0318243073a088c03d900d0076014c355869d0d4a0c2c87480310cf6104c2e740138ade124c27a8369006900360038001001a00142a680130a0214fc0ff803f0016154c02a85331ef6011c019836901ee065c0eb82a4802700340058007000200140ff803f0a0201f4014854d0a5201540238369015200541f4801305963ee40c9838d0215004e11f818b04fe02642bb801300d5005600f8013998a0322006c007000200142a6800d09fe105418c8c45005215e427a8f670efa1eb403b8369004e011a006c0070002001407f828d0af217cc622802d0c3213dc66f87870f06011437e87b904d61124028842101c22fd402f84fd0086078c05281d4800f0494002c2c7001e001c07e80010a9a0004100800504060ecc1608013001a021c1118007023a03fc0008203000a01ec044807105da0ecc07780f7219e01b400a830b091e02347da8249018e01bc874804a802b00ac00b8093201a015c14c80408027001c0008545040203fc002807c801b15e45798044800f0004002820304020ecc00382c107c600e41d98163069e1e1c37e806100be02f403a836916d9001e01c8579000e3364022400180020034004820e801b0b1c000c001001a004c317841506e2083454c851a80270b34000400d88ae000600082b3041e077c0058013041a03fc07b800c80271354000c001024a03dc106801d03ba077c005800d86e60dc40ea8f7b04ea01e47e4838d0859000600e81fd058207740058001001a06d407e870902da10c40478012801b007419c800f0792003400c80ef000200740ef800b05da01fc043806706e20d4400a9001061601b408d808d0262121c23283a3083203ac00d401580ce0f2404080930d7205043ab87550fa61e943b98be91776463403683e101be09041c0400d803a0ce400e800103fa0b040ef8371001e3e0c810805d002a019c03885ef00560bb47c19021083e1074232843702ea07948d583170102024c31a864d0ca20684216802500dd000600e81dd001600040da80fd02de10c4810813b07260ce2000c01d0672003c00e800b03be003400c837100fe0004217848f0106106400d8fb50041000600e81fd03be0b040068019001607741b8835105da01fc1f4868903a60f24077831701ea0b3c017849707f20f6401184650826000409581950426045c0268145006e121c19f4001862e074c1768311235616ac31a8001009b1a44412848113e900060a28037067e12c4243805b0f9e1f4c0be8a51152a030c545875d00020a8c14d8270806f055441287770e3e1e941ef8bbb1555008e1b8841900360e8c21b8022801b00747c182c106e200340ef800f002b002c0198191006d003600e800b09c207f4160800d054200541f184e109ae022c13b401d841e007412e8208803b088c160820907320e54044809107b20fc41b88fc9003a07545488019023a0374071850500b20132017c229005d000e85c800280e708a40394093845206aa047c2290385023611480aa806300c400140138026000a043c229029502161148180810708a40b440818452057a03fc5f1000501f62e5800280ef1d14274404f8452013a03ac7451add01c61148134805708a4015406f8452048a036c229023d019e114811880c712bc001405d846a000a02cc2330005015e3a28dbc80a31d146e0404b8e8a374a024c7451b7d01163a28db880831d1468c403d9fb6000a01dc239000500d63a2801f03823762017c25b006a3b9a00dc0f701fe04a400d802e806f19d433c85e108360a9421b806c806b137c09b402f86e200bc1d140339f0e0c5a012c41d031e039c23d402186160794358401d8452172200dc4e30251001e003834e801307740df904f00123f6c21540159a5a31140fe8f6719b237e2004d04500060c840df90db167607640a384251e9e00240d1844d013200542bb801b13ea2af45328acd150206a4010401b837e109459d81d91e9e113482786b7028e436c00d8a7f14c627cc55d863b026206a418f401b967607640df84251e9e00a400a904f0d321adc38e82ed028e0b1c86d85d708aa31fc00d8a4b056e094453b865907e9006e2eb84b7048a098c23290d307e900560cd805880133d3c0df8425028e076459d90db001206b400a801d0132006c01d805100ce015c010c13104920adc1f3401b835a006c074809500de04c416d8107034e1da200dc46d035a175c01080cd01420adc00d40218bae12dc0cc84430195007605780ad014e12dc0764015a1b62cec0ec81bf084a00247a7904f0d6e1c740a382c70aee0074078802107920f2c012801501f100960df842516763d3c38e80f108da413c35b814703b2175c2238245002a0e42010c1ad0e360f5c1e283db056e0d4a00ec1ad064202641e880d10fa61c3c7b6808d02a2049c081818680133d3c82786b70e3a051c1638165003a0f4400480d113f627ac3e982d2803b03c4197833d096e0d32004c1b1209e1a6435b82c7037e09041e880d10fa61c3c7b6911d011a119403d8f4f07ea434c272835f056e272a001cb050006007400782ed0012039436380211442023c1858063091e00940778125083e3b4c8108f83060a)) (q (ReplayFast.packedGroup 2 0x7fc002854d0a520154299805d00ce002c04283e523c2043475085e900d20424157806f00e61642005c0070002000c0ff800d000a14cc02e8f7b0aa61404005854d003e09840099001061601bc08b83fb00ca0cec046807121d209241038d6a802700cc0498e2f04563812001c007001a03bc1768001000a) (ReplayFast.packedGroup 1 0x600140048005040a00040028003037e0494827804f002200f41fd4003801e0004003800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24067 : (runProg 6 (evenMask 217) (s24067,get4 s24067 0) p24067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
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
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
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
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h76 h84 h85 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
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
  have good : Claims4 f s24067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1005 84),Z5440,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z6294 u85 85) u88 88),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3056 127),Z7332,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4180,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1304 26),Z5704,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u102 Z2383 102),Z6492,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3227 u118 118),Z7581,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u106 Z503 106),Z4550,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u26 Z1519 26),(R (R Z6010 u68 68) u108 108),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2571 113),(R Z6719 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3373⟩,⟨⟨(R u15 Z734 15),Z4841,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6143,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2847 127),Z7046,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118),Z5462,(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u85 85) 86) u88 88) u118 118)⟩,⟨Z2189,(R Z6346 u85 85),Z2189,Z2189⟩,⟨Z3094,(R (R Z7407 u85 85) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z335 79),Z4354,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,Z5751,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6596 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7671 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4684,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6035,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6782 u68 68) u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3458⟩,⟨⟨(R u79 Z754 79),Z4893,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z6174 u85 85),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2884,Z7109,Z2884,Z2884⟩,Z3682⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4005,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1192,Z5505,Z1192,Z1192⟩,⟨Z2241,(R Z6386 u88 88),Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R Z7498 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z378,Z4454,Z378,Z378⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5861,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u49 Z2509 49),Z6644,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),(R Z7726 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4724,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6079,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),(R (R Z6824 u68 68) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3521⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5098,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2025,(R Z6214 u108 108),Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R Z7202 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4048,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1286 u90 90),Z5647,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,(R Z6430 u108 108),Z2345,Z2345⟩,⟨Z3195,(R (R Z7534 u88 88) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R Z5966 u68 68),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R Z6686 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3316⟩,⟨⟨Z696,Z4802,Z696,Z696⟩,⟨(R u100 Z1799 100),Z6104,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6900,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3579⟩,⟨⟨Z917,Z5146,Z917,Z917⟩,⟨(R u100 Z2061 100),(R Z6240 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u106 Z3003 106),Z7241,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u88 88),Z5446,(R (R u84 (R Z1019 u68 68) 84) u88 88),(R (R u84 (R Z1019 u68 68) 84) u88 88)⟩,⟨(R u106 Z2113 106),(R Z6304 u85 85),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),Z7346,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4318,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u26 Z1308 26),Z5729,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u102 Z2388 102),Z6518,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3233 63),Z7617,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4634,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1534 86),(R Z6019 u68 68),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2596 49),(R Z6736 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3392⟩,⟨⟨(R u79 Z742 79),Z4847,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1905 102),(R Z6150 u108 108),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,(R (R Z7068 u85 85) u88 88),Z2855,Z2855⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5484,Z1129,Z1129⟩,⟨Z2197,(R Z6352 u88 88),Z2197,Z2197⟩,⟨Z3112,(R Z7422 u85 85),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z344 79),Z4362,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,Z5825,Z1388,Z1388⟩,⟨Z2454,(R Z6612 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R Z7683 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4694,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6040,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R Z6798 u68 68) u88 88),Z2647,Z2647⟩,Z3465⟩,⟨⟨(R u15 Z760 15),Z4898,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,Z6183,Z1978,Z1978⟩,⟨(R Z2910 u88 88),Z7115,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1236 26),Z5587,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6391 u88 88),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R Z7505 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4462,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u84 Z1438 84),Z5869,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),(R Z6654 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R Z7732 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4753,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R Z6084 u108 108),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u84 Z2691 84),(R Z6828 u68 68),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3540⟩,⟨⟨Z811,Z5116,Z811,Z811⟩,⟨Z2030,Z6219,Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R Z7209 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4142,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u26 Z1291 26),Z5651,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2352,Z6440,Z2352,Z2352⟩,⟨Z3199,(R (R Z7555 u88 88) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),Z4522,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1497 u85 85),(R Z5979 u68 68),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2541,(R Z6696 u118 118),Z2541,Z2541⟩,Z3321⟩,⟨⟨Z716,Z4809,Z716,Z716⟩,⟨(R u100 Z1850 100),(R Z6112 u85 85),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6958 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3595⟩,⟨⟨(R Z939 u20 20),Z5180,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6250,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z3018,Z7277,Z3018,Z3018⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1037,Z5451,Z1037,Z1037⟩,⟨(R u106 Z2168 106),(R Z6324 u85 85),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3081,(R (R Z7390 u108 108) u118 118),Z3081,Z3081⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4326,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1314 26),Z5743,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6526 u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3239 63),Z7634,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4642,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1541 86),(R (R Z6024 u68 68) u118 118),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2609 49),(R Z6751 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3399⟩,⟨⟨(R u79 Z746 79),Z4854,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z6159,Z1923,Z1923⟩,⟨Z2870,(R Z7084 u88 88),Z2870,Z2870⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3978,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,Z5496,Z1154,Z1154⟩,⟨Z2204,(R Z6360 u88 88),Z2204,Z2204⟩,⟨(R Z3122 u108 108),(R Z7437 u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z354,Z4424,Z354,Z354⟩,⟨Z1393,Z5834,Z1393,Z1393⟩,⟨Z2478,(R Z6623 u118 118),Z2478,Z2478⟩,⟨(R u127 Z3260 127),Z7697,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4708,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z6048 u88 88),Z1629,Z1629⟩,⟨(R Z2669 u20 20),(R (R Z6805 u68 68) u88 88),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3496⟩,⟨⟨(R u15 Z767 15),Z4902,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z6192,Z2001,Z2001⟩,⟨(R u49 Z2917 49),Z7127,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨Z2304,(R (R Z6395 u88 88) u118 118),Z2304,Z2304⟩,⟨(R u127 Z3165 127),(R Z7511 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,Z5886,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6672,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z680,Z4760,Z680,Z680⟩,⟨Z1765,Z6091,Z1765,Z1765⟩,⟨(R u49 Z2701 49),(R (R Z6834 u68 68) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5126,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R Z6226 u118 118),Z2050,Z2050⟩,⟨Z2965,Z7220,Z2965,Z2965⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4158,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1295 26),Z5662,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6450,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3210,(R (R Z7562 u88 88) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u26 Z465 26),Z4534,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1503,(R Z5984 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2545 49),(R Z6703 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3326⟩,⟨⟨Z721,Z4826,Z721,Z721⟩,⟨(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108),Z6120,(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u108 108)⟩,⟨Z2806,(R Z6977 u108 108),Z2806,Z2806⟩,Z3615⟩,⟨⟨(R u84 Z949 84),Z5187,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z2071 102),Z6278,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3030 63),(R Z7307 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),Z5458,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6338 u85 85),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3087,(R (R Z7403 u85 85) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),Z4346,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1355,Z5747,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6583 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),Z7640,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4676,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R Z6763 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3451⟩,⟨⟨(R u79 Z750 79),Z4858,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1965 102),Z6166,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2878,(R Z7094 u88 88),Z2878,Z2878⟩,Z3666⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3998,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1179 u85 85) u88 88),Z5501,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨(R Z2236 u108 108),(R Z6376 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7490 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z366,Z4440,Z366,Z366⟩,⟨Z1401,Z5857,Z1401,Z1401⟩,⟨(R Z2502 u108 108),Z6632,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3265 63),Z7708,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4716,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1654 u88 88),Z6056,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6820 u68 68),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3505⟩,⟨⟨(R u79 Z787 79),Z5091,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2010,Z6207,Z2010,Z2010⟩,⟨(R u49 Z2927 49),(R Z7174 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3729⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4040,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1280,Z5628,Z1280,Z1280⟩,⟨Z2339,(R Z6400 u88 88),Z2339,Z2339⟩,⟨Z3182,(R Z7518 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z424 1),Z4492,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1468,(R Z5959 u68 68),Z1468,Z1468⟩,⟨(R u113 Z2530 113),(R Z6680 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z691,Z4766,Z691,Z691⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6096 u118 118),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2718 49),(R (R Z6875 u68 68) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3572⟩,⟨⟨Z864,Z5137,Z864,Z864⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6232,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u26 Z2980 26),Z7229,(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3765⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4172,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u26 Z1300 26),Z5700,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6476 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3222,(R (R Z7566 u88 88) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u106 Z492 106),Z4542,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1510,(R Z5999 u68 68),Z1510,Z1510⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6708,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3353⟩,⟨⟨(R u15 Z727 15),Z4835,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,Z6128,Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R Z7020 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3619⟩,⟨⟨(R u84 Z953 84),Z5191,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2099,(R Z6286 u118 118),Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R (R Z7315 u88 88) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1011 84),Z5441,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2109 u33 33),(R (R Z6296 u85 85) u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3057 127),Z7336,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4184,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u26 Z1305 26),Z5705,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6512,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3228 u118 118),Z7587,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u86 Z1528 86),(R (R Z6012 u68 68) u108 108),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2576 113),(R Z6720 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3375⟩,⟨⟨(R u15 Z735 15),Z4843,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1899 102),Z6144,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),Z7052,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118),Z5463,(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u85 85) 86) u88 88) u118 118)⟩,⟨Z2191,(R Z6347 u85 85),Z2191,Z2191⟩,⟨Z3095,(R (R (R Z7409 u85 85) u88 88) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z5752,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6599,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7678 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4685,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6036,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6793 u68 68) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3460⟩,⟨⟨(R u79 Z755 79),Z4894,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R Z6176 u85 85),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7110,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3684⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,⟨Z1202,Z5506,Z1202,Z1202⟩,⟨Z2248,(R Z6387 u88 88),Z2248,Z2248⟩,⟨(R u127 Z3151 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4456,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u84 Z1429 84),Z5864,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2510 49),(R Z6647 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3270 63),Z7727,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4726,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6080,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2688 84),(R Z6825 u68 68),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3524⟩,⟨⟨(R u79 Z792 79),Z5099,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2027,(R Z6215 u108 108),Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z7203 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4130,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1287,Z5648,Z1287,Z1287⟩,⟨Z2347,Z6434,Z2347,Z2347⟩,⟨Z3196,(R (R Z7537 u88 88) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z441 65),Z4504,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1494 u85 85),(R Z5968 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u113 Z2537 113),(R Z6688 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3317⟩,⟨⟨Z697,Z4805,Z697,Z697⟩,⟨(R u100 Z1800 100),Z6106,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2755,(R Z6947 u88 88),Z2755,Z2755⟩,Z3589⟩,⟨⟨Z935,Z5147,Z935,Z935⟩,⟨(R u100 Z2062 100),Z6242,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u106 Z3005 106),Z7245,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5448,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u106 Z2115 106),(R Z6306 u85 85),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,Z7350,Z3068,Z3068⟩⟩,⟨⟨(R u102 Z288 102),Z4321,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1309 26),Z5738,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u102 Z2389 102),Z6520,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),(R Z7630 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4636,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u86 Z1535 86),(R Z6020 u68 68),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2597 49),(R Z6737 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3393⟩,⟨⟨(R u79 Z743 79),Z4848,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1906 102),Z6155,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2859,(R Z7070 u85 85),Z2859,Z2859⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1130,Z5485,Z1130,Z1130⟩,⟨Z2198,(R Z6354 u88 88),Z2198,Z2198⟩,⟨(R Z3118 u108 108),(R Z7427 u85 85),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),Z4364,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,Z5828,Z1389,Z1389⟩,⟨Z2465,Z6615,Z2465,Z2465⟩,⟨(R u127 Z3257 127),Z7684,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4696,Z618,Z618⟩,⟨Z1606,(R Z6042 u85 85),Z1606,Z1606⟩,⟨Z2652,(R (R Z6799 u68 68) u88 88),Z2652,Z2652⟩,Z3467⟩,⟨⟨(R u15 Z761 15),Z4899,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1989,Z6184,Z1989,Z1989⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7116 u118 118),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u26 Z1238 26),Z5594,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R Z6392 u88 88),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7507 u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4464,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u76 Z1439 76),Z5870,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2518 49),(R Z6656 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7787 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z4755,Z669,Z669⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6087,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6830 u68 68),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5122,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,Z6220,Z2038,Z2038⟩,⟨(R u113 Z2956 113),(R (R Z7210 u88 88) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4144,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1292 26),Z5652,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,(R Z6442 u118 118),Z2358,Z2358⟩,⟨Z3200,(R (R (R Z7559 u88 88) u108 108) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1499 u85 85),(R Z5980 u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2542 49),Z6698,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3322⟩,⟨⟨Z717,Z4810,Z717,Z717⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R Z6114 u88 88),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6959,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3596⟩,⟨⟨(R Z940 u20 20),Z5182,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6252,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u63 Z3019 63),(R Z7284 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,Z5452,Z1038,Z1038⟩,⟨(R u106 Z2169 106),(R (R Z6330 u85 85) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3083,(R (R Z7398 u85 85) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4328,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1341,Z5744,Z1341,Z1341⟩,⟨(R u106 Z2393 106),(R Z6528 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3240 63),Z7637,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,(R Z6026 u68 68),Z1542,Z1542⟩,⟨(R u49 Z2610 49),(R Z6752 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3412⟩,⟨⟨(R u79 Z747 79),Z4855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1952 102),Z6160,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2871,(R Z7091 u88 88),Z2871,Z2871⟩,Z3661⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3980,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1174,Z5498,Z1174,Z1174⟩,⟨Z2205,(R Z6368 u88 88),Z2205,Z2205⟩,⟨(R Z3123 u108 108),(R Z7441 u85 85),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z363,Z4426,Z363,Z363⟩,⟨Z1394,Z5835,Z1394,Z1394⟩,⟨Z2479,(R Z6624 u118 118),Z2479,Z2479⟩,⟨(R u127 Z3261 127),Z7701,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4710,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1630,Z6050,Z1630,Z1630⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6807 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3498⟩,⟨⟨(R u15 Z768 15),Z4903,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,Z6199,Z2002,Z2002⟩,⟨(R u49 Z2920 49),Z7157,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,Z5604,Z1273,Z1273⟩,⟨Z2313,(R (R Z6396 u88 88) u118 118),Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R Z7514 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4472,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z5899 u88 88),Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R Z6674 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z688,Z4763,Z688,Z688⟩,⟨Z1782,Z6092,Z1782,Z1782⟩,⟨(R u49 Z2705 49),(R Z6836 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5127,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6227 u118 118),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u26 Z2969 26),(R Z7222 u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1296 26),Z5683,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6452,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3213,(R Z7563 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u26 Z476 26),Z4536,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1504,(R Z5986 u68 68),Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6704 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3328⟩,⟨⟨Z722,Z4827,Z722,Z722⟩,⟨(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108),Z6122,(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1870 u68 68) u98 98) 100) u108 108)⟩,⟨(R u63 Z2811 63),Z6983,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3616⟩,⟨⟨(R u84 Z950 84),Z5188,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z2073 100),Z6280,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u63 Z3031 63),(R Z7309 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5459,Z1049,Z1049⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6340 u85 85),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3091,(R (R Z7404 u85 85) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z309 15),Z4348,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1356,Z5748,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6584 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7641 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4678,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6031,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6767 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3452⟩,⟨⟨(R u79 Z751 79),Z4881,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6168,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨Z2880,Z7100,Z2880,Z2880⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4000,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),Z5502,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6380 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7494 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z369,Z4446,Z369,Z369⟩,⟨(R u26 Z1407 26),Z5858,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2503 u108 108),(R Z6635 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),Z7709,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4718,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1655,Z6068,Z1655,Z1655⟩,⟨(R u100 Z2681 100),(R Z6821 u68 68),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3506⟩,⟨⟨(R u79 Z788 79),Z5094,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2015,Z6208,Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z7179,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4042,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1282 u90 90),Z5639,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,Z6402,Z2342,Z2342⟩,⟨Z3185,(R Z7519 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u1 Z426 1),Z4496,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z5962 u68 68),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R (R Z6682 u108 108) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z692,Z4767,Z692,Z692⟩,⟨(R u100 Z1796 100),Z6098,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2719 49),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3574⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5142,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z2058 102),(R Z6234 u85 85),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2986 u42 42),Z7231,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3767⟩⟩,⟨⟨⟨Z247,Z4174,Z247,Z247⟩,⟨(R u26 Z1301 26),Z5701,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 Z2380 106),(R Z6486 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3224 u118 118),Z7567,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z496 76),Z4544,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u26 Z1512 26),(R Z6003 u68 68),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2550 49),(R Z6710 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3357⟩,⟨⟨(R u15 Z730 15),Z4836,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6135,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2840 127),(R Z7039 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3620⟩,⟨⟨Z969,Z5192,Z969,Z969⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6288 u118 118),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u127 Z3049 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u88 88),Z5442,(R (R u84 (R Z1017 u68 68) 84) u88 88),(R (R u84 (R Z1017 u68 68) 84) u88 88)⟩,⟨(R u106 Z2110 106),(R Z6298 u85 85),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),Z7342,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4186,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1306 26),Z5706,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u106 Z2386 106),(R Z6514 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3229 u118 118),Z7601,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z524 15),Z4628,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1529,(R Z6015 u68 68),Z1529,Z1529⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z6731 u68 68),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3378⟩,⟨⟨(R u15 Z737 15),Z4845,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1900 102),Z6147,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),(R Z7054 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118),Z5482,(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118),(R (R (R u86 (R Z1126 u85 85) 86) u88 88) u118 118)⟩,⟨Z2192,(R Z6348 u85 85),Z2192,Z2192⟩,⟨Z3096,(R (R Z7410 u85 85) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z341 79),Z4358,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z5823,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6603,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7679 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4688,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6038,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3462⟩,⟨⟨(R u79 Z757 79),Z4895,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6178 u88 88),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7111,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4008,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5507,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6388 u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R Z7500 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u68 68),Z4458,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u76 Z1430 76),Z5867,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2511 49),(R Z6648 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),(R Z7730 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4728,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6082 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6826 u68 68),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3525⟩,⟨⟨(R u79 Z793 79),Z5100,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2028,(R Z6216 u108 108),Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R Z7206 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3746⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,⟨(R u26 Z1289 26),Z5649,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2348,Z6436,Z2348,Z2348⟩,⟨Z3197,(R Z7549 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),Z4508,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1495 u85 85),(R (R Z5974 u68 68) u88 88),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u113 Z2538 113),Z6692,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3318⟩,⟨⟨Z714,Z4807,Z714,Z714⟩,⟨(R u100 Z1801 100),Z6108,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2764,(R (R Z6954 u88 88) u108 108),Z2764,Z2764⟩,Z3591⟩,⟨⟨Z936,Z5168,Z936,Z936⟩,⟨(R u100 Z2063 100),Z6246,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u106 Z3008 106),Z7247,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),Z5449,(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨Z2121,(R Z6308 u85 85),Z2121,Z2121⟩,⟨Z3071,(R Z7351 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4322,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1310 26),Z5739,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2390,Z6522,Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z7631,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4638,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1536,(R (R Z6022 u68 68) u118 118),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R Z6747 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨(R u79 Z744 79),Z4851,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1907 102),Z6156,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2860,(R Z7081 u85 85),Z2860,Z2860⟩,Z3645⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3885,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1142,Z5486,Z1142,Z1142⟩,⟨Z2199,(R Z6356 u88 88),Z2199,Z2199⟩,⟨(R Z3120 u108 108),(R (R Z7429 u85 85) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z349,Z4366,Z349,Z349⟩,⟨Z1390,Z5832,Z1390,Z1390⟩,⟨Z2475,Z6619,Z2475,Z2475⟩,⟨(R u127 Z3258 127),(R Z7685 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4698,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1617,(R Z6044 u85 85),Z1617,Z1617⟩,⟨Z2658,(R (R (R Z6801 u68 68) u88 88) u108 108),Z2658,Z2658⟩,Z3489⟩,⟨⟨(R u15 Z762 15),Z4900,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1990,Z6188,Z1990,Z1990⟩,⟨Z2912,Z7125,Z2912,Z2912⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1241 26),Z5595,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2300,(R (R Z6393 u88 88) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7508 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5871,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6664,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u127 Z3291 127),(R (R Z7825 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z6088,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6832 u68 68),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5123,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z6223,Z2039,Z2039⟩,⟨(R u113 Z2958 113),(R (R Z7213 u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4146,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1293 26),Z5659,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2364,(R Z6444 u118 118),Z2364,Z2364⟩,⟨Z3201,(R (R Z7560 u88 88) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),Z4530,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,(R Z5981 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6700,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3324⟩,⟨⟨Z718,Z4811,Z718,Z718⟩,⟨(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),(R Z6116 u88 88),(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6970,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3613⟩,⟨⟨(R Z941 u20 20),Z5184,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6262,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u63 Z3024 63),(R (R Z7285 u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),Z5453,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2172 106),(R (R Z6332 u85 85) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3085,(R (R Z7399 u85 85) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z300,Z4338,Z300,Z300⟩,⟨Z1343,Z5745,Z1343,Z1343⟩,⟨(R u102 Z2394 102),Z6530,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R Z7638 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1546 86),(R Z6027 u68 68),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R Z6753 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3417⟩,⟨⟨(R u79 Z748 79),Z4856,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1954 102),(R Z6162 u118 118),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2872,(R Z7092 u88 88),Z2872,Z2872⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1176 u85 85) u88 88),Z5499,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2214,(R Z6370 u88 88),Z2214,Z2214⟩,⟨Z3124,(R Z7443 u85 85),Z3124,Z3124⟩⟩,⟨⟨Z364,Z4428,Z364,Z364⟩,⟨(R u26 Z1395 26),Z5836,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2495,Z6628,Z2495,Z2495⟩,⟨(R u127 Z3263 127),(R Z7703 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4712,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1631,Z6052,Z1631,Z1631⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6817 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5089,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2004,Z6200,Z2004,Z2004⟩,⟨(R u49 Z2921 49),Z7169,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,Z5605,Z1274,Z1274⟩,⟨Z2318,(R Z6398 u88 88),Z2318,Z2318⟩,⟨Z3175,(R Z7515 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z420 1),Z4482,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1465,(R Z5954 u68 68),Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R Z6676 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z689,Z4764,Z689,Z689⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6094 u118 118),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6837 u68 68) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5134,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6228 u118 118),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2976,Z7226,Z2976,Z2976⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4168,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1297 26),Z5695,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u106 Z2375 106),Z6472,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3216,(R (R Z7564 u88 88) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4538,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u26 Z1506 26),(R Z5988 u68 68),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6706,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3351⟩,⟨⟨Z723,Z4832,Z723,Z723⟩,⟨Z1871,Z6124,Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6986,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3617⟩,⟨⟨(R u84 Z951 84),Z5189,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2083,Z6282,Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R Z7311 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1119 86),Z5460,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6342 u85 85) u118 118),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3092,(R (R Z7405 u85 85) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z320 15),Z4350,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1361,Z5749,Z1361,Z1361⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6588,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),Z7642,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4680,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6032,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6768 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3455⟩,⟨⟨(R u79 Z752 79),Z4882,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6170,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2881,Z7106,Z2881,Z2881⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1190,Z5503,Z1190,Z1190⟩,⟨(R Z2238 u108 108),(R (R Z6382 u88 88) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3136 63),(R Z7495 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z372,Z4448,Z372,Z372⟩,⟨(R u84 Z1425 84),Z5859,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2504,Z6639,Z2504,Z2504⟩,⟨(R u63 Z3267 63),Z7715,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4720,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1656 u88 88),Z6071,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u84 Z2682 84),(R Z6822 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3517⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5096,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2016,Z6211,Z2016,Z2016⟩,⟨Z2935,Z7187,Z2935,Z2935⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4044,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),Z5640,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,Z6406,Z2343,Z2343⟩,⟨Z3191,(R (R Z7520 u88 88) u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u65 Z434 65),Z4498,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R Z5963 u68 68),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z694,Z4800,Z694,Z694⟩,⟨(R u100 Z1797 100),Z6100,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R Z6887 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩,⟨⟨(R u86 (R u84 Z902 84) 86),Z5144,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨(R u102 Z2059 102),(R Z6236 u85 85),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u106 Z2994 106),(R Z7233 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3773⟩⟩,⟨⟨⟨Z249,Z4176,Z249,Z249⟩,⟨(R u26 Z1302 26),Z5702,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u106 Z2381 106),(R Z6488 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3225 u118 118),(R Z7576 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4546,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u26 Z1513 26),(R Z6007 u68 68),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6711 u118 118),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3359⟩,⟨⟨(R u15 Z731 15),Z4837,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6136,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2841 127),Z7041,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3632⟩,⟨⟨(R u84 Z998 84),Z5432,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6290,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u127 Z3050 127),(R Z7319 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5443,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨(R u106 Z2112 106),(R Z6302 u85 85),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),Z7344,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4188,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u26 Z1307 26),Z5728,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u106 Z2387 106),(R Z6516 u108 108),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3232 63),Z7608,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4630,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1530,(R Z6016 u68 68),Z1530,Z1530⟩,⟨(R u49 Z2595 49),(R Z6735 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3380⟩,⟨⟨(R u15 Z741 15),Z4846,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),Z6148,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),Z7057,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5483,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2193,(R Z6350 u88 88),Z2193,Z2193⟩,⟨Z3097,(R Z7416 u85 85),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z343 79),Z4360,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5824,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6611 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4692,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6039,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R Z6795 u68 68) u88 88),Z2645,Z2645⟩,Z3464⟩,⟨⟨Z758,Z4897,Z758,Z758⟩,⟨Z1977,(R Z6180 u88 88),Z1977,Z1977⟩,⟨(R (R Z2909 u88 88) u118 118),Z7114,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1235,Z5508,Z1235,Z1235⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z6390 u88 88),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3153 127),(R Z7501 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4460,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5868,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u49 Z2514 49),Z6651,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7731,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R Z6083 u108 108),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2690 100),(R (R Z6827 u68 68) u118 118),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3536⟩,⟨⟨(R u79 Z794 79),Z5101,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2029,Z6218,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7208 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1290 26),Z5650,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2351,Z6438,Z2351,Z2351⟩,⟨Z3198,(R (R Z7550 u88 88) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z447 65),Z4512,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,(R Z5978 u68 68),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6695 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3320⟩,⟨⟨Z715,Z4808,Z715,Z715⟩,⟨Z1817,(R Z6110 u85 85),Z1817,Z1817⟩,⟨(R Z2775 u22 22),(R (R Z6957 u88 88) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3593⟩,⟨⟨(R Z938 u20 20),Z5169,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2064,Z6248,Z2064,Z2064⟩,⟨(R Z3013 u90 90),(R Z7273 u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3863,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u88 88),Z5450,(R (R u84 (R Z1022 u68 68) 84) u88 88),(R (R u84 (R Z1022 u68 68) 84) u88 88)⟩,⟨Z2135,(R Z6316 u85 85),Z2135,Z2135⟩,⟨Z3079,Z7352,Z3079,Z3079⟩⟩,⟨⟨(R u102 Z291 102),Z4325,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1311 26),Z5740,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6524,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3238 63),(R Z7632 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4640,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u86 Z1540 86),(R (R Z6023 u68 68) u118 118),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2608 49),(R (R Z6750 u68 68) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3397⟩,⟨⟨(R u79 Z745 79),Z4853,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,Z6158,Z1911,Z1911⟩,⟨Z2863,(R Z7083 u88 88),Z2863,Z2863⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1153,Z5487,Z1153,Z1153⟩,⟨Z2203,(R Z6358 u88 88),Z2203,Z2203⟩,⟨(R Z3121 u108 108),(R Z7433 u85 85),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z353,Z4368,Z353,Z353⟩,⟨Z1392,Z5833,Z1392,Z1392⟩,⟨Z2477,Z6620,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R Z7687 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4704,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1628,(R Z6046 u88 88),Z1628,Z1628⟩,⟨(R Z2668 u36 36),(R (R (R Z6804 u68 68) u88 88) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3495⟩,⟨⟨(R u15 Z766 15),Z4901,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1999,Z6190,Z1999,Z1999⟩,⟨(R u49 Z2914 49),(R Z7126 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1242 26),Z5602,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2303,(R (R Z6394 u88 88) u118 118),Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4468,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6668 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7852 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z4757,Z676,Z676⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z6090,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2700,(R Z6833 u68 68),Z2700,Z2700⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5124,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z6224,Z2040,Z2040⟩,⟨Z2961,(R Z7214 u88 88),Z2961,Z2961⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1294 26),Z5660,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6448,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3203,(R Z7561 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z459,Z4532,Z459,Z459⟩,⟨(R u26 Z1501 26),(R Z5982 u68 68),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6702 u118 118),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3325⟩,⟨⟨Z719,Z4812,Z719,Z719⟩,⟨(R u100 (R (R Z1867 u68 68) u98 98) 100),Z6118,(R u100 (R (R Z1867 u68 68) u98 98) 100),(R u100 (R (R Z1867 u68 68) u98 98) 100)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6975,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3614⟩,⟨⟨(R u84 Z948 84),Z5185,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z2070 102),(R Z6276 u108 108),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3025 63),(R Z7292 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),Z5456,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2181 106),(R Z6336 u85 85),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3086,(R (R Z7400 u85 85) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z302 15),Z4340,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1344,Z5746,Z1344,Z1344⟩,⟨Z2401,Z6532,Z2401,Z2401⟩,⟨(R u63 Z3247 63),Z7639,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1549 u90 90),(R Z6028 u68 68),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2622 113),(R (R Z6759 u68 68) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3420⟩,⟨⟨(R u79 Z749 79),Z4857,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1959 102),(R Z6164 u118 118),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2875,(R (R Z7093 u88 88) u118 118),Z2875,Z2875⟩,Z3665⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3992,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5500,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2229,(R Z6372 u88 88),Z2229,Z2229⟩,⟨(R u63 Z3125 63),(R Z7489 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z365,Z4438,Z365,Z365⟩,⟨(R u26 Z1398 26),Z5853,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2501 u108 108),Z6631,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3264,Z7706,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4714,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1653 u88 88),Z6054,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6818 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3501⟩,⟨⟨(R u79 Z786 79),Z5090,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2009,Z6203,Z2009,Z2009⟩,⟨(R u49 Z2926 49),(R Z7172 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1277,Z5607,Z1277,Z1277⟩,⟨Z2319,(R Z6399 u88 88),Z2319,Z2319⟩,⟨Z3177,(R Z7516 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z421 1),Z4484,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1467,(R Z5955 u68 68),Z1467,Z1467⟩,⟨(R u113 Z2529 113),(R Z6678 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z690,Z4765,Z690,Z690⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6095 u118 118),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2707 49),(R Z6838 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5135,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6230,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u26 Z2978 26),Z7227,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4170,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u26 Z1298 26),Z5698,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u102 Z2376 102),(R Z6474 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3219,(R Z7565 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4540,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u26 Z1507 26),(R Z5996 u68 68),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2548 49),Z6707,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3352⟩,⟨⟨(R u15 Z726 15),Z4834,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6989,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3618⟩,⟨⟨(R u84 Z952 84),Z5190,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2096,Z6284,Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z7313 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1123 u85 85) 86) u88 88),Z5461,(R (R u86 (R Z1123 u85 85) 86) u88 88),(R (R u86 (R Z1123 u85 85) 86) u88 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R Z6344 u85 85) u118 118),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3093,(R (R (R Z7406 u85 85) u88 88) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z334 79),Z4353,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,Z5750,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6592,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7668 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4682,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6034,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6781 u68 68) u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3456⟩,⟨⟨(R u79 Z753 79),Z4891,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6172,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z2883,Z7107,Z2883,Z2883⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,Z5504,Z1191,Z1191⟩,⟨(R Z2240 u108 108),(R (R Z6383 u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3137 63),(R Z7497 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z377,Z4452,Z377,Z377⟩,⟨(R u76 Z1426 76),Z5860,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2505 u108 108),Z6643,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3268 63),(R Z7716 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4722,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),Z6075,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6823 u68 68),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3519⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5097,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2024,Z6212,Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R (R Z7197 u85 85) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3735⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4046,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1285 u90 90),Z5643,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,Z6408,Z2344,Z2344⟩,⟨Z3194,(R Z7521 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z437 65),Z4500,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,(R Z5964 u68 68),Z1479,Z1479⟩,⟨(R u113 Z2534 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z695,Z4801,Z695,Z695⟩,⟨(R u100 Z1798 100),Z6102,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),Z6889,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3578⟩,⟨⟨(R u86 (R u84 Z903 84) 86),Z5145,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R u102 Z2060 102),(R Z6238 u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u106 Z2997 106),(R Z7236 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3774⟩⟩,⟨⟨⟨Z258,Z4178,Z258,Z258⟩,⟨(R u26 Z1303 26),Z5703,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u102 Z2382 102),Z6490,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3226,Z7577,Z3226,Z3226⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4548,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1516,(R Z6008 u68 68),Z1516,Z1516⟩,⟨(R u113 Z2569 113),(R Z6712 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3372⟩,⟨⟨(R u15 Z732 15),Z4838,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6140,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2846 127),Z7042,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3633⟩,⟨⟨(R u84 Z1000 84),Z5439,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6292,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u127 Z3051 127),Z7331,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24067 ok24067)
