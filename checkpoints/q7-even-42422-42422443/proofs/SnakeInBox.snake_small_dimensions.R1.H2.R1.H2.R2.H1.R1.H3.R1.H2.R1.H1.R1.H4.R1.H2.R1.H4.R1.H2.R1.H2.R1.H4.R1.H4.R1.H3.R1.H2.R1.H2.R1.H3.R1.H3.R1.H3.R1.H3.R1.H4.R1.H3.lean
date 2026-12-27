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
private def s34095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 990893080339775544) (lf 57349)) (node (lf 1318945) (lf 9298239956233342550032) (lf 1318945) (lf 1318945)) (node (lf 14765654218) (lf 1004411577950584844) (lf 14765654218) (lf 14765654218)) (node (lf 16175194347) (lf 6789068428839538032652) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731907717) (lf 3309933) (lf 9731907717) (lf 9731907717)) (node (lf 1548453) (lf 963872586113663034) (lf 1548453) (lf 1548453)) (node (lf 16443482323) (lf 1004417077119418404) (lf 16443482323) (lf 16443482323)) (node (lf 16712130791) (lf 1098959680723877908) (lf 16712130791) (lf 16712130791))) (node (node (lf 44533509529617) (lf 119859855032410) (lf 44533509529617) (lf 44533509529617)) (node (lf 101717107957911) (lf 9298140893534214635566) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 1044940128856637490) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 9002812838871671652388) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 6715317483540607893520) (lf 3959660571) (lf 3959660571)) (node (lf 35738222010417) (lf 9150566962934502342742) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443547813) (lf 1099005860212703327) (lf 16443547813) (lf 16443547813)) (node (lf 3252619) (lf 990893079265738800) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1098981670956761148) (lf 1204363)) (node (lf 15101075617) (lf 7600842270470639566876) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 1098983321835044876) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186161) (lf 828739301008605196) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1171595) (lf 3539321) (lf 1171595) (lf 1171595)) (node (lf 62126769446959) (lf 1117005968560816206) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426781003847) (lf 1098968476817285156) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621024345) (lf 828743702544842772) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 5570256915) (lf 878304194132918326) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184567) (lf 8265123229802647207990) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1099000916973879352) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 846766897147379748) (lf 1007727) (lf 1007727))) (node (node (lf 18143888187405) (lf 1080956279210246160) (lf 18143888187405) (lf 18143888187405)) (node (lf 2654308) (lf 127558314950719) (lf 2654308) (lf 2654308)) (node (lf 16577781959) (lf 6567779555349635563528) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 1044949469739221040) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 134148204101720) (lf 10000343173)) (node (lf 100616656707719) (lf 8043645193033766928412) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712335) (lf 891794096455729172) (lf 1712335) (lf 1712335)) (node (lf 7986896979) (lf 7748479264659274694668) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155211) (lf 878287698908119056) (lf 1155211) (lf 1155211)) (node (lf 133053390676114) (lf 1135043456814514296) (lf 133053390676114) (lf 133053390676114)) (node (lf 1794139) (lf 1044957720237375526) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 1098959680724205588) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 1135014320964337722) (lf 10537312403) (lf 10537312403)) (node (lf 16845856947) (lf 8855446063959214129210) (lf 16845856947) (lf 16845856947)) (node (lf 843877) (lf 936859779543466058) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1044925280752042020) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730837) (lf 8264961079325340647440) (lf 121508719730837) (lf 121508719730837)) (node (lf 14430036103) (lf 846751500964691976) (lf 14430036103) (lf 14430036103)) (node (lf 15638257833) (lf 6789203534629336137736) (lf 15638257833) (lf 15638257833)) (node (lf 3522847) (lf 7674692309255023198258) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 864786797241565230) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033618214931) (lf 90166329212964) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131109) (lf 8560027921910960783380) (lf 8121131109) (lf 8121131109))) (node (node (lf 11745239183) (lf 878304192388087836) (lf 11745239183) (lf 11745239183)) (node (lf 7852204069) (lf 8043645202929371578414) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 120952655151152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 909817289648767012) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 1080981571400237142) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 9150593972437638709312) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1044950569250971730) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 8560136018197622521894) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 9150449830861283524624) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1486246156383641610) (lf 1099000913752653832) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16846250187) (lf 7674692286165279014920) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 7748479288848530505784) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 90119) (lf 3178821) (lf 8117459208518689669180) (lf 90119)) (node (lf 4362346513) (lf 837761900137103388) (lf 4362346513) (lf 4362346513)) (node (lf 14765654156) (lf 945832893937762316) (lf 14765654156) (lf 14765654156)) (node (lf 16040943823) (lf 666609717912698892) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342585993) (lf 3457393) (lf 11342585993) (lf 11342585993)) (node (lf 12617810060) (lf 1116994973444538426) (lf 12617810060) (lf 12617810060)) (node (lf 16376365266) (lf 90166329540644) (lf 16376365266) (lf 16376365266)) (node (lf 16577880247) (lf 7674647256766074994708) (lf 16577880247) (lf 16577880247))) (node (node (lf 82209907429036952849055752) (lf 136352529449080) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7010591510958326464662) (lf 9150666020136072118318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 860290895269298232) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719037) (lf 7674674287159932289060) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 8264843985735028801552) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 9150666042126304673878) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986815079) (lf 6051162634893771505672) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 891816085010481200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3359055) (lf 9003056046445689634876) (lf 1089541)) (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297806) (lf 738671709124853780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 76973062094860) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1663115) (lf 3391869) (lf 1663115) (lf 1663115)) (node (lf 1369155862660497424) (lf 1080981569588297814) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215052822) (lf 1004400584578973734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950812216) (lf 846758099712180244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013707411) (lf 981891933365026870) (lf 12013707411) (lf 12013707411)) (node (lf 12953526441) (lf 9150666024534118629430) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 122608163684412) (lf 1827023) (lf 1827023)) (node (lf 909375) (lf 909817290588504100) (lf 909375) (lf 909375))) (node (node (lf 51131384569869) (lf 6862972500923845558288) (lf 51131384569869) (lf 51131384569869)) (node (lf 21744091140) (lf 666607518017028104) (lf 21744091140) (lf 21744091140)) (node (lf 1908841) (lf 738665111585325064) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 127550328864816) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3277145) (lf 11074183301) (lf 11074183301)) (node (lf 819750800968704134) (lf 9298023790048298139676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16174948559) (lf 1004417076045676564) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 8560226075896518934540) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246853) (lf 878304191582781456) (lf 10537246853) (lf 10537246853)) (node (lf 3825623061) (lf 9150404811357684154414) (lf 3825623061) (lf 3825623061)) (node (lf 67626072629275) (lf 1099000915765919782) (lf 67626072629275) (lf 67626072629275)) (node (lf 2056315) (lf 1098959680724369428) (lf 2056315) (lf 2056315))) (node (node (lf 10537312389) (lf 1008913531800387648) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 9298239979323086733370) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1044946177043005514) (lf 942183) (lf 942183)) (node (lf 1827007) (lf 828753594659766310) (lf 1827007) (lf 1827007))) (node (node (lf 8117414157133615939732) (lf 7084387473004291375120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027382921) (lf 1004413776705437704) (lf 14027382921) (lf 14027382921)) (node (lf 15638241449) (lf 6936804508817045258248) (lf 15638241449) (lf 15638241449)) (node (lf 3326245) (lf 846774593728774194) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468516) (lf 1008901985317683246) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1522279352254488594) (lf 1004400584444756004) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16712114419) (lf 6789149498030877360148) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 981891931620196380) (lf 11745222791) (lf 11745222791)) (node (lf 7852236821) (lf 9298023799943902789678) (lf 7852236821) (lf 7852236821)) (node (lf 68725718605853) (lf 12818677808) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 990882084149395492) (lf 2072701) (lf 2072701))) (node (node (lf 10805747849) (lf 1008926176385433690) (lf 10805747849) (lf 10805747849)) (node (lf 139101174472861) (lf 9298276011418640646208) (lf 139101174472861) (lf 139101174472861)) (node (lf 1876069) (lf 1099000918718709842) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1098969576329019430) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 9298086833846011674640) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 738667311078342668) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 8560136001704948105224) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 9518673074317735018500) (lf 3293509) (lf 8560199080687033729084) (lf 9518673074317735018500)) (node (lf 10805813393) (lf 981877088213221404) (lf 10805813393) (lf 10805813393)) (node (lf 43435743043599) (lf 990868890211549196) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 6789140486433576091660) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 11142328850567662002190) (lf 981890283158061120) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16376365204) (lf 1004423674189283364) (lf 16376365204) (lf 16376365204)) (node (lf 9150697582724241866934) (lf 801722104780570644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 936836693155233932) (lf 878307492130979886) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 8855274924974350483510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 1004417078461595704) (lf 2072797) (lf 2072797)) (node (lf 1153060609606975676) (lf 8560118002699601379364) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111123) (lf 783718703803252752) (lf 14698111123) (lf 14698111123)) (node (lf 869299194305118368) (lf 9298240000213807661152) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 6051198663690790535176) (lf 7986798663) (lf 7986798663)) (node (lf 3260681) (lf 990895278289027120) (lf 3260681) (lf 3260681)))) (node (node (node (lf 73733) (lf 3211601) (lf 1044949469739286608) (lf 73733)) (node (lf 125355601207428) (lf 8264961085922410414108) (lf 125355601207428) (lf 125355601207428)) (node (lf 62128917192783) (lf 105013292957716) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731804368) (lf 9002812825677532119052) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 92487031319406406267060242) (lf 1080983768611553370) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553951382) (lf 1004406082137194534) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 9002902902068126203924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 1135014320695902262) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780456) (lf 8855301948771138011194) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095537184) (lf 1098983325056270396) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 8560226089090658467876) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 8043564121643404345360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1468229559387799623) (lf 1004392885984198664) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13282196226605860044900) (lf 6789149491433807593480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 1099005860212703280) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 8855446047466539712540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1974481) (lf 1044916484390510612) (lf 1974481) (lf 1974481)) (node (lf 16577880243) (lf 990868891083964428) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 963877532305375248) (lf 1171471) (lf 1171471)) (node (lf 7852236851) (lf 7896044228741662457902) (lf 7852236851) (lf 7852236851)) (node (lf 121510733439179) (lf 122607894986800) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 7674593222366639472676) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237139) (lf 963883583041880142) (lf 1237139) (lf 1237139)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 13060808272824844976162) (lf 945870277333106768) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 8658067569) (lf 91266713255974) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 8855274904083629555728) (lf 270363) (lf 270363)) (node (lf 13960265864) (lf 122604674023432) (lf 13960265864) (lf 13960265864)) (node (lf 16712016041) (lf 7748461248061741924360) (lf 16712016041) (lf 16712016041)) (node (lf 3326247) (lf 8117477217419641045042) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188959098322862084) (lf 3178857) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1532079) (lf 837769597523804214) (lf 1532079) (lf 1532079)) (node (lf 14430134419) (lf 1004406082002976804) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 828743699055116308) (lf 16712114405) (lf 16712114405))) (node (node (lf 9346855575561) (lf 1135014318951071772) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966112276) (lf 8855364992568851546158) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1567320846287716380) (lf 134155384815664) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366109) (lf 6789203550022498926628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 828750302433935496) (lf 1080987068958376032) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 516155) (lf 8265123242996786741326) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 7248535640) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 97862440861744) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 9150548910053085855760) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 1004393985764278284) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868458) (lf 936823496532164616) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3391803) (lf 8560226100085774745656) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 9002947960054632546364) (lf 1597573)) (node (lf 1581217) (lf 1134999475544096796) (lf 1581217) (lf 1581217)) (node (lf 100949364644900102929432590) (lf 1044957718492545036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856946225) (lf 738667311950757900) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 1135012670488936512) (lf 16040452263) (lf 16040452263)) (node (lf 48934106587159) (lf 105014367191076) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621122649) (lf 7674674278363839266836) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 3422724115) (lf 1008913530592428078) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 9298023804341949300790) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004423675531460664) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 7674692301558441803812) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 927833891879370768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231119008) (lf 122606687084582) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 108857557303344) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3227987) (lf 9003056057440805912656) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 8264979100320919928860) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513271053890756686) (lf 828743699524943892) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663492304) (lf 8560117989505461846028) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1206980094170578948) (lf 3441023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213598867) (lf 1117015864165466208) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297302) (lf 1004418176765280294) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283577) (lf 9002947938064399990804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 981891933633462330) (lf 1220629) (lf 1220629)) (node (lf 12685107379) (lf 8855401027962940342330) (lf 12685107379) (lf 12685107379)) (node (lf 1013431976714698912) (lf 108858899685446) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056431) (lf 90167201955876) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 9297942718657935556624) (lf 103914654638229) (lf 103914654638229)) (node (lf 14430101703) (lf 801715506838388744) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068098148) (lf 936823494652854280) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522845) (lf 7674674294856513683506) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 101716168335497) (lf 9298239962830412316700) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174948497) (lf 1099000914557960212) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056519836713138) (lf 6789140490831622602772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301723147) (lf 1116999919636250640) (lf 5301723147) (lf 5301723147)) (node (lf 4094107685) (lf 9150422825756193669166) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675210) (lf 122608834625584) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 801730896981262372) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1117005970372755534) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 8265123235300205346880) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 114356457824336) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 6936804525309719674918) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 7896071233846752313360) (lf 221199) (lf 221199)) (node (lf 1663051) (lf 1044957718224109576) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 828737105475076104) (lf 8255283307) (lf 8255283307)) (node (lf 3522863) (lf 9003056040948131495986) (lf 3522863) (lf 3522863)))) (node (node (node (lf 145136608681988) (lf 3342697) (lf 145136608681988) (lf 145136608681988)) (node (lf 1925307) (lf 1080963977402253366) (lf 1925307) (lf 1925307)) (node (lf 133605361377491) (lf 909832139095752740) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 81369766428692) (lf 8121147479) (lf 8121147479))) (node (node (lf 26939175837705) (lf 107214867333178) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 9298122879135705120814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810651) (lf 1004411580500721714) (lf 1810651) (lf 1810651)) (node (lf 114852675792889672658419772) (lf 7748434241857140441124) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 101165808402568) (lf 1135039060579942512) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564859) (lf 9150666037728258162766) (lf 1564859) (lf 1564859)) (node (lf 958565) (lf 120953527591004) (lf 958565) (lf 958565)) (node (lf 3162371) (lf 846777889042399280) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 8855446040869469945872) (lf 1826967) (lf 1826967)) (node (lf 14832771275) (lf 1004400582834143244) (lf 14832771275) (lf 14832771275)) (node (lf 7584211047) (lf 1044909887589253128) (lf 7584211047) (lf 7584211047)) (node (lf 3350935) (lf 990893079266000952) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 1044936275868319800) (lf 90117)) (node (lf 2214830097) (lf 9298275985030361579536) (lf 2214830097) (lf 2214830097)) (node (lf 13960298636) (lf 909804096918732812) (lf 13960298636) (lf 13960298636)) (node (lf 16175194343) (lf 6936642381429482881036) (lf 16175194343) (lf 16175194343))) (node (node (lf 11342520453) (lf 3285391) (lf 11342520453) (lf 11342520453)) (node (lf 1351821) (lf 981886984623177786) (lf 1351821) (lf 1351821)) (node (lf 14832787605) (lf 945846088077295652) (lf 14832787605) (lf 14832787605)) (node (lf 16712130775) (lf 6789203541226405904404) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907356971112272592904) (lf 123156577386531) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669491) (lf 8855446057362144362542) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 1044957721042681906) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245757) (lf 6936804524210208047140) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107144219) (lf 6862891436130552741904) (lf 6107144219) (lf 6107144219)) (node (lf 96716463925156082222497824) (lf 8855446079352376918102) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 134155989721252) (lf 1099005867393450088) (lf 134155989721252) (lf 134155989721252)) (node (lf 3285391) (lf 1044936275599491120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3244363) (lf 8560280145480326545468) (lf 1597579)) (node (lf 303139) (lf 7895990175650529263644) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 1098955282677751820) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 846753699786522636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688721) (lf 1135020367070330958) (lf 62125695688721) (lf 62125695688721)) (node (lf 47834326425623) (lf 1099000915631702052) (lf 47834326425623) (lf 47834326425623)) (node (lf 66527500640313) (lf 9002839851673342902292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570453523) (lf 878307492667850806) (lf 5570453523) (lf 5570453523)) (node (lf 12416639145) (lf 8855446061760190873654) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 1004411581171810364) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 9002857874867945439268) (lf 1007711) (lf 1007711))) (node (node (lf 33537050976269) (lf 1116985076229275664) (lf 33537050976269) (lf 33537050976269)) (node (lf 2654212) (lf 860264503768612872) (lf 2654212) (lf 2654212)) (node (lf 16577781927) (lf 6789140484234552836104) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 114356457701424) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 1099005860212736104) (lf 11074084997)) (node (lf 127005875314855) (lf 8265006121918684200988) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206735) (lf 1004411578487455764) (lf 15101206735) (lf 15101206735)) (node (lf 7718199347) (lf 846753701665669132) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 107213659176976) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322962) (lf 7084369475098456277038) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 105014501408806) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 9003001981259928535060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537312389) (lf 927848738507571264) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 9150593969139103825978) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876645) (lf 122609103208522) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 9003056033251550101540) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730829) (lf 8855256889685120040976) (lf 121508719730829) (lf 121508719730829)) (node (lf 15503777927) (lf 1004406080123928584) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 6936777487219280986120) (lf 16175145189) (lf 16175145189)) (node (lf 3195173) (lf 846774592386596914) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 927837192024866862) (lf 128104447385737) (lf 128104447385737)) (node (lf 1522279352254513235) (lf 122606552743972) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8389566565) (lf 738671709997269012) (lf 8389566565) (lf 8389566565))) (node (node (lf 13892722831) (lf 878307490923020316) (lf 13892722831) (lf 13892722831)) (node (lf 7852204053) (lf 8265006131814288850990) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 127556167467056) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 936838887815643172) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659209) (lf 1117010363385823267) (lf 10134659209) (lf 10134659209)) (node (lf 16980091067) (lf 9298167925027583557696) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1044957723190165586) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 846767996659007526) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 9298023783451228373008) (lf 1319067) (lf 1319067)) (node (lf 1486246157188947978) (lf 666609717040283660) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 2056427) (lf 7748479262460251439112) (lf 2056427) (lf 2056427)) (node (lf 3424565) (lf 846777890921480248) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 8560181066288524214332) (lf 155655)) (node (lf 6509830161) (lf 864783497901375516) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 1004418175020449804) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 1135009371954053178) (lf 1433647) (lf 1433647)) (node (lf 14765670548) (lf 122606553071652) (lf 14765670548) (lf 14765670548)) (node (lf 16577781975) (lf 7748434233061047418900) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 138551552704636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 9298239972726016966702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1004406083345154104) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 7748461263454904713252) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550643867) (lf 8855139796094808195088) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 9298239994716249522262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047274567) (lf 6789032397843495747592) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 936852081955274800) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3457359) (lf 1098981670956924988) (lf 872488965)) (node (lf 1315106069256880132) (lf 9150368772665060474908) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125265038) (lf 1004392886789505044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 1098955282677366796) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1117010366607327318) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 860288695038050342) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 8560136008302017871892) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184553) (lf 9298239977124063477814) (lf 136902151184553) (lf 136902151184553)) (node (lf 1843297) (lf 1044940129527726140) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 8560199067492894195748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 7084333429808762830864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630279) (lf 1004384089891045384) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 8560027915313891016712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 7248478256) (lf 3277077) (lf 3277077)))) (node (node (node (lf 738671712145571973) (lf 3342681) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1035927981531660455) (lf 8265069172313467502620) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 132506252353743) (lf 945837291984273428) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662547) (lf 936825695555420172) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246853) (lf 864770297587589136) (lf 10537246853) (lf 10537246853)) (node (lf 7852204083) (lf 9297978763947629002798) (lf 7852204083) (lf 7852204083)) (node (lf 104576584825608357357961242) (lf 105015306240048) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 747687701318516772) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 7896134310629814681664) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 1044957722653294666) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 846767993437683750) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 7600896307069098344464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15637995657) (lf 936823495659749384) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 7305739390291907379208) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 9002857882564526833714) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 1044928033423917192) (lf 1080959579355742254) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12470512453668972421138) (lf 860288694903832612) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16980549875) (lf 6936723450620822208532) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 1008913529384468508) (lf 13892706439) (lf 13892706439)) (node (lf 7852040213) (lf 7896134300734210031662) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 7248535600) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 1044925280483147812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416458901) (lf 1080983770423492698) (lf 12416458901) (lf 12416458901)) (node (lf 16980091037) (lf 8043744299713359953998) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 120952655151192) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 828760191729549360) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 8043744265628499492880) (lf 1826977) (lf 1826977)) (node (lf 15772377291) (lf 1004392886252634124) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 846751503984590856) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506487) (lf 891813887195267128) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 8117504244514963456060) (lf 1106053)) (node (lf 12953329821) (lf 1008898685977493532) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465414) (lf 1004423672578670604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855513644349823500462) (lf 7674584201973245181964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 1008911880922333248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1044940127917113380) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929))) (node (node (lf 936836693155217544) (lf 927848737299611694) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515577) (lf 7896071254737473241142) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 1004418177973239864) (lf 1810589) (lf 1810589)) (node (lf 1153060609606779068) (lf 828752498637864996) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550627467) (lf 819747500822282256) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151800) (lf 9298276029010826690656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 666607514862911496) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 1044938474622779440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 114356457766992) (lf 1409392645)) (node (lf 1368103) (lf 8855256896282189807644) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 81370236190740) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541480) (lf 6936804511016068513804) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 1117012565630582874) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1004411579695415334) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 9002920916466635718676) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 878307492936286266) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 9298023806540972556346) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 106390194929471084095471648) (lf 1099000917242314812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 936838889694953508) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 8264925050528321617936) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757849094) (lf 860278797419986952) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1621357445551800420) (lf 6936723444023752441864) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440925) (lf 134148204101680) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 9150593952646429409308) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712273) (lf 1044957719029415956) (lf 1712273) (lf 1712273)) (node (lf 16846315731) (lf 1098955282677858316) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 981891930814890000) (lf 1140973579) (lf 1140973579)) (node (lf 3422855189) (lf 8043618181331607306286) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 103358321360944) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 8560036937906308562980) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 981897981551394894) (lf 1237127) (lf 1237127)) (node (lf 4362575901) (lf 8265105220901695832128) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 114355585351760) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 1098969576328527910) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 9150422809263519252496) (lf 270359) (lf 270359)) (node (lf 127557309087880) (lf 990866691188293640) (lf 127557309087880) (lf 127557309087880)) (node (lf 9150666052579048063144) (lf 828737104132898824) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359023) (lf 9002947954557074407474) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188959098322862084) (lf 3211625) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433739) (lf 864791195288076342) (lf 1433739) (lf 1433739)) (node (lf 16309248211) (lf 891817740586237988) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 846758097833033748) (lf 16980549861) (lf 16980549861))) (node (node (lf 44531361898509) (lf 95668786282531) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716799950965997588) (lf 9150512897748741242926) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15101305051) (lf 1004403883919212594) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 6936777502612443775012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970997764232) (lf 1117015865977405536) (lf 87970997764232) (lf 87970997764232)) (node (lf 516151) (lf 8855446074954330406990) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 14966161496) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 1044932977064558640) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 9298122862643030704144) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 105012756086796) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441399517284) (lf 9002947931467330224136) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440955) (lf 936849884811231288) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 8560235109484052758588) (lf 1138823)) (node (lf 1843361) (lf 6715398554930970476572) (lf 1843361) (lf 1843361)) (node (lf 100949364644899552838074382) (lf 105012756578316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084186217) (lf 9002749775282748817420) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 16040452239) (lf 963883581229940814) (lf 16040452239) (lf 16040452239)) (node (lf 65426915254343) (lf 90167202013220) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077785) (lf 7748461254658811691028) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570207763) (lf 1080971124630487086) (lf 5570207763) (lf 5570207763)) (node (lf 8120705081) (lf 8265069186607118663734) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 1044940129259290680) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 846766895805202468) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 963862688898400272) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 14965792816) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 666607518889443336) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 108858899480624) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3277139) (lf 1098992666073202768) (lf 172037)) (node (lf 100617059377319) (lf 8855274910680699322396) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791076880) (lf 1004403881905946644) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1990771) (lf 9002839847275296391180) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094371930116) (lf 3473791) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 102266796662930) (lf 1135030262674980960) (lf 102266796662930) (lf 102266796662930)) (node (lf 189122443157590) (lf 122606687289382) (lf 189122443157590) (lf 189122443157590)) (node (lf 136905641238713) (lf 945837292856688660) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243008891726479364) (lf 1008913531397734458) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103916399648923) (lf 8265123232001670463546) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 122608834936902) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 1098968476817227812) (lf 2056415) (lf 2056415))) (node (node (lf 121508719763613) (lf 6863008529720864587792) (lf 121508719763613) (lf 121508719763613)) (node (lf 15503843527) (lf 1004400582565707784) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 74772696662024) (lf 16175145191) (lf 16175145191)) (node (lf 3359007) (lf 7748461271151486107698) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160359) (lf 9298275991627431346204) (lf 128105521160359) (lf 128105521160359)) (node (lf 16175079633) (lf 860278799299035172) (lf 16175079633) (lf 16175079633)) (node (lf 2007157) (lf 6936714443421567451156) (lf 2007157) (lf 2007157))) (node (node (lf 3154239495) (lf 1135014318145765392) (lf 3154239495) (lf 3154239495)) (node (lf 4094107669) (lf 9297996778346138517550) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 122609103093808) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 828752495148138532) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 1135020368882270286) (lf 14429642899) (lf 14429642899)) (node (lf 12953559227) (lf 8855419045659984740416) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 1098992666073096272) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 828753596807315494) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 8043645186436697161744) (lf 778267) (lf 778267)) (node (lf 50033081278475) (lf 105012488142856) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795)) (node (lf 3244337) (lf 1098976173398786098) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11342520455) (lf 3178861) (lf 11342520455) (lf 11342520455)) (node (lf 1925259) (lf 1116992774421282870) (lf 1925259) (lf 1925259)) (node (lf 120410953375891) (lf 909817291058266148) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 990873288056373268) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 105564391079971) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 8265123225404600696878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 1004413779524010034) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 801730899531415588) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165808386184) (lf 1135043458626453624) (lf 101165808386184) (lf 101165808386184)) (node (lf 1564855) (lf 9298239990318203011150) (lf 1564855) (lf 1564855)) (node (lf 827429) (lf 127556167499880) (lf 827429) (lf 827429)) (node (lf 3187075) (lf 909828284765110320) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 9150593946049359642640) (lf 1564815) (lf 1564815)) (node (lf 14027415693) (lf 1004403881369075724) (lf 14027415693) (lf 14027415693)) (node (lf 7584211023) (lf 1098953083654602760) (lf 7584211023) (lf 7584211023)) (node (lf 3375425) (lf 1044936275599753272) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1098979471933669432) (lf 155653)) (node (lf 4362346525) (lf 783718704608559132) (lf 4362346525) (lf 4362346525)) (node (lf 120960239353996) (lf 1004413776973873164) (lf 120960239353996) (lf 120960239353996)) (node (lf 16175194319) (lf 7674512144379207122956) (lf 16175194319) (lf 16175194319))) (node (node (lf 1122437) (lf 3375473) (lf 1122437) (lf 1122437)) (node (lf 1548429) (lf 1008908582387449914) (lf 1548429) (lf 1548429)) (node (lf 16443400341) (lf 1004418176631062564) (lf 16443400341) (lf 16443400341)) (node (lf 16712130743) (lf 6936777493816350752788) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849072140) (lf 123158389915744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107859607) (lf 9150593962542034059310) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 122607492759602) (lf 1843421) (lf 1843421)) (node (lf 139105067049149) (lf 7305739405685070168100) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241712) (lf 9150593984532266614870) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 134148204101727) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 101162317971504) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3260747) (lf 990895279363031100) (lf 1597587)) (node (lf 319523) (lf 8043564128240474112028) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 1099000914021089292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 936825693676109836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 62126769446929) (lf 981902377785966678) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003799) (lf 122606686961702) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950943320) (lf 7305757411287486660628) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10134659219) (lf 927848737836482614) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 9150593966940080570422) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 1004413780195098684) (lf 1827035) (lf 1827035)) (node (lf 1007679) (lf 891802893421166628) (lf 1007679) (lf 1007679))) (node (node (lf 51129237020685) (lf 1134999474738790416) (lf 51129237020685) (lf 51129237020685)) (node (lf 21744091140) (lf 630578720997998600) (lf 21744091140) (lf 21744091140)) (node (lf 15503777959) (lf 6936714436824497684488) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 1098992666072973360) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 8855301932278463594524) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174948559) (lf 1004413777510744084) (lf 16174948559) (lf 16174948559)) (node (lf 111830139851395719213236274) (lf 8560136003903971360780) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10537279629) (lf 878297594512916496) (lf 10537279629) (lf 10537279629)) (node (lf 4094107699) (lf 8264961095818015064110) (lf 4094107699) (lf 4094107699)) (node (lf 67626072694859) (lf 122606687453222) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315186360) (lf 1044916484659019796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286293) (lf 963877535526600768) (lf 1286293) (lf 1286293)) (node (lf 1548349) (lf 9298167921729048674362) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 990902981514461258) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1098968476817391652) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 9150404794865009737744) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 1004411577682149384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016101) (lf 801715507710803976) (lf 16712016101) (lf 16712016101)) (node (lf 3227941) (lf 8117414167024857743410) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 963865989043896366) (lf 128105521160329) (lf 128105521160329)) (node (lf 1522266157846519826) (lf 860285396368900132) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 13724936103172250681444) (lf 9002749779680795328532) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 927848736091652124) (lf 11745222795) (lf 11745222795)) (node (lf 4093943829) (lf 8855301942174068244526) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057755) (lf 127550328922160) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 945846087204601892) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416376981) (lf 1117010368419266646) (lf 12416376981) (lf 12416376981)) (node (lf 12953559197) (lf 9150666030031676768320) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 115455969452114) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 936839989206581286) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 7896134284241535614992) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 1004384090159480844) (lf 14698537163) (lf 14698537163)) (node (lf 1925323) (lf 846751502642413576) (lf 1925323) (lf 1925323)) (node (lf 3359031) (lf 8560136028093227171896) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 7748542341442337062972) (lf 155659)) (node (lf 6510092321) (lf 927833892684677148) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 76972190007308) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342585993) (lf 3506545) (lf 11342585993) (lf 11342585993)) (node (lf 61026184060967) (lf 927847087629516864) (lf 61026184060967) (lf 61026184060967)) (node (lf 16376283284) (lf 990896932388569124) (lf 16376283284) (lf 16376283284)) (node (lf 16577781943) (lf 801722103438393364) (lf 16577781943) (lf 16577781943))) (node (node (lf 7674566190327676371080) (lf 837765192095219747) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925142) (lf 9298276001523035996206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1004411580903374904) (lf 15101304989) (lf 15101304989)) (node (lf 139104664395965) (lf 828752497295687716) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 9150287701274697891856) (lf 14698127515) (lf 14698127515)) (node (lf 106115557171361) (lf 9298239996915272777818) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274535) (lf 6936606350433440595976) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 945859281344233520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 990900775847395398) (lf 1409359877)) (node (lf 11342749829) (lf 9297942725255005323292) (lf 11342749829) (lf 11342749829)) (node (lf 8781650092016033906830) (lf 860278798225293332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 6789203536828359393292) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 3959873587) (lf 1135024765116842070) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553951430) (lf 1004403883113906214) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445145505848) (lf 846758101054357524) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 1080971125167358006) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 9298276005921082507318) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800657) (lf 1044957721713770556) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105595) (lf 936838888352776228) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 7600842263873569800208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687948871) (lf 860277697908342792) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 738665112927502344) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326229) (lf 134148203937840) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 8855364982673246896156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132505178595473) (lf 1004418175557320724) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443662515) (lf 990868890010189836) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155205) (lf 878307490117713936) (lf 1155205) (lf 1155205)) (node (lf 4094058533) (lf 7084387489496965791790) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357895706) (lf 122607492284464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 6936723459416915230756) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 1116999922857476160) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 8265069192104676802624) (lf 4094124061) (lf 4094124061)) (node (lf 876579) (lf 111057922941002) (lf 876579) (lf 876579)) (node (lf 2105473) (lf 936839987327270950) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 7896044212248988041232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638077577) (lf 945830694914506760) (lf 15638077577) (lf 15638077577)) (node (lf 136905372803241) (lf 7453313342881852227592) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 8117459203021131530290) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 1116988376374771758) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698602707) (lf 1004403882979688484) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 747678909252026388) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 1080971123422527516) (lf 13892968591) (lf 13892968591)) (node (lf 11363464596172407341076) (lf 8043708253324154880046) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1567320846489067610) (lf 134153237332016) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732019293) (lf 90167201628196) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416360585) (lf 1117012567442522202) (lf 12416360585) (lf 12416360585)) (node (lf 1135012671898730652) (lf 8265105228598277226574) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 127550328922200) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 846774590507466800) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 8265105194513416765456) (lf 1269911) (lf 1269911)) (node (lf 14698504331) (lf 860278797688422412) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 9002857859474782650376) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 909828285704781880) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8560226102284798001212) (lf 1138821)) (node (lf 15100813469) (lf 1080956280015552540) (lf 15100813469) (lf 15100813469)) (node (lf 100948774286038799349235726) (lf 1044940126306500620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1974385) (lf 738667310608580620) (lf 1974385) (lf 1974385))) (node (node (lf 1812045835) (lf 3309941) (lf 1812045835) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 1080969474960392256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 1044925280483532836) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295513) (lf 6936804515414115024916) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1204243) (lf 963877534318641198) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 8265006136212335362102) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 105015709204536) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 9002839860469435924516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14698111115) (lf 837761899331797008) (lf 14698111115) (lf 14698111115)) (node (lf 9445602264933595545760) (lf 9298276037806919712880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 103361341259824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 990906274479308880) (lf 2483134469)) (node (lf 56628540203047) (lf 9297978754052024352796) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843434513) (lf 122605479002132) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124957392) (lf 7674674273965792755724) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1206973497100812292) (lf 3383707) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 1135026964140097626) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1004413778718703654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 8560226080294565445652) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 927848738104918074) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 8265069188806141919290) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471083827036192) (lf 122608834773062) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105535) (lf 9002947946860493013028) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 8855220860888101011472) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229558850871302) (lf 1004393985495842824) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621361843598311524) (lf 828737101985349640) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473693) (lf 6936804531906789441586) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3244381) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 9298167905236374257692) (lf 92919941079177) (lf 92919941079177)) (node (lf 16175079633) (lf 81371108990996) (lf 16175079633) (lf 16175079633)) (node (lf 16846315699) (lf 738671705970737172) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 1008913528579162128) (lf 3154255887) (lf 3154255887)) (node (lf 7852154917) (lf 8264979110216524578862) (lf 7852154917) (lf 7852154917)) (node (lf 121510733439131) (lf 105015977410608) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 747687705345048612) (lf 16980599027) (lf 16980599027))) (node (node (lf 1499287) (lf 1008919579315667022) (lf 1499287) (lf 1499287)) (node (lf 8389140541) (lf 8855401031261475225664) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 990906273606893648) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 6789203551122010554406) (lf 8658067521) (lf 8658067521))) (node (node (lf 778273) (lf 9297996761853464100880) (lf 778273) (lf 778273)) (node (lf 15570878600) (lf 1044940126038065160) (lf 15570878600) (lf 15570878600)) (node (lf 1925227) (lf 8117396129536604045320) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 9002956961756329164850) (lf 3457327) (lf 3457327)))) (node (node (node (lf 145136138895364) (lf 3260777) (lf 145136138895364) (lf 145136138895364)) (node (lf 1925295) (lf 963870387090407478) (lf 1925295) (lf 1925295)) (node (lf 14698569875) (lf 891802892548751396) (lf 14698569875) (lf 14698569875)) (node (lf 1135043461982863588) (lf 891794094777827348) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44533509398543) (lf 107214062026798) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 9298086850338686091310) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 860290894866645042) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 7305712384087305895972) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165808402580) (lf 1135030264486920288) (lf 101165808402580) (lf 101165808402580)) (node (lf 516143) (lf 9150593980134220103758) (lf 516143) (lf 516143)) (node (lf 893029) (lf 134155384815704) (lf 893029) (lf 893029)) (node (lf 17248821441) (lf 97863783039024) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 8855419019271705673744) (lf 1237135) (lf 1237135)) (node (lf 129207314768011) (lf 122604942131212) (lf 129207314768011) (lf 129207314768011)) (node (lf 1639378441600868452) (lf 1044909887320686600) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506491) (lf 9002947957855609290808) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 990895278289256508) (lf 1204359)) (node (lf 12953329809) (lf 6862972507520915324956) (lf 12953329809) (lf 12953329809)) (node (lf 114912858300615) (lf 76973062479884) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 747674511205515276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 1071961176664227982) (lf 1008919577503727694) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 122606553235492) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 828743701202665492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422740499) (lf 1116999921649516590) (lf 3422740499) (lf 3422740499)) (node (lf 106115288719529) (lf 8265105215404137693238) (lf 106115288719529) (lf 106115288719529)) (node (lf 778331) (lf 1044957721445335096) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 8117414159328276348964) (lf 1056863) (lf 1056863))) (node (node (lf 15944730714125) (lf 981877087407915024) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 122607492390962) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 9002677715489687502856) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 1098987168514752560) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3359063) (lf 1098993765584830546) (lf 303109)) (node (lf 96218610196615) (lf 9297996768450533867548) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271052884099088) (lf 860290892853379092) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679251) (lf 7305757406889440149516) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3506559) (lf 10537246859) (lf 10537246859)) (node (lf 133053390700723) (lf 1117024660258488432) (lf 133053390700723) (lf 133053390700723)) (node (lf 189124053770326) (lf 990896932522786854) (lf 189124053770326) (lf 189124053770326)) (node (lf 141303956185273) (lf 9002956945263654748180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312403) (lf 1080971125435793466) (lf 10537312403) (lf 10537312403)) (node (lf 12685107355) (lf 8855419042361449857082) (lf 12685107355) (lf 12685107355)) (node (lf 9445746397716005126304) (lf 1098987168514957382) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056383) (lf 8560280132286187012132) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 7084369458605781860368) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893165191) (lf 828737102455177224) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 74774038839304) (lf 16712016103) (lf 16712016103)) (node (lf 3408159) (lf 828760193877082162) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 819750800967778350) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 1004393987374891044) (lf 1728595) (lf 1728595)) (node (lf 8121131123) (lf 7674584206371291693076) (lf 8121131123) (lf 8121131123))) (node (node (lf 5301723143) (lf 107213659275292) (lf 5301723143) (lf 5301723143)) (node (lf 7852236857) (lf 7600923345159537033262) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 122609505796144) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 846766893926055972) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 981902379597906006) (lf 12282159239) (lf 12282159239)) (node (lf 106115557187741) (lf 9298140903429819285568) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 115455096979538) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 828753598149492774) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 8265006115321614434320) (lf 188431) (lf 188431)) (node (lf 1486246157188972619) (lf 74774039224328) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16040943819) (lf 7305757404690416893960) (lf 16040943819) (lf 16040943819)) (node (lf 3326257) (lf 7305757431078695960632) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122439) (lf 3195245) (lf 1122439) (lf 1122439)) (node (lf 12550791307) (lf 1135007172930797622) (lf 12550791307) (lf 12550791307)) (node (lf 133605092909203) (lf 1004413778584485924) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 1044916484390125588) (lf 7986667575) (lf 7986667575))) (node (node (lf 44533509398541) (lf 113262785265742) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 8855419035764380090414) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 1004418177570586674) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 8560090981101837107236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 756690508969115664) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 8265123247394833252438) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 127550597431391) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 936849882931986480) (lf 3195139) (lf 3195139))) (node (node (lf 1826959) (lf 9298167898639304491024) (lf 1826959) (lf 1826959)) (node (lf 14832722061) (lf 1004406080392364044) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 6051198665889813790732) (lf 7584210991) (lf 7584210991)) (node (lf 3408193) (lf 101162318233656) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7453376421863937851452) (lf 286725)) (node (lf 6509830173) (lf 819747501627588636) (lf 6509830173) (lf 6509830173)) (node (lf 14765605004) (lf 936825694683004940) (lf 14765605004) (lf 14765605004)) (node (lf 16175194287) (lf 666609716570521612) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342520453) (lf 3441009) (lf 11342520453) (lf 11342520453)) (node (lf 12684927117) (lf 1080966176425508922) (lf 12684927117) (lf 12684927117)) (node (lf 16443482261) (lf 105014367027236) (lf 16443482261) (lf 16443482261)) (node (lf 16577880279) (lf 7305712375291212873748) (lf 16577880279) (lf 16577880279))) (node (node (lf 82209907429036952849072136) (lf 131954482937968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802102669479) (lf 9298167915131978907694) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 1099000916571226162) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719069) (lf 7453313358275015016484) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 7600761199080276983824) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 9298167937122211463254) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 134155384815724) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 1098979471933243440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873778601320824964) (lf 3293515) (lf 1044938474891575356) (lf 873778601320824964)) (node (lf 417827) (lf 8264925057125391384604) (lf 417827) (lf 417827)) (node (lf 8191291231262545068174) (lf 860277698713649172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184976) (lf 990868890009862156) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624369291) (lf 3375485) (lf 13624369291) (lf 13624369291)) (node (lf 1369155863667154990) (lf 1008923975550238806) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 103367511432038939215151126) (lf 860285396503117862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943288) (lf 7674692292762348781588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403094675) (lf 963877534855512118) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 9298167919530025418806) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 1004418178241675324) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 7674755351953225105444) (lf 974959) (lf 974959))) (node (node (lf 51131384569877) (lf 6715398548333900709904) (lf 51131384569877) (lf 51131384569877)) (node (lf 21744091140) (lf 1004379691844468744) (lf 21744091140) (lf 21744091140)) (node (lf 9076870068535266164902) (lf 7674584199774221926408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 115455969345584) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 9150449837458353291292) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448465) (lf 936830092729516052) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 846753703007846412) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187981) (lf 878301992559493136) (lf 1187981) (lf 1187981)) (node (lf 3825623077) (lf 8855256906177794457646) (lf 3825623077) (lf 3825623077)) (node (lf 50033349713947) (lf 1098983323579875366) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153058410180968632) (lf 9003056024455457079316) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1220741) (lf 981891934036115520) (lf 1220741) (lf 1220741)) (node (lf 4362575931) (lf 9150666026733141884986) (lf 4362575931) (lf 4362575931)) (node (lf 876647) (lf 990902975072010314) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 801731996492890150) (lf 1958079) (lf 1958079))) (node (node (lf 8117288054694580748428) (lf 9297978747454954586128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638077639) (lf 909801897895477256) (lf 15638077639) (lf 15638077639)) (node (lf 136904835899561) (lf 9002812823478508863496) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 8560136024794692288562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 981880387553411118) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1522279351986053138) (lf 801730900001177636) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 139104933028083) (lf 747678905225494548) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 963877533110681628) (lf 13892706443) (lf 13892706443)) (node (lf 7852236837) (lf 9150449847353957941294) (lf 7852236837) (lf 7852236837)) (node (lf 53332555816989) (lf 127558314950704) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 90165859450916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416376969) (lf 1135024766928781398) (lf 12416376969) (lf 12416376969)) (node (lf 16980123837) (lf 9298239982621621616704) (lf 16980123837) (lf 16980123837)) (node (lf 1089999768121016514) (lf 122609640243282) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050849) (lf 91266713583654) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 860277698176778252) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 8117414143935113560072) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408183) (lf 846777892263657528) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 8117477222917199183932) (lf 286731)) (node (lf 1319069) (lf 963862689703706652) (lf 1319069) (lf 1319069)) (node (lf 61028197556295) (lf 122604942458892) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 6567779557548658819084) (lf 16040911023) (lf 16040911023))) (node (node (lf 1384585) (lf 3539313) (lf 1384585) (lf 1384585)) (node (lf 11142328850567662002214) (lf 963875884648546368) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134155184259220) (lf 990882084351082532) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577650871) (lf 8560090972305744085012) (lf 16577650871) (lf 16577650871))) (node (node (lf 936828446616682632) (lf 864786790262095907) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 8264979114614571089974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 1004413779926663224) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 8117396144929766834212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 9297861653864642740240) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728441) (lf 9150666047623862812768) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927751) (lf 630578721870413832) (lf 7449927751) (lf 7449927751)) (node (lf 3227913) (lf 103359999082544) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 1098987168515063878) (lf 2483101701)) (node (lf 15369314469) (lf 7084369465202851627036) (lf 15369314469) (lf 15369314469)) (node (lf 1712209) (lf 1004393986301149204) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 801717706734059532) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (node (lf 7718002739) (lf 1008926174573494362) (lf 7718002739) (lf 7718002739)) (node (lf 999917328870719638) (lf 860290894061338662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955257345633878072) (lf 9002857866071852417044) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161207443) (lf 1116999922186387510) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 7896071256936496496698) (lf 16711622825) (lf 16711622825)) (node (lf 106390194929471084095537232) (lf 122608163848252) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105591) (lf 8117504231320823922724) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 7895990169053459496976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834057990151) (lf 738665112055087112) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 9002749773083725561864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 127550597431344) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981128999046) (lf 8855401011470265925660) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1843409) (lf 122605479329812) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 8560280119092047478796) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286285) (lf 927848735286345744) (lf 1286285) (lf 1286285)) (node (lf 4094058517) (lf 7600896323561772761134) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825607806998102042) (lf 105015708942384) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389615675) (lf 7305658340891777351716) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 1135014321366990912) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 8855365002464456196160) (lf 8389107771) (lf 8389107771)) (node (lf 942115) (lf 1099000918181838922) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 91265371078694) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 8264979093723850162192) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15570960582) (lf 1004418174752014344) (lf 15570960582) (lf 15570960582)) (node (lf 16175145129) (lf 7674674271766769500168) (lf 16175145129) (lf 16175145129)) (node (lf 3309863) (lf 9002902918560800620594) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 1135002774884286510) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16309215443) (lf 860290893927120932) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 801722100888240148) (lf 16980582645) (lf 16980582645))) (node (node (lf 7600842263877932630150) (lf 1116999920441557020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966112292) (lf 8265069182209072152622) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1567305453124927516) (lf 134148203995184) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558125) (lf 1098968476816900132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12416458889) (lf 1135026965952036954) (lf 12416458889) (lf 12416458889)) (node (lf 532543) (lf 8855401038958056620110) (lf 532543) (lf 532543)) (node (lf 860261) (lf 127558314950744) (lf 860261) (lf 860261)) (node (lf 17249018049) (lf 936846584397054000) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 8855401004873196158992) (lf 1269903) (lf 1269903)) (node (lf 15772246155) (lf 747674510333100044) (lf 15772246155) (lf 15772246155)) (node (lf 1639371844329750628) (lf 8560226073697495678984) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359035) (lf 936849883469054008) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 936852083834486844) (lf 1204357)) (node (lf 1319057) (lf 1116985077034582044) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929465358) (lf 1044912086343999500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946281) (lf 8560027917512914272268) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 3252619) (lf 5033271307) (lf 5033271307)) (node (lf 11745419407) (lf 1116998271979421760) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254355) (lf 1044957720103157796) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440295481) (lf 7305739396888977145876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1543675923) (lf 1008901980485435427) (lf 1543675923) (lf 1543675923)) (node (lf 8120639543) (lf 8855301946572114755638) (lf 8120639543) (lf 8120639543)) (node (lf 16980353181) (lf 122607895248952) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609204125884) (lf 7453331372673524531236) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698373275) (lf 864783497096069136) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231151776) (lf 122606552866852) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 6789068426640514777096) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 1098981670956531760) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3195219) (lf 9003002014245277368400) (lf 106501)) (node (lf 10847144907794593103878) (lf 7084387479601361141788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192721) (lf 1004400583371014164) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541456) (lf 828739303156154380) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1206980094371930122) (lf 3408255) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133602945163411) (lf 1080987067146436704) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769431) (lf 1004417077253636134) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 936830093601931284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 963877535123947578) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751533025091610) (lf 8265105217603160948794) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1153045214564942032) (lf 1044957722384859206) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056439) (lf 1044925280483475492) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 9150368766067990708240) (lf 121508719730843) (lf 121508719730843)) (node (lf 1468229559387742214) (lf 105012487651336) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1621361844068098150) (lf 846751500763267080) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490077) (lf 7305739413381651562546) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3277149) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402149) (lf 9150666010240467468316) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206673) (lf 122605479493652) (lf 15101206673) (lf 15101206673)) (node (lf 16309182643) (lf 6567779561946705330196) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 1080971122617221136) (lf 5301739535) (lf 5301739535)) (node (lf 7852154901) (lf 8855274920576303972398) (lf 7852154901) (lf 7852154901)) (node (lf 120410684874907) (lf 122608163455024) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 9002758795676143108132) (lf 16980599019) (lf 16980599019))) (node (node (lf 1761431) (lf 1080977173353726030) (lf 1761431) (lf 1761431)) (node (lf 68723839311901) (lf 9150548936441364922432) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1044957723055947856) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 9002812839971183280166) (lf 8658034801) (lf 8658034801))) (node (node (lf 221207) (lf 7600923328666862616592) (lf 221207) (lf 221207)) (node (lf 15570960520) (lf 1044909887320743944) (lf 15570960520) (lf 15570960520)) (node (lf 7449976939) (lf 8560117987306438590472) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 1098976173398622258) (lf 3506479) (lf 3506479)))) (node (node (node (lf 145136608681990) (lf 3309929) (lf 145136608681990) (lf 145136608681990)) (node (lf 1532043) (lf 1008906383364194358) (lf 1532043) (lf 1532043)) (node (lf 16309182611) (lf 1004411579561197604) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 936830091722620948) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 107214598897718) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 8855401021365870575662) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 1004406082942500914) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 7674647265562168016932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165137297544) (lf 1117024662070427760) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581247) (lf 9298167932724164952142) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1044957723861254236) (lf 7315693605) (lf 7315693605)) (node (lf 9482761497348356702400) (lf 1098976173398310960) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564823) (lf 9298140877041540218896) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 74774039166984) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 945857082723811384) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1044938474623008828) (lf 1597575)) (node (lf 15100813457) (lf 7084333436405832597532) (lf 15100813457) (lf 15100813457)) (node (lf 131405666967751) (lf 122604942622732) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695729) (lf 801717702841729036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624254603) (lf 3506553) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622097) (lf 1080977171541786702) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 1098983323445657636) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528305946681) (lf 8560117993903508357140) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570224147) (lf 1135014320159031342) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 8855401025763917086774) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 122607895412792) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 8560136017098110894116) (lf 1007735) (lf 1007735))) (node (node (lf 51129237069837) (lf 1008898685172187152) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 122610311200831) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 738665108900970504) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 114355115524144) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 127550597431384) (lf 9463472261)) (node (lf 127005338443943) (lf 7896071240443822080028) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271053890756624) (lf 1004406080929234964) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679219) (lf 7674692288364302270476) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 3539327) (lf 10537246859) (lf 10537246859)) (node (lf 133053122240658) (lf 1135039058768003184) (lf 133053122240658) (lf 133053122240658)) (node (lf 189124053827673) (lf 1004423674323501094) (lf 189124053827673) (lf 189124053827673)) (node (lf 1153058410315284712) (lf 990873288056700948) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220755) (lf 1116999922454822970) (lf 1220755) (lf 1220755)) (node (lf 12550824091) (lf 9298140900131284402234) (lf 12550824091) (lf 12550824091)) (node (lf 1153045214564843680) (lf 1099000917913403462) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 990882085223497764) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 7896026197850478526480) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 1004403881100640264) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915945) (lf 1098953083654111240) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 9002839868166017318962) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 837765199477293102) (lf 101716168319113) (lf 101716168319113)) (node (lf 63228026216531) (lf 105014366699556) (lf 63228026216531) (lf 63228026216531)) (node (lf 8389599349) (lf 738671708655091732) (lf 8389599349) (lf 8389599349))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 5301985295) (lf 5301985295)) (node (lf 3825508373) (lf 7896071250339426730030) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 122609640030256) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 891802890870849572) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472891) (lf 8855446067257749012544) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 122609640079442) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 7305757421183091310630) (lf 8657969217) (lf 8657969217))) (node (node (lf 778263) (lf 8855301925681393827856) (lf 778263) (lf 778263)) (node (lf 1486237360290619402) (lf 1098953083654496264) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1958123) (lf 7453331357280361742344) (lf 1958123) (lf 1958123)) (node (lf 3162419) (lf 7674692312553558081592) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11342520455) (lf 3244397) (lf 11342520455) (lf 11342520455)) (node (lf 128655344124042) (lf 864793394311331898) (lf 128655344124042) (lf 128655344124042)) (node (lf 8929206034056095482002) (lf 936838888822538276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 81371108605972) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398537) (lf 117660831776854) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107957927) (lf 9150566940944269787182) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 122607492595762) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 801730900873592868) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1946378251) (lf 6420169578360718196752) (lf 1946378251) (lf 1946378251)) (node (lf 1581121) (lf 8855419057754612645974) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 127558314983528) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 101160975794224) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 9150666003643397701648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832771213) (lf 891789698409218060) (lf 14832771213) (lf 14832771213)) (node (lf 7449731119) (lf 666609713886167052) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 1098979471933505592) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p34095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2164408512d83c607b40bc512b8b0219d2894c8130f5b1fe43d6506d8b4a41b2893c7690e25449642d87d3916a1f4c89051238eea08841cb51218bfa0dd415180d50521447e070811086d30da488ec769072d446e3aa8386a233146c3ae84370a65445e10e8396874b15d41d250898ae6422288ad0fb0ec61d2a889c39b0a52149c1e2417b8eea05ea3efc6b50d7a1d2a089c8a30fbd043e08981e7021d4446024823082f7148c110853e82ef05dc0f2817aa21f04d423f42fb86e60bea886c031074a01c43bdc77b101543361b790cca21700c41d251098736019407683c4a1df0e6c29490ef196d441e17f906ca20b009c83a82b70619440e45a87d2a203217487fc8ab0f6143f60ab8178a11f18ac8478828a1f71b5c36a8566a1f3177430950f786ee1dbc1908398a1eb0ddc1cc50f38afa1aec2e950f183061332214c52901da10a2877c06b078943a636e847309b9439628d820d219a14cc86dc80310c7219443150cf86ce1c42866c20d0715432e0228125004d43260aa8219063e05e27ffc6d3030a0cd27fbc3790dc621fe300874a90e714941bc86e50e95205632b8135057d073e070821d021507360e681e3039d1e362a890e90be51e1e2c98059076d1e0682a80730eff1f0c3bdc8a50f191b1e3038636824f1b1c0938ffb0f8e1e1c408857f1e1a00f486746c7824e3fec2bf90ca845701ac1ea41278456374c01881271fda15a47fe83a5101a1e0443f85db21ce3dfa361c6c70e5e1b0a278c7650e1d049e054822b1ba643347ff85690ab215548678809101620343bd877f0f022054439887f21b63fe427883f721923fbc7fe86f10c3a049c2f544f1a1b6433411590cf101a1e0442a8ff71d3a13047fc8fff0b523ff437884f1034a38dc1fd83d69fef13048668fff0152433c405877f0f1a20243bd88350b52160c877811521ca04ac2348ff6a1df08ac6e985590092009c0268074a1b7433c405877f106213e4054822b1ba615642aa83f707f20ff42058ffd1fde38dc07d861d0879153e01580fb016908ae115854f013a38da7ded08b1011153e8668fff1f7a153c2a585490456008401b90da9f7b3ef47fe50ed874242fe40887870f8e41527dec22b0ad20e84404877b1f7a02a47f64fbda1de176c1158021219a3ffc2b4886907923fac2c5855121da3ef48448fe29f7b089c85f8fbca1df3fbc2b485db0c3a17bc876c56921d721fc3c0880d074143a643d88a310d1439e30f85eea1cb18f431f8ff7026a3ef2871c61d2173176c2f7422ba1723c348668fff045601041758e9c845742e4786822b219a3ffc2ac802705d60b548728e9ca17343347ff8ffd21723ff42b490e321bd43960948fbca1c700dc1d4880d0f0221fc2f886f305023f8a870c6f30be1437610c8174a1a3187c2d9422b8456434401e8f0ca1a308ac01b90de845743441158f0d21ba437e1418e36a1bb434402f8f5b04563c340308feb0b16013400e8569074a20243bd8815076a102c2b48ffd074a20343c0887f10aa08948668fff0ab2155486d85db1fda0fdc26082811fc61bcc2f8861d1fde0fe47fc81a909e1436e2b483a510121dec4348ffd0aa2436431f86f31f7a42fc7f150d9874a435e2f990d5901a434e44b887e8457017c7ad82250ad208aa868c7c70f0e2044867c569074d43362b485811e1a00f4863858121973c3401e856920a94326205841d1fd6162c02983b4a18f1f1c862c78710220ea2861c68f02c20c32860c0f9016942fe2ab90bd86720b02410c8211146202285dcdd301f23dfa85cc61f1efd42de0b4816303fd42d62bc90b380760ea2858c6550dca0b02857c68f02c212c2856c20703c214c43dd88b510b542ae31e811b08d11eae44187aaa153078442788ab0f791ac635886b70e95429e0d280baa14b1114851c6050c6d42860f381e5053a1cfc187509f8c0e0a7284ec6d909b9426e291853ea133166c12d8305860a17d6033824e8be317d42a185f0a12f05ac31cc16503fd18d631a87310c7142562ed85f2824f151c2d94125824e04940ff44298c2210a238bc37d0c220a7238ac7150e5a1c5a849c00321011f4629484288f131e243e8481d90b22072848c72b0c5622cc847c8b5110942364518820a1171dec40a50898de617ca41dc15703fd1e0e3c1883aa10f16d4842c77f10e5420e2da85490cc9205e3bf8816a103176c1f0507f9042228c43d507d8ea218aa3e6c8a50f99209e3c388268f97228c3e5507b8b1a16d2084c10920f321843d1c88b0f4541de0ad815f004d41d60ae8159004d41ce0a98151004d0e5e1bb8396a0e31b640c684dca0df035414f8106a0db01ac127506b8a4a11141f28428a0d30d74109839687130dbc1c4506782520afa53dd06706360c5453d5067952e0c5c539506588820f12831c6250c46400a830c12920bf193415f505d83ca07b40e5505b82aa05e282cc1e703de072a82ac2230455414682c905520a23c8c1638fcaa0b3416416e82c505b23c02828c2cb05c23bca48dc91b1296233415189109237414448d829f11ad415682a9059a0b20b441738ef0a0b33c541668fbea0af0a8415289a8a0ab3c0c7da82d51fd1414e82986230c3a3e4a829cf950c4a409a828c2a1054a2312827c06300ce07fa826c2a1054a26da825c25305114126399872d032e1372823c32302aa05da822c20d070d) (ReplayFast.packedGroup 6 0x48261f29207832e1b9426f5205877210ac901c73f096541be110906ea403081c29951ff840a47f63af8388a3f7114c08851f981ae0e248fbc10723eb1e9440151f38ec20e228f8c043046147be05583d9080d47b6339870e88270f641d58412a3d744648f4d101035d479e43187d6a3cb1d848f08388a3c705dc0aa8330a3c3436c29951df81ae105a8eed1d10c55476e444862aa3b3031c20451d78a1645728eac6d909bd223e402888ea3a7010c8d851d18a6a473e431888ca39b20a43d051cb905210628e4c1070f4e18aa3dac7a30f69471e3c1880ea38b0d6c16051c38d9a132a8e0c0d70f0946fe0fa8178a37b224c42e51bba23241e408351b988a218d21ccc377073146de286853ca36b0ea440887bea36701248d8c57f046146be09f8174a35b1e1442d405d80b601740ff51998282009a8a3c21921e9042621b81092231446e0f0886e8f4f1e9c44751058c0a10aa878c4e3092143be107919ca1cb02fc01350ad877212ca853c0d7020d42863a984eb0a61420e14e90710c1e174a837c44f2135411609a8657058139ee1be9198917f0dec88248bd8a3642b245dc56d21051e060178780917300cc85348b786de439245ac5231cf522ae01883a690ff1b5c43f48a986ea451a452c36f2235228e29390ee913b1dcc31b48978a3a43c2445c1e9214121962b8905487170dbc1c5429186ea0a4242cc20920dd14ce28d853285fb0dcc17e4239844a08e211bc225046d0a4e1ba829285f30dcc17c429586ea0a52147c375051d0ac611382b090a30dbc822438786de0e1a1c2c36f07090e0e1b78382900f00ec1d144cd8a3a133220bc521082d1eee40387ba900b201c40247f7900e1fda3f6c8070fd91f6640387d88f4f201c3d341e190ca07823dbc8650f6d20b6432882c8ff3219442847a590ca1e923eec7f90fb91f263fc87c88f3f1fe43cf47958ff21e52008c85900211e7642c879c9113222c444482b911620aa3eac88b0fa9191644e86448fc722743f1483f913a20fa449c8ab1151213e455884e8fe322ac3f8486b916a21aa3c2c8b50f09213645a884c907b22d441e4829916a20a23f7c8b50fdd1f9645a87e49107220c44948579106215a424c8831091215644b88549067225c4194823912e208a3edc8970fb51e6644b8798908f22944234831914a20c2434c8a310d11de64518778906b228c41a472b91761caa459c8bf0e55224645b872a90df22f4395486d91721caa435c8b30e55191644886448aa321ac2a8486990d215423e0c86f0aa11efe436855083c31efc0f047bb8f8207823c2c7bb03c100463c280108efb1df400847798ef200423d8c2070a3614cc42e88ab0f6206040d688a90d9e1bec42d88b50fde0b5c19a51ab87ee46a620e840886670dc4199433586e20cd219bc371066d133e28e84ce8997147426544a78a3e129a254c51f0951105629084148837148420d44138a42104a20cc521083114c628d85308a5f146c297517d841a45f284ec5252139116e291845aa2a30ddc8a8439984420e628aec52322b944d62939134a2a70de48a951078b4a441a88cc20b223143363b090cca21f087488f50e98cae443a7ffc3711ffd427e29290e8a0e30df484f45038a0641c2216c5290859136629284d887ef0e741fb44278a52109a212c529084910ae294842a86170dec185430f86f60c3a188c37b062111fe1cf847e896b149c25a44b38a4e12ca258c52709610c261bd8308861b0dec186506986f241a21e2c39b078912b629384ac895f149c257439386ee0e4a1cac37707290e461bb83908a77148c29d506b8c0a41aa270c52509c1137629284dc89b7149426d44df8a4a137a29cc5230a7114de29185368a7b148c29e5185873646128bfc32722fd469e2c0911086d3084c1b450af8a4e42ba861c37b21854696291850522b9468e2be8674a343018c126519fa0da093c2cd83d4a33b05140b9519b88a21b1a3dec7bd03c146660958125226a44228cbc57d0ba646562ae86749083219442047e9913a1fa28c9c6070c6546460c581c4a31f068c6c74895902222528c6c213072d462e10c8396a313018c8c1824ca30f086c0bc422b80be08aa8c2c06b0b4a0f128c1c0e901ca009a8c0c55f003e09328bfc37b0d0a0554186517d8a361d842984e7b8a0e14ea713ce7b1f22068c713516782ae459a8bdc205069245e60c081aca2ef081c43381ad0f73201c3dc5163841a458a29ac51b0a6945d630186010acd45ce1bd8155061145c642f889b913a226a8b7c59b0ba545b639787370e1d45ae1cf848ca2d3062405e81c4a2cf149c34583bf0965459610d8174a2c7146c3b0853121b60e228b0c39d0bca159a1a1c3790685457e0f181ed02e1457610d853aa2b7017c12745a38b46167c3a55159841e05c28abc9e116ca45561518ae6a2a71b6c1a1487f8eca21fa8a8c7690729453e2c580530b6a01d48a6c8770f2721643c9514b842e05e28a4c59b0495451e06a8292a28b062c0e551438e9e197c37d429d86fa0a728a0c37704260e4289fc56f0b6944f6307860b0acd14fe24a84bc88b7116c3b8853ea2770f5c1ea841f078941961eb906507a90e663ba8398874f15bc1d34e21a27636d407d8e20a27703f407f8d8aa2731cdc39686c4a26f1d4437d513582ae12c2899c037074944c60f181ed02e544be325848a9023)) (q (ReplayFast.packedGroup 6 0x72c1418bec839732bc1bd837925f6329c0e584871979072e055873d06f21cd40f481f106f6138c0d486f703961c4c51a82ad14792ece9b58ca7058e32ac1698c2d02da2ecc01793750f8e15ec82a5375a6d6329c1698c2d058e32ac0b68bb3005e2044996537380a60eda9b8c58b227d4dbe0478178a6db190c0918466a6d70de41bd82bd25f6193461682eb198d4da600b8230a6cb4d94198536783ee07a40b953658e6a1d0c35f535fa6be329c1bc837b06ee4d9462d82c705a60b541668cab185a331c6578331028a19bc1b65365a6be329c39a837b0e860ddc9b28cc705ae0b2c6168cab22220cc42e286bea6cb07dc0f491a70b0208c40218172a6c7010c9b0c58104614d7e1bc837b057a0aec97d85570c9a005c6168231198e0bac62d510586f60df402f8248889b1134882535d86aa22929adc3710d9e21aa916c75f04120a949165359807a43b29abc47d09694d563b992388cab1dac2e686328ca3195432853538cf60ab418b82f8a6a33a647fa82eb1e114d3e1398026a69b19ac339913c847f0a7413a823f0acd4b562d4861f25aa0f5293ec0df24f915463c18550a697055c0b94b3386b22cca9a4c72f0e7e18ca979c4e50d9a1d4c103926306b24bca9a3c0a30132100a981c20b01ae4c0c29a534584320e429a1c051006201d49a0c77b07454cfe0cb86e509b94cf63b1866f0d814bd63a992f4a67747d41c5533983021b3c19a53378ea6139429953358406216c43087850f4606740815293841610cc94942fd8cfa053c17e532986564ca2999c4eb035d4cc63f88890a65f1f243e0532d8af60ea2995d1bd0dfd4ca63b790f4a197027486551e9840e060c27391e90a614b2e10392caa0074ca4801869f20854ca634d86a32009381e0d381a91c0d4c9e0b084b4a64b19e4354412f826604bc0ff525d950e2afc92e8a14a64711b42564b3d8d9e1b3459e519d86f2062c0ff4b79841e43948ce49e793ce2e3c4ff843316f1279e4f38437086a2dd24f3c9fb0862279a990c61101da10aa44ac5790752225433252e5829e4b9298fd2fb20a14ab695683a8a3e708348f9531d8da6487a98dc5170e25271618a89c4a6330824890875f22061fec1c552cb83021b4c2738337259606ba98bc511258d4c5606b82030866498c989d07902094c460a7867d03c21fac17d530f81d2091414e530d827e051c01350498e5a4122985c46d09614c260288238a60f11d424552e98c224ba2982d2cb03594c0e20b882b905621828a2c0cf06c24512184c3090d120b02980c44f0a7105060c38141038d4bfe1568ffea5fb0ab419a52f1829e4bc297dc12905754be60b084b2a5ef055c25952f58a624bce8de86faa5e3147c1b8867d055a0bec977c7ed11653f161568fc4a5db460c14e52eb873e0e7426d52e981da0a72973c513028a0d94924c0cf0399439628981ed02a60544906924921c94b9633e82faa5c70d941cb52dd889e4b72970c3ed032a137a96fd2df02f205dc0a39072a5bf01ec0419073235e009a96ec5050a714b4e1f292d2a5b71eec41752d9829e19f488d52d7832207fa96ac06f020d47368e68106a5a71cb439892d189be07bc3e847b5820e1ed40d652cf863a43d4397873124b14b363dc81aea5971edc3fa52c989f24b1e1f28400a58b13d429d52c389f2137a960c3d90156100a95fc35b0721482627c92088f6313ac3d852bd82ae42b295dc1ef09bd496611d829d03ea0c3a824c19724b2412295cc2bd057604c484f52b788da42ba95ac03707524ace05a92b18f3e204a957c81307514ab62da92aba10a202a02ec04100ba009a954c45d09154a9e32d845d09194a963b88536a5470f9429c853703c61cb426f52a18ff2060c36681e10932132a94fc5110e254a760aa8174a3cb08348f2528d84ee4a3294dc84f10b94a661c49297835e4a563db8802a527035c08252918eca1b1a947c57f04c24442946c2b3004d496e0c0925aa517061c0c48026a4b70d4492d5289831a072a943c233061d4a16107814522620712941c72f0e6e1c4a940c257234d49fe343874aa4fb17fc20b46518ca21d2a93dc773072d49e62ff8290a4ef084c8a252758156101a3e1d0850f8549ce8d58406a4e31cc414e526f900649b64318534a4d700dc05c526988da137439b84b0a4cf0d5c3aa8388a4cb035414f8104a4c713ac930c7530a65497e3b4918aa4bb060492dc6cf066d496640a83429077149c41d525791261ff292ac5cf237146660a19198a4a741ac1f280eb01ce136c23a80268a1f1d9c227850e8eeb1dd491c52518eea14ea927c50d042a14e28e8d1d10c5149362369134a49711049055249819605240e3524787b2105a90ac6d9242949163b3850b0a6d490e0fa8170a48341d4187523f81be106291ec76723ad1e9e3d38104a4771b94270523984320ca487a52378cfa053c25452358112085c0855233886e0a948f2523182aa0c328efc5fb23bd48be227817aa45b0e248fa8104a457223c31452298a0a14da913c5cf0c691ee63dc88b0a44b06143698336a44719ac38752218a26122290fc185099948760f381f502e5486e0aa830ea433017c12652178b36093229ec6052309143e10a850f0a7946de10a91b6a0df1dc4837521588da1362909c5fb082d48460c184e9241f1b3426651eb840e47aa906c20f028a071a905c3e50851) (ReplayFast.packedGroup 6 0x37625184a10822103c88d40d981b203743bc4ba191061992597c2a5165d2dfe293852527552d5e2bb935893cb125469b410d96ae2dfc60c84e313ca35fc899880f109204341fc8d4b174212ec6b74ba1a266202484693bd10261e7c01b93e10e66149c0f585fb278627b407c82a521ea2f640478a8e9707037c93c410d8e8a1ccc0864b7f96ae1d1439983ff02192d5e4f28b5703f22dbe0f5817496af35dc0fc852703d614940a28b5702f22dbc273808f15492dbe0478a0e96af347439985230a4e07ac3a086c5170a0c6c87a8b52821b18c46ab93f10a4e14a49f993f516de043421989ee966f27ac29949e5966e27925a8d12902752d2e25d8847908e202a59bc7450e6618ca527c7990f1d2796291852713ca2e0c67393ef1aae293c5aa8b3708a627ba59bc5270a4a2dfc3a281fd053e2bdc554829d04e208ec197823316722c7c5c49353030a1b4c1a387e70fe20cda527c5230a4e2e0c39981eb065a0e5c1ad92e317120d141b38b39149e1d643d88b8a821b07f40f5842f02192cbe3af85fb041210d44f8d1db071527b63ae8437223227ae8e7862a93cb2e8439981eb19ce27b44f28329072e0d6c971834506ce1d74293852915362a045078aad08621ec24f2cce7174207f429381eb13ca27ac4cd80c723f527ae1528a8e93cb27b43ae874503fa149c28c85250a520cbc19193f713ca0a8c1528adf16962d445ab8b13053a09c42fd867b04662cdc59749e58a4e279415089d893cb1d140fe85270a32149429489e513d626bc4df89f10bf60a74138867b0466273459bd3530da64bba4f6c1fd0a46149c59b8b53054a2a9c4f693f7818e48d259bc5290a46149c5b685fb0a4a2df439981eb0a320c7c196839706b62c745c28345166e19ec3ab93318da64cc497f53ef8a52149c5b781fd03d610bc21993ef022227ba9fac1fd0a4e07ac2948431086e04344f253f383fa148c29381eb0a522db45c1843513da0436045810ca7e3355c29185270a524fbc5b68b83086a27b404583d6a7df355c293852927de35dc1fe8d7f1a9615d49f98431086e279404593f107a54fce293852916de10cc20689ef1a6e022c9f8d18517b24e5466053ef8a5a35ba9f6c75f0709476e8ed8800a7d708343b086cd09ca0d549ae92570df51dfe3bf8078a7d3149c292863b0c7a302c9f3c12b08fd4eae1cf90e880e716cc9d58072a7cb30048c28bf0a7c715bc9ac46ff8ea61bfa9f0c5db27bf15d49cd53dd84320cb487a53db889210aa9ecd1710d514f5e191830ea7ab4aac2d953d38ade2f529e8c059046d4f3e2cd87cca79b1fc419a4d959b2a0b5416b8d909b2b36541758da08f371eac3cd53cb8ed61afc39f8630a793119c00583b6a78f1b6426c53c581f24f0e04b80b4a783048404a8778a77f063427053bd812e42023e6c2ff049d1df63e6877ca7770bfc15f53278d1e4c9a9dcc3c500c20f5a9dbd1c707514ed60b9826502e94ece3b08532967f4e1c59f5299840a4a629d6c12327594ec62bd803d20a94ebe386836ca75b190c23453ab854608da9d1c57b273b00f41d44c9f8716309e40288a0967f4e7463293a3167e309c1678c6e967f4e749d18c6f18ca1cf439a837b06ee0b4464f8b3f069e0ab41a38b19090e1c4a59fcc6f05a2327c39e83790e6a07a40f88485090e1374646853b028a4eac3898b3ea7570de41bb835506b228da59fcb3f168a139c51e53a9a70644fa9d3c54507514e963ad838aa7470a145f353a180a24e329cfc6e90be54e761bc837b06fa0aec15e80210ac209fa9cdc3a9273343542f753978752471c233539580a244329c9c37906f628d29c8c02105754e2e1bc837b25f54df60288074a18f204c68dc7c910c9340601e90c710c931ce04b84c307c52f5635185b483972f5463981cb0ae2415463981cb0ae2431a5eac03d18e5072e9c581cb17aa4df468d8c73058e34025ead38b17aa35ea9b5c09707c12f569c58c7317aa00bc2bb90c718e615dc882c02f20a9321e2ed936b1a9131ce63981cb220a317c643938b1926187c2b5837b06fa017c1288585271f16cc9c1c877270320441d04c87990e4e0464c4ba3806200dc5d15381839644140188bdaa6eb162c2d9487da6ea21f2643d38b039631cc882938119260ea44059085220a4df46438c6a98e731cc0e5938b270531ce9c581cb195e4e046498c7318be2eb42c5910b101642142d9861f19314e369bc83a8a6834d04039538b86f6072c1be914904b609749c4c1f703d205e29c3c03d0af643b29c2c03126f3204c3ca8074a18b431443b4d01a6f234029c1d105195e0f52882c25522094e062b7857b192516c684285b0990f32bc63993710d46321a9bfc5610ce94df612c9104a6cb0dec1bb9364a6f7014c03a537986f20dec1be82bd0576157400e8250a6ef027413f5375a10a16ca9b5c37906fa4d7e2f280a904fd1f0e3e185b2a1cf094c8884cc7823618f42334cc388ce32f63c1881a8eff1dfc82a4caf86f60df4655c5a500d6094262dc5cb0d7d2ece04b8bb2985b162c1d84bed8c3a17ba5d9c7c70f3a02e2161c1350cae0b0a2f6d0d30bd9072e0e58c2d1766316c9af81f703d22fb4655825f02e5329e2b590e697db0de41bd82c905c6331c6538a358c9a0af20e5c37b06f24bec65381cb198e2ecc62d828105a232ba0e5ccc31766316c1408bb318b6))) (q (q (ReplayFast.packedGroup 6 0x149c8c283c9196e307c2ad85a902721ed443e8c4518ba3314602803d0c3a4f8465a4c499966307c2a9825523e1307e2d493f91966307c66e8d371892340c63b887d27520b8c6394d03983e337469b8c490b0a15c401e8d031a6b1a8c9564c1fa7f232cc02f81f90e820aac60f8c49061a093c12a82c718ed307e9fc8cb3183e34d463b93a905ae31ca69ac2d3183f16a40b689628b0b16a42c2858d0b16352c5e293f91a6a21f460f854126b134de9fc8d369a6b16342c58d4b178a16146598d35183e09548f893a90aae31cc17182e905ae312485f8cdc9a6b0b4c16f8cdd1a6a31229d4c25526c54e6623f848ca1c7007415f4d4b80de07ac0fc8d4b027205ca85fccb31a460bfc19c82bc9a9716a443e8c1f005e22ac2a090be99bb149c2948cdc9a6f32cc69ac25900be1f322f6c5ed1019337667c918519512f162938529178a46145da4c498a4e14a4686918519593116293852927c9309612c915a983f149c2948d4a9703149c29286a3092a2e02602c5250a52027c1fb4b8da5de31124b1c87d18564f8c003487d800e2e344b18c011a6e15bc62b83fd07fe3114624861d10fa438a600c007171a258c2b78c0107fe121c6028c1f1a3e361c34e93a8980b001c4b18b8d07fe15bc6008c05183f149c294858527720f3a602cc050c3e187466e4c058742202c8428d350b5d30065c6896317ca0ffc293852907ae4ee412f855322212f961ff83ce92c72e343da80070e661d045f28c1f0ad630146008487184a4fa435f8c0f0d36258c30f8bf4980b307c00385270a5246145f8856b090e30949f48cc10b1a08942b588690bb64bbc60253538bb621a296dd08b0f0d0426105810892c7162c2418c0b0a4e303c24a85af12c621c484588351a3a21a25c6c73b0e662e341408712971b1ed45c682831826307c37b828117f94abe0fc81eb02f1431e2618d0e971b4abc3da80070e8a1ccc31992db171a431c1418c12971b14949a98b8ca18f4b6c86393538c3e0a0c60f50c78a46051486352db85062fd2863d0c714b14abe3da828317c9472e955913ea1af1bc433247b5a5de1ed23c0c0510f01431e2738b909aff1f0c82a4c35806a21923dac037000e1ed46bf8c349b071e3c3cc80b49aff15b41d4880b210a35cc29385290d3644fc9b8858d192d35de206810c9adf2cc41518acc986b49d461a87b5090e361a3dacc3524ea001c3da84871a9e358c67847b5800e1ed42b585470bb6336c6a1861f22661a6c2d8c5b110151ed6003856b0f6a336c30f939922651ed693a8c35000e15ac24184e3012e0ea49f087b51012204c406861d0c3e185c037908d0f3e434c66f93bd07c64f0c05c9089098e035c07b83d5035a0eac8e587ae8f6b025c2b583a927c22024409880d0c3a187c846879f21a6337c9de83e3278602e484484c701ae080c3da4d638c3e4f826abc80f109214fa6a5c58d0b1634ee62e918518ed30d662b8c45000e00dc9f0861f186934de29385290b1a162c6179185188534d669a869d0d36345a69acd750d463482696d2db082d34762a585472791340e29385291976461469a4c97998a461469d4c738a4e14a466491851a7d314e293852527cd306601b80b917b31e7c95749e589864eb2436c129058120e62b883a9006a431a230c25f23e1117e44d886c876b1e0c673410d80b2164c1da400fa2e21ab2003d2ef1a9635fc2ed80071aee003c6b184c308c204346c1863d08d2003400283e307c320841d2410d801e358c0038d7725de352c2618d7f08c24eb4681810d18a6418422f83e1192d11862ed88390f06208c40783e300060e9222fc10d18a6469c0fc81eb0e820c8c9eb825502f10f860868c53000e35dc0078d6325de352c2618d7f0aea176c01e83a51012203441a90d3275a340c326812905820ce469686f70be504360038d77001e358c9778d4b1afe176c01d811b074a2024409908d0f5a31cc09d8c19034e0a14696400f800e35dc6bf85270a4a0e7c8748d03001e314c01d8119074a204c3d6813b034a069c16993531831003e0038d771afe15d49778d4b0bb612146c186f121ae0e82003c0071ac6120c22f8c52800f4bbc6a58007012e306400793f7101235fc2ba85db021a0f8462984871b0618f4434858507fe27921f0c00702724bbc6a58097183204340fc81eb1ade05cc24a8d3700c2444c047855323e20a1464b82e51a59001e9fb8809211a35fc9778d4b0bb607e40f583e3000e314c22f8d631ade0f840b9445f8a4e14941cf90e909024fbc68143e1821a0f8424a8d57079234da003d2ef1a9635fc2ed93f7101242341f18575021a051c24184871ac635bc6c1846108be125468e8d37000e00c44348bd90b0a4fe60309112a7ef35fc9fac57507410f866bf8575021a118422f93f517b20f84660c80907410f866bf857525de352c2ed85270a5242341f0840d1a6e46140308cc1222608942c28868a7eb35fc2ba92ef1a96176c29385290062442c404908d07c2103469b9185198208940288778a7e72dfc2444d1d8a52149c08684951a6e461466082250ef20134028911317b2154c047816d046234741708c96a7e3158423f53ef85ae360a9a9cd2d050e325a4f2c5270a5235bc9dc89e4a1b315d486c52ef8a4a14a493cc0a90bca0fda8e7c129225319341604ce7901e0e8a208c033023604ec3d5880f2265) (ReplayFast.packedGroup 6 0xc49d054178a261242a0ac35f0581504e1d583d4a82303e4886517da2fa436c428526f8ec249bc428540f843a43d2a06c58d2559502e029910ca8131a7482054078a221c3aa02c12f08fd003e00785348f3b1e749e140bb8cf61ab205bc0bb000602daa01d1710a69500622f86aca7ff21844448626a7fb197c18d8fe8a7f7151c65353f7806e4f569ea83a8a7cf16349f353ef8bb643629f4c00d0171438e17f90e30f994f9e01893e5915601ce02888091026202c3e58795210a01ca9eec7390e6247b29edc187026d4ab62b792ac847f44f411f53118a3e4c4245fc565117d4b8e34392e2a1af15cc86b50d18ad64342981c43326054cce1039332a1cb079487247b1869e1ec268cc2071a3133261058cc89703139c5c05055806a41529ebc56f21654f4e2c693d2a79300dc1d450958aea425298cc2a5263147b628891eca4cb08249325233841648ca9dcc77321e9350e0ae8d42a72f05549eb53578c0a4f6a99cc68726ad499e1a89338a4c7081493348b5840e498a3b3c767116921463b0885099b3110c66c4c0182723002226c0e30899140e2928502a66b078c0f78110a5f315e41d452e38aca41dc01383c109654b5e1f480e7084d4a8e34792f8a4a316542cb874aa3d3084c97150e989fa43a28e9c67b05f546d6299882b083143a6236818d09b942fe39f87390cb245d26afc1ed03ca071a6a5c06503fd350e120830e9a77035c21984149a6f34dc74682cd1cbd34de17282cf1df534d669a82d305d63f4a69aceb905aa3a2268ecd1d1fb20bac7474d1d85aa0b4c7634d1b84c6474a68cc4e70a61089e25b82269a070ab417846098c12159a66cc4f52545332615180d5086e4c4c88c48b78ec222da662c0d7086a17ec20c42218442494265dc7310e721c3a60fc7630d7d303e29292d698171dbc9ee4b9f84260e525cdc5fb13d92e060c183da8aa3081c0d644c7841610cc99b43db840e06ba113c7592649036617582d718d101562c285a90ade01543da887d12c6121406c8227181e322c6b98d5f19fe088c01e8643236a17542ed8c051a85089e06c85a900aa258c242887d0f6a15bc5e2822717f2302c5f586430246125401e9396844f03642d4805512c612145e2887d0ade0eac2c283d51a06089c01e83a91012202c41a908502da12142c2913f0d46121c6898d0f19e6279468c422798d2321464e8c7d044e125432181230bb615421d7c49526d903662d4805512c621f43da84c720c20bfc06c83af07b5240e2ac867487b715bc2c28beb17f600f469a43af978a0eac2d4805510fa258c263906105fe121406c856f0b0a340c1d78c6d1a26347c687803d092a176c1d48809211642341db800907c6130c2438d18875f2f141d585a900aa21f44b18485098e418417f8d0301b21d0439986c5075e321463e8b810986121c64843af8d4615bc2c2803d255903662b79359191501565e283ab0b52036402a83ce81b3332426380d919fe0b4c9d48c8a81b3131c6648bc50ade00ec1d4880b210a4ea464582df1a2e3364349937080af0c7c0ba4055885e015402b8bc50ade00ec1d4880f109212f425d88130f5a1614404908b076e002c09d8693199204e426381f903d605d49d4865b0a4e149412c8cd9154a1b44979870d1559015e02a8481178a15bc01d83a9101642142c2849519be16cc30f8d6680ab10bc664806f178a15bc01d83a910164214407884910261eb4404908b098e023c04593a9183e346c08a813b00aa2f1424e856f00760ea440987ad0276202c84288090b0a148c28c85250a5244fc2d984b7153a2abc481899f075e17ec0c180d904061de41ed8cbb1a5a187c5cd40558b0a149c28c8525076e12ec02b80550b662a944cd8cc522322e7c99a4d1b8a4e149466ec64b08fd33265e28cb7875632da662c1390a4e149427184e7091604ec325811508fd32fe3268674997715bc01d83a910261f2482a8c9c996316046584cb58b02011c658c25304612fc643485d518092e663ac91e88da31b4463482e519ed1b4616982cf18e1131e65d85270a4a16a42b784c7073e43a465486d10752204c40587ad210a2e644b182d71992120465f811919622fc40d2813a996314942638527073e43a4654856f0b521b441d4880b210a2e644b182d7199204642408cbf10261eb409d81a705a632c41438c5c973316142428cdd227d1b4601d803d10fa3172263c56f178a161465c8495098e20dc3c18817101e0edc350c0010751131e5e28cb9092a15bc2d492ef196a2e642c285191a362fc43da8033012e0ea408d88091026202c233846521161e7c84286410da2131c1db83b100ae01542078cc5017206840f0886f0d42186c2d74d1b978a0eac2d483cf092a15bc9778cb50b0a0e84404908b211a0edc68e800907c6130c1ff8cbe8aa315442334d0387f60f3a66eccc90d3632ea66cc73303d6017c12c82ff0f9a0cc42ae82bd06720e5a639c55704613126016937a978b15bc5e24c1f8272122a5e2cc1f178a22ac40590850b0a31cc8688c48996f16a41ea4cb388624bca652c5270a5234ea64bc02f0ae2434468d887898e7149c2948c969893149c2948cd9230a3292432c02f10c9307e60f8c4927c631da624cc49183f149c2949185079232dc60f86251949307e2d48c1f12c615bc01d83a9101642142c285b2988b0b946584c1f8a52)) (q (ReplayFast.packedGroup 6 0x26ac4bf89af29820d4c89a846d100626c43db8b80a09b2d7c14f8b02963b2c748268b65053e2c22826d04d22a92c76a9d89fe8f030ca42e7826104b609942ca85a9011a1cfc58e878122af177c309478187a20c8c189808d07721e046d491572a1e547435688a1100a54e4a69c9df2982262a8abd15701fe27fa58ec3230b9e0c4c2d4842f078e4bdc8ab8b1329a62c745af89dd29cf0a8c5714b138eb2539c105853510be226c35680bb0cf2543c1528b12a9cf1d64a73889f10c614d4a7ac20d2911539e35680bb137f19e44df5157a9ea539c8ab539989f24e62a1ac353286954f64d982a113b954ee82689e0a94f1cfca538608aa7303fc5ab553782561222a9ad045239e122a3c0cb570c461e02a99c3bd00d937de6e980ff1fdd2d5e8198b571e591e066fb80ff0f01488e39c8731244554c63a78b62aa5f1164201408d811a37e298dc7390e620dac98d552d8ebe0e1aa95c25f04aa0c3aa94d0450919549e186825906215496052950aaa471d6c1c34eff8b3a0f12731ce6305ae3bfaa83d28d2a0e542a6fcc45329f537be6f786250c3e37c26f7cdef0c4637e2a90c0e3084d547ea778b31069a2912a8ec7590eb62d7aa8dc2d51d2150d63ad9434aa3315d49ca47819e7215ec3c055179ffa187c7fd55158aea502a6d4cda916ae37daa6ec06729b9544e23884b0aa2304d42584ec59d8a1894311903e8f0337dc79c87811ecd543e33c867b163d54361ac8b68aa17177c13f54d3a9a6290aa84c01504fd541e01082c0a9e7154ca795505859e3efaa81cb67148a0d4459855019fd23a5416b8fb4a9eb53d45234b5d9492139c5ae471ba9361c6a51ec34706a60d5451e54ff8c9a535aa7ec22f0b0544ee89d859d07a953ee063810ea9f30d0c13f4b1d8eb60c4ca6087ff1136524c35686791639539e18994e6a9ef081c88054e786a6539aa7aca2b0542295aa69d4d314a153ce2aa8612a9a70a84513517d8cf62c7265dd17d10a2138c3ff8cbb1136534aa78c673197553a62ba910ca7fb0d549fe5295840a0d4ca6092950355296e1a9835514b54a5e1028353252e5302a73d42329ce53a2a77c353068e28eaa75d4eb054253b61a98355145953ae1a9835514b153763a387390e8a1cc4a6e54e9971e508c5b254e785422c12a72c7470e8a538e04d809903fd5386098833b0575537e15692e4a9bb168c1285471840e51c2a6dc48b0922192c33a54d9873e1222a6bd4970919510e1cf9442a9ab13e426c54d38cb61aaaa5cc1e5297153460c181e0a9771b3427481832975520e32f8759290522f627381831179533e27c933ea99b139453354cb89f62b82a64c4f9213d531e39c87310e21531627c84dca98720b4401514b81120554191914aa98308141a98386a97f082c2198534a8b70c6ca2d54bd8aba158430954bb835a1ee63dc914286170c34185815d049952463359490a97307d408854b783c60e5aa58c74f29611bfe29892f510be217438f889b11261a9430f86fea96b07b484e54b3855a216c3f78332a963081ca5654af8a260732a56c35909d6197ca41d4830a6152ae9ad86cf06a2229c37d54a98b2a174a982d26706a2060498254a78772523a304c60d0c1152967fe86230c3e3fbc1e38ffaa9471cc48d254a1905a33126fac23d00d91dfe6fa877f2879527e23784b0a93b159ca4dc39f073612b2a4cc6690acd525e1cf86570acd4b3e18e92cf0476222aa4ac7310e7e17443625493863202ea38dd07709651abe23791348d571abc38d86aaa923144465d548f88de12b2a46c46f215d116e10d845aa91703bc0ff54858cbe1d64a425489840e2612a43c4ff09bd5216297948390be217444d88930d521c7c8a1548188ba1382a3fc6cd03061bec3dc81aca8fb144c204547b8b8646e2a3cc4eb09ca261487489daa8ef14749985475862609baa39c7590a6951c61ac9100a8df1d6432f932aa8db053c253532b89d622d41ac932aa8d705b41eb533186e64cc28bbd1770a65517e27391b4a8731d6455e4d1d9a3a517ca358f429a6b34d479a8e5d05ae3bda0d9c1b3287151ae16b82eb1df951a640e93d0a8cf078c26e546589d60d5c8be51e18ec2478442854638eba14d2a30c75d0a5d517e68e8e60a7ff1d749ff85349beb37d430f8df68eff00bc3bf545d8dd621aaa2dc35322f951660b0830ea7a3164c9e84419905a1062a19c1312865515e10283571149515642787fc9b2b144c906421f843e115c08841b3845236546ce82d31b8d06c60d881d10365440627588b5220206ca3d8c7530f61514e2898406a8a30c5c4de544f89c61022a26c9a11332418e218899e9fe7418c7f9861f1fe1512e097848ca89341141885447889e2adaa22c4810961510e2388026a88313fc387543f80d609323bdc77b00f150f679b861f1e7150ee55e865f157d50e66ca8daea86f2d3c2198b5ea86b0e1c61386aca7b3197c9ec8534a8670cec160543189f211b42444eb785ae1aa275aceb71d6940c615691d29d8b40c430f90329d6f18943118ec49d6b3adc30f8eb4a85f1d3c32f86a8a85b03f470a542ba13207faa14cf3505963bdaa13c8130f2a4dea86ad0d5074920763e7881d0f0d5086a1386232841509e7a086251e65509601890d8a847083493754218c3e3cc2a0fc80921160edaa0ec0ff2219506e0189419a5f24de60289378a743) (q (ReplayFast.packedGroup 6 0x55c5a746ff8e6248e41a681810eb21cfc18d94c10ff61fbc37f89f5937a0c8c91882ab06651bfe156833282830234398923927fa27e458e82950e7e1bfc1a786cf028227d4453914309c613944ed8cb3831a48324fac73124724ff44fa87590a3617dc39f935b0cf219ec4ec89bd2462411485749f58d9e0d3c3ac851b0e6248e439c85f706260c8c4de867b25e24d6c4ec88a728f2450a0a0c20f0e6248e49fe86cf069e197c3ac851b0bee1cfc18d820d26ba1ffc3fd87fd11364d6c44982270cf6450c4ec89bd09c61abc191923102820b02354c08d0e6248e44fc891b052a1d1c39c87450e7e1aa45cc86ff041e062c1b081c5068609dc0a1813d20e646640ff806380c603ac9cb94bd057d1bfe58e865f13f21d64a7a93ff09d60d644fa89df0dfe2c744fc89f513be197c25b89d902ae4af498589d71966276a4fac4eb0cbe0c6c9f5945b096e27640ab930b286a27d2354c08d0e6248e458e875912360a5439c873f06c61c4438982890cb6138c116827720e6511498d94f50a62217c44d950f0d5248c46a1928c8d532c744e286a8aa1f0c4c19186a98d52537633d89bca88b12dca2289d8a7ff4ffc4c543db93f2551c2758d6f24b606043fa88630f6e22d407e83daa7fb4ff44e851bda37a450aa69c4b51289488e27d9222a85f309ca174e359c6a03e46e754cb86b2278aa56c2ad11221fc493354a5a08a4c9aa32c05904712d6e14f8b5b15fa43a45aa4b1386aa2c4aa1ac9db054226c294fc3630e721cc494f53ffaa9e26129fed05713914f369e687e693c313cc11049bd93c226f2524c34d069e292243cc7ad10f149be3ad9530a30f035c06a8aeea2ab0d64a5d43ad83064a5a14ac3ad052937de312862320852d6e32f874f04120c6c9ae8c2726490a56046873124720a548d289f89633539c14f8b0a94830c5c58c478189ca290232ece951f6a0b4c7814295875a197414a808f0eff0a0c137465d8e6248e432e82950e7e0c4c191877f13c21e044f7c4b713de2d5220cc419086e37da20cc51b0bee1cfca8f841916624c2c9988b5a88330a7c20c4df7841617dc39f82a50546551c56e80d7236a4c2ca874781819e37dc33d820b0e6248e43ac87390a6a217c44d86a90cb6501c105878111951dfe14a877f1bef10bc65dc08f07ad1dfe067877e973350d44f1477f8cba02343989239052a1cfc3bf84b713b227be8b389ee969f17dc39f898513924c2c1a6933113b51dfe398923929ea0c8c4de83130eb214d4433877f100a534a3bfc67b0e6248e442f88671136201405d942f0d5255442d689e30cb6023c3bf87390e620a1c3884b13869e2cc24f0c9e1054a54e2465c7592a8e52b4a734781a9d649ba32ec08d0e6248e41d68b1c8a0f0d9c2889126875b46e414ac73124721e042ca85a9011a1cfc2e485cf163a0eb428383170636023c4f08d43272e08cc14a954313f10a5658e831b12361cfc18b89e102aa552caa39231015617dc3ac820b11962b945a780d50cba413425b853510b6440c14a48cb8e7e0c5c18d89e124621974465904c8cbb1cfc32e48cb886e0a8c105875906361ce43988679096e14d442f889b0d4a196c32f82dd29ce2e64a65870e8a0f173c1d6808d163a1e04398808f119627e48c3915d2a8605dca6e81bf04ce141c24382871626551ca73865f06b23fa2589c2a5053e4ff458548cb819e082c04785cf123617242ca85a901561cfc4658b131a8632ec5a7800f16aa4bdca2f83c71fdd2d3e39f8433169e55243044cbb84161cfc21b800f16aa4bdca2f94a4801f1d6433c84b7001d2c4e2d485950e7e27bc8268b13096e10bc6fb4b13a09a12dc58948cb8eb21cfc152829f14520d4ca6088030f6e2e0457e866128ca32ec5854661896e49345aa43ad811a173c58e891b0b921e042ca873f2a7645544e2831b1a8605549189543011e277c4d589f92a9626141d689d90cbb44d42ef9496875b16542d484b70cf20c6c465873f0bee081caa486090ace275c2ea84310a6a4ffc42f885b113620a4352923f0cc2197c32e83ad0f19455604685cf163a1e042d48731234a27e4047891b0e7e455497b913502ee0f04022812b2a9b03040135155811e246c39f904d2a9a350c0aa91552a9702f48cc9158a2ab54ec25b86790d5a2284402889f10c64554aa88985040e552c29a5551a982553e150897eaa9b413425b8679019e2c4c8aa954b8c463ff2aa4c0c1019a22faaa1c73f272e055410d825d02f1514618a8ac893c3550c58b49c5938a51444f049c586362712375c86b0dd61a92aa3ca452a8b0a8c50f54e796ce0a8c57449bd937a539c4e1554385462b0aaa0c367224d54fe1aa8353131d54f62828400aa771d6c3ab89deaa730a7c56354e78542269a8aac98b22aa277a867c7390e62433a3c0c0cf0f0150d64dc82a11401455e11083ff02f51e06a518780a2ab0814a1a504d96aa27664ec89ae93f341344fc4b55a2ae0a8c14f8b548f0302ac3c083290626165404685c90b9e246c58e915528be413682682a529cd517e2fb873f096e1d64105953905460a7c06a8a4516aa529c89a92f7169e11b41d5843328be2d6aa9cc73f13de455aa87c4e715c11066152885115e2200c06b84330831455e56f82a515ed45568aa89f9aa7a27e28aac73f096e1d648aa89d913df4bdc1dc915693b3276415089eea2ab) (ReplayFast.packedGroup 6 0x27c01355b18a3a147c31e95b1074913b637884ecab63471c23155af906a2112ad6c849103556ae290851d0bb60f72616c5210a3e30b2ad4c8490975569e28e851f02361192ad2c12b004d568e02983b2ab43148428d93a3106610eaacfd59f270e3282ac4c5210a365622acfd59f0506308aacfccef01fa00dc290851b087620c440583a51b09567635185b883a3145c0e8559b8ed20e4a1f1c5db07c54e160289384ab3313ac1ab9232a2bb1db48ae55978eba14caacad1f10aa648628f0c20d23c1564e1bd86850e95564610d8538a09f413c128558f8d1612caac6c39f08e2460aac5c651057950aea159070986b194c327874a8fb71a1c3a5865309691f1661a87c50fb60a9aac4d3a3106610e221fc43f106720cc40646478c92191c3a54d178ed61b1a68acd171a2a07faac3c6810cfe159aac2c5fb086a18a299dc2092675472610480d70ebe17ec21a91c8ab070c9c90d5581877242b4abfc1f508554cee99d8106aafb0a949fe557b8b7a55eaab9c75d2ae5327e3ac831b193e089aabdc5c521f555e63b1870eaaef0ee499055758eae10dcab9885f10c2226c44486a50e4e18aaab9c20b086e14d2707cdfd05ae383aab8c667183d01e634184b280ef01e40008076aacf559c53589a1053e2a52ab7c5a10e9555b69af8406aad70c5c4de5569a262071aab3d567054a0a844c8556794c20a8c4cb41898eda14ea0a1c143027a0df48c181ff03124662ab2c0272306017c14e5563952e268c1528abc9beb01ec6fa5561873a101a66ec49119ba122aaafc2090711557699d81048cc305540b8450d8412040c8fa8386842b143410a9300883310d491641d382a2055420c41d186d61c520a0c1d303a2050217dc7ff0ff61fa43f7866105f5556e39c872d0c6555662dd85c321f5555e2888714a893058495190af287e5122aaac7390e5a18daaa9c1550621554641687d680ab0154003522b84361db484d43858ebe48ac1c24b378eba081c59b554b940a28541508a0aaa9306940d48e72aa0f0e6ca83554794162a641a88a7eaa870d2c52c459f8532167a5b3c75d0ea62d9aa9dca4316c613a45ac5539957613a45095531805a0ea2a92c56f279151e62bd9478a4df1d64937549f8d0e527aa8ec7572a39523e343948ea47f17fc91f550f80624be22bbc57720a91abe34386aea8b31a3ca2c543f8b4a50fa99cc15b26714b5630e92d481bb148406e52a18a3a4a82696c5211a594c5e2209316a4a74bac9295065a5e2419289dd2f12275542601d93e0aa0f16742b354f58eb214c2a79cfa90d3e1a8c7d854f189aa0662309c16703fd16562ca8612a9df0ee4951459f80be167aa75c1ed09b9215642a880ca9cf029c26b8198a5b74b6c40440b3801a02caa5ec03b007a3972541c18303022a0a8eec20d23b952ce2bf94a8911f47f444793cca93b383472a81a51dd13b3e02880531d9d52061de83d0a8f315d42b78f408b3f167c126545f825e066287cc42121f151168398178a86b442c3bdc0310ef5476e3af91db23fd4ffe0c184e70aa14ff63af838aa2fb19e48be53d9a70e3b9a9e6c75f0c513ea67bf8fa90d3a3eb28e8c75d23a14e5e10687610a6a436c8f9531b911e47f2978c39b07a94af61cd83d0a53f031c2015223826a1232800c6cd030613a4265421f818e087a71dc8a1100a53026b7cddb01f238ea5adc6af29392d563ac93d8969f05f4a404b19850209aa4fac65f13df1d6425b9403044d276e047826c93b349540314419857e159483943db81fa38ea14ac6a929d60d64aa34141a79a474a031d4a3011a1cc491c8b1d0282018c14a931b011a1cc491c8b1d0282018c14a891b0e7e0f6c19192311a86177ca8494912a0d0f6e031808d0e6248e458e814113f20f6c4de8d6f2a8e0d340c082ad163a0c5c33d89f90eb21cfc19987f30fd24b948e98b55029612cc1d592bd08310f6e39892390e7e0a7c152831b29de2b5c514885103021ffc3fd87e90fde27d415692e523a64bfc5aa814b26162bf214ac731247227e43ac851b0bee1cfc3548295041e0f6c6b7834f0d9e232c4de81550e8e1d142ef827f2a4a02840ff48cb86e219ec18b82ad11661fb43fb86ffa3a619860eb833487b7197c39c873f053e0a9418d93eb15fa19845ad42958d5227e437f8d6f14920f6a031c295011a1cc491c891b00c64a7c46540638e721d1439f820f03160d840e2834304ee050c09e919920e6018c8ce48cb811a1cc491c814112360a5439f89d9119648c46a182b50672541c116828891971cfc3989239011a2c744fc86a90dfe082c4de831713de232a4ecc73f0e6248e40468b1d13f2050435486ff0416246c18988cb096e2d548b392bd29e6517a37fc65f053e0a9418d93eb145252c43308afc8d532c6415294e682830234398923913f21aa40a08b9926360234398923927fa2c7439c93ff0dfe276427184e713b64b84a8549d9811a1cc491c8b1d27fa4ffc37f89d9069a0604a7a85f70e7e2d3c9188d43208a0aac398923927fa0d340c0875912361ce439f85df26be5494199950909c21fd4a8389db10c61abc68c84b720992d3e4ef8b1d0eb2146c4e289bd0cf652cc998853313b6188c27d900093b31cc491c89ab27fa4ffc1a6818129ea0dc43ac851b123617dc1898323137a19ec156933113b613ec91194f10c12275c06f931113b2))))) (q (q (q (ReplayFast.packedGroup 6 0xa9454c545fa25e19d251bca3d149228daa08c05128214bd60558283167d4ac61b38396a48f200c41684350bf6035c92380d7086a200c3d28105080b02ac202527f8a4e49fa92dc2d70df5426e23694ce8ee31dc422a8636911f0a9421a888e843f038410f45398fde496a199c181066511d610995888323064423a84da83e307cc0f881ef03da078c84d85390e5e13d4a2f84b0a39b15ec9e450db808256926bfc755030613a494c441981ae1062672c0d7239a3312648c53325361332609c77307252f6621988b4973f0d9cacd4b7385ae3bba5afc34f01112d663b78b9e96a71ce43a2873124a243ca2e3c2a30bfa1d74ab9843713d516fe2df85c70acd22962ba856f0af2410a43ccbd9016d21a62ad85550ba51f162af85590ba51ea6857906c85e30c6c1aa865f05e11e762e6876b064a1b123bec68506191bfe342921a8c8b4a2c0e24587811e05da11bc77d046d0bee01981a301710be63ce87c6851b55246ff81a71c45077e01b83a283b74ac41d1414d829a304c9c3828319210536977927482834acc8854089862e0ab433d86cf0e9e197c37f87e11132229c68182ef0d4e1be42b580890fe60cd40ed88cb0c2e161c01c8d7e8113197c367874f055a0c5c37f88a70df21bec271867b11321a9c2b585a90fc2340c177803902720bec0a088a50f420bd434987e905f2474c972858d03ba052c0ef814d119617dc30b85d710f22dcc044828d06524372146c22300722d7c5a986330e5e44d4985845d16b2191427488690f5204ea044c2210436564429d8173085e1dc4037808913be041c081828d0f892dce5b982210662459243cc4eb027621e42d94b73956e2a4c3b9863282830c5c15681408dff1f943f786fe8e4713ac10392f48e3b55cc86d957c8a6f19c4a4c43f586fa183c3a541d58c9644d202ec05d0a0a10bcac8805d8a6e0174290851f0a362db45b98ce514960fd41e083bf298a0f2c290851d0a362dc44aa8c610a3e2db439181d50e3a11b44aa865b02ae44d43418b752b621374271848709f605cc0bb8b7704320c4cad08b4cab6306549869130ab3f0654acf54c58a3e146c290853716da14745b8846d07ea0f044aa842f07ae53140ca8191004e0104ad854c58a3e146c290853716da14745b8846d16e625541fa83bf18c25312ad9c03f2b650fd628d85370a422dcc4aa851f16da14745b8842f07a202141fa55b189f2122aac4c36524f5339629b85210a3a146c5b8850119c94b4e0ab92cd841e05ca672c0cf085e10225e9d08b07612dce02e85810afa2dcc6be8c9b17a656225b9c05d0afa339429b805d085e15f4290851b0c6a2dca961d2cd0df514de9618537085e13e496955a186ae48ea961d2c32b0310bc963c5052b214b0e21785370a3a146c28f83f316f948ee37d92572a4514de29b92c300ba10bc91d4537a5860ee4961948f0a6e4b0c963851d0a365604a538969085e182421581f507ce563c2b3558180ba10bc2be83cea94f10bc20052c7a58610bc660c3e507723302961d2c30a6e146c28f851d16fa10bc9634b9f86422e7a1f8cc610ace0fc426f52c38a6e147c28d851d09f22df229bc5050a6d48ee24084d68a6f10bc29b46e5832e1b941a14d39865a0e4a672c6230c3a3392675cc270d4d135e1dc923a88770e7467543f38e621cbcac0405d885e017469c84f32b21017602e93231a710176a538d3908761464217839f25860f4423a84730c12109421583f309ae13440f381fb00ba1242961c39f294e34e421d842f0776318423986090ace0fc43e881ef2585567e0c88026a9ab146c290851f28622db2a53c5210a36147c5b694311a714c8e27c848887eb11b4a479323095e1cdc34581ed20ee159c1fa84e0a5770faca6a4d6587ca1f4269cc5210a3a147c28d842f1a7235945be8b7117ae48ee25784ad03ea1cfc2154d6b8eda46926b2cd390a0a122269ccd391abb086c96e4d398a3614742908b710a3e2df41cf843b085e2f5ca53842b03ea563c856873f0d0e1094675c3e70acd338621284270e7e07d425a4cc1884a109c39c92ba98f7065c91d4c618dba1b842b34c558b2e1a1c2b34c338eca18da614c5210a3a30a25ebc5210a3a147c28d8b7d07722dc243ac84910e92f4e3128cea8877567c2b4843b17ae2f4a614c8192116208c40483df00060ea25ebc51f0a361a6c1d0884709712f4e290851b0742202c41884390c3a35c221dd59f18522f5c2bf8c5517a610ec5ee8baf007a56c45e6848305d62ea221dc80b1062202484685210a3630ccad5843b01f631845f483fd18f531862b493589813120c6044c558ad2442c5ee8baf007a0e925e9c80f10ae31545ee84ed17a5315640788570ad230cc27695b501fe3382619d5b72b4203fc6754bd78ad22f5cada80ff19c930a6acf856918aa30a4290851b0742202c41884390c463392614c569198220d4adc8c550ad230a41d0880f10ae212428f851b097613b46b584831ab930a662a857f0a42146c6198c29216a202c41884390c463182619cc552b12188c1758c3298ab15a4adb803d2b764e8c404908d2116359469c95bd05d63152adec5590a421474020812b004e02441ef80a91a9934e6290851f009a01841d98d38ab6f56dc6be55bb8752471cadcc51d0a3e18f423155b78afe326aadac5210a3610ec41983a089db147428d84ecab67) (ReplayFast.packedGroup 6 0x5b40b781670952169488383c90466228c1be8717025e1ea430887d107fa122a38bc5a503de4424ac681368a1b0df40c7813703fe563488444a980c602ac040831301c60f241e5863500de4ba499a89a1153e035c1388a8709520c7c1938a952ac60d1c3ad850c89530f241e58635153e035c055831300de2a1c10e8c0b24562a5455b83470ec2143210ec21d2bb60cc2134ca9f08662ada040c0e307920f2c99a806304d2020418983cb01c651e41e486350756023c045816d14d6559c4d0817b063e302c55b8a79157a1d6433d8ec50e2e3fc454f83b91552053c2548843107a1fb444c8eb725c93fc62198b569d8b1d6410580d5075612dc55484710772122c54f84e30bfe10cc8da4eb58db65502657c98b053e28a238bd3591cbd0f6e09a90ae84d30964a1f4063811e018c1dc82690f5241b4861943f04e24112134c06320660f241e5863500c202040ad808b2ace09a4657871684d3018c238808080c7544481983c9079618d403082691dfe184403194f884d30f6c0408021002e0f2c071826920660f2431a839b011641ccab3829d195f079c8d743db879246141ed8429011e50fa1edd5112066038c1e483cb0c6a023c6578ec5221e0f6c55e4cafa30a023c054842300c216948898caf2a22038c1e483cb0c6a0e6c8b294211fe63fc401382df1d6a05a40925165957a2aa4ada84b7156e4c348b251b78eda46daa88c08f07961b0ca88940920da50fc2d283c900c20e6c04295b522fe19349a78129026a05d43d481e70fa219c48b05511aa2207d40f3839b0102008403095c0aa230f2c0718269281240cc1e48635053a53e60459566a973056c8fd544b86da0a22a04c73f0e621b129c1c6670cda159a819c08f206545061b29140a66b4e1ca10503fa81240fa887cf0d28f24d62819c39b2066020400b8021043241cc8d75039886e1ec2819d0330e5e451a819c061287e0e6c819801500424d3a819c08520653fc602080e307920f2ca108ff11fe540ce03085a5222641b4a1f839b004e41d410c8e7b02e93fc616f8eb481c7022c04780e29ecf0f9c1e24f5d971e2c8c5c88b4196be2d02093c0fd2585038e07181271c730a049a241278796038c8f885810d8601842a99113079218d41cd95631eba38e40409567134205440a181269ebb3b147f986a320061a7c31190389c730e6c03091f10aa6444ca1f95b502860f2c2c086c32ac60f244d081279c72049c1edc31b1529049e2c083db024d050e107814302e938e6138951e87b738e434d8fe91fea0a1c1ed4e399fca3fc414380fd1c713b46836829c81c70a0c030804302de05b407195b307920e6c13a827304e2009c768840325d20e6c0308043004e059c0b6825f07920fdc20484d123e2154c2ab871703de442409b90af05791c5e14e87170e7e44d477f4ed186fa169414b91132895384e238848c81c7097ca1f83c9079618d404580e32acd087655f8a87157a2d7c53c411194da0a8c4d140e384be47c42aa8553010200841e4806105060a0470994b9266a445c887821d0222038c397872d078a5444a7c4e1387920ddc03091130102008400b839b20e605bc8c5872f0e62384c13f818f03fe03bc21184029c270a74a8991089a030e8440590850b661634ae38ed4810302042b78d010c4a3d9c0408d010c4a3d742b78e131daa16342d9887710224f24aee8e189c274f8c0404d019eba02042b783c91c2634047994e138ade0f2430f93e31da216342d98877102257749e48e129ebb3d74040861f0ade3d9eae383a09ecb15bc1d04f5d873601840218027010215bc1e483cb1eba3d94819858d1ece577c2da8877102202749c155df8d461a6c7f995b320753d9e04083c91eba3d942c6856f0b6621dc4088f67270715bc9e48e4a9ecf0e6c03080432a993d76040856f0c4a577c7b38f5d270616e27aec6a30d363d74ad98f68abbf0204312938f8ade16349c755dd80c20e6c01f954cab67097c9b14081a70e02041e4839b00c2010cad98026abb70d9c92f55b38152027420152b3a26600dc959408187920f2c31a8061073650847a094790742203486985ef2b66176c04095db1e5556ce1e583c91e6201841cd85ef0bb63cac05495b3004e385c04380fd1341576e0548026abb303f40d180b6abaf14442484efd9cc20b3c77e55d587360efca468566aba70e6c1df86af0acd57460f3829c88fb0e6c1df815b096211f42b355cf8ade16349ea5399a7321242ae6cf110d363c52ae5c9970632264aae4c09d0511571e405880d210a434c9fdd3fb0b6521e62b780fd10f15716145943eab87411486155c1a61a05d2adfc6051dfd56f60ab91fb8d0612c206ec37501ba48fa062c0c523f556ee10384e70a6551ce1059472ab6f0dcc33d886e83e30df410d883b014e09c410a81f0ab6b05542fa55b19eee0b4c74051cba39622aaad4cded01f23e5aad2c2190cc156862c68bd48f531ea48c2559bab52206aa68c2d505ce0bac7424e939d260b4c1728fca9d273abc1668e92a99f035c102836f0a4255f4597880329a2533aac8c1f503ce02140a38172ab13086c0aa832326dd55263429582a99f20044448803105a1e94152875f041256142fd80d70ad6105c08285db015a17cc83f83e2a98b0ca49a241af83020d440d74d398ede34e2a52d4a521854a6e10384e72b2e4a6c2655499934a)) (q (ReplayFast.packedGroup 6 0x236c11088d904e219561a288c701122322110c2210656230a110c1bd0442181c00f855f2772079c8388655049d08863b9860706fa1594012856306421a1487b8eb703c607940f592eb0efa1d2ca0a83390dcd06f660580ed119e235c2fd8521073a23643ab8e610f8a4b3c463890106e619ec435822110b62354218808f220e0ca4a62923902ee101c468912d0ed206f425b92eb11b650842974e619186023c97849018aca00941ce839f0d92136446986d30d9a232446d82bf287523e696788c2835f230479588d2830b11540d783690309238647089730eba25da470c7570eb225c20c2c213030a4ca447044b5819e0a220c2c4751e5603b41cd839f06ca47a413891230e9a1cbc3b788fd120e242c48088f9120a242429080d70bf6131c3668371030a082c42d886310de1e1433c814b096a23fa470c5650ab20e7c33a8488835f1154ab0937f044223849998e61035d513ea5b89749cc324042738904835f1154ab080ab11c24ccc110937f035e09c41cd839f1816242c3b4954106ce0e5c39b81e5096a23e44808905121223fc1a68e60835f54441389421035d4dfe14294d2835f080c9bf81af11f14dfe87f885d116a2412999c77504e202aca88937f2a3e4cccaed8940a66722d442e90ff26660d14a625333a6662e04a27551faa224b3c10181810f620d34a8f84e7170247ac3d790ff0fde217497f8533125a1d643038655125d547e1ce839f2bb625bc91c872d09b14dfe967820304e202ac49d892b2bb625d49bf81af0f5e1fbca89c2ad24cd54461ce94a691c3237413892cf11be2384a888c0b11dd5446aed8b5f11e1540e4bc893d0f6225c2a69c39d073e4bac26c81e30e5a0e5aa5bc4e712dd522e1ce839f278d513e49c817d25d550ee3b4835f296e454aa16d3871ca94dfe138937ea843508427484eb12d1508647584e511d14dfe967937f11d6238446f84e516be23a447792eb03c64ca29bfc4e909d625a449d892b25d62d7c0f1932912e53fce7f98948a55314444a7529d8ef21e2c03a51af8d06526a8b2c39b073e19ec33c8923264e251222ad165073a11548c8c4510801115628984e301da250c466916508aa2524219820b11c6464436392910e9a253c8d78532a32311448b244558a0a11541ce8400a2cb4594227839d2a7945964a588cd01da250c21a8949041645944719191253a253c45a91af90ba43fc8d74f2fa70e3cba8d7c4eb073a0e7c8d78402a53b0e74905c51108014646466894922ca238c4a5839d2322482c90fc511080d482e1ce839f01560ffc90593c7128d482e3ae820b01da250c2fd843501ae14841cd839f0306139cadd91eb236a216c4318345250609c449983710da621bc3c2929b0942052ca6951919292238c105894b01da250c21a839d073e253c27588b510ba43fc8c891af815606bc4998c7b128e0d645c0519181da250c4a584351292238c4a788b510ba224c87f84eb073a101c1ac84f9128e1b349ff91370272196c8b55165819e0e74a29510f8ba24bc2883c39b073e40ce0ab84ae9fe7113c2004ff18cde5362076c61101d93cde49986cd18f6251a076c39b073a03b42164f3183da07940e44f2d8c0a1092795c18d25d53b1622284249d6f0c841c94e618302081c3ac84b71a32217c42d885d11361fbc87f8fff035a0b2416b93249a030c9c94e4c25a0da4ba2607c2190ee60c7c87a4a6ba38e11a2451cff51e6a0b6480c4899854a2a4a419c83305ce3a4a419c8331cca0b4472b4833859e0ba4780448f8a22123a21ec8330879210e534829f152520c61b09190887310e455b4717941228645af8a068b3f081c27391768a1b029c1fb44a9a9322afa21cc99f054629a220dd4e329150cdeae88396860b4e1c78842a9952e2a241a58ac0843b50b479641f18e5e43d2080c72d0cb1038e342933c80c7022c1e483cb00c6038c99a4081aa06020451d8357169102061a4954280c7018c0b6808081eb139c1d64081843a0f241e5863500c603d412c89a1020201842d29113184a0c1488380810626038c1cd81f10852100c20091850f522a7c01f80c1019e138c2198027156e05bc18f8327248a469423d850d152a558ca8f943b157e1d3459e923a83e30f241e5863504b226842d28c2507b20aa48c28a9f08662adc14b81f08553482c1388ab1150e061436982a910a6487c26784e325510aa654387f7066e0d14144831f019e547a07ac21d01020a2c03183130796038ca3c83ab26b23404a3c8f371e82398401d83a527c2204c405880d1e561f7441890d305520a9c2f785f1020203f407a85d70eaa385c1fe8f3d0a5a1bdc21c83872986106a10ec0630796038c1e4821d04b24cd41e580e328f24d641e580e328f20f246808f30843b038c1e483cb09524cd410e44a980c6018438b801702ce05bc0b68021095202041be80e307920e6c11985a5220e30944518307063e0a242868275052e167c60781ff025e4a2c3d4836d0fa246ac382870b0e950876421889909520204031831301c60f241e5863507564ba44d08a9f0512035c1a28271043a2a541049523100620b420a83d90805087618f821c9133038c1e483cb0c6a4cd455e484380c612a418980e307920f2c31a8c0b24560a241a29335152a2adca2791e0907b15549bf4717810201841cd8085269d12a6030839b007e5534040803f00c6) (q (ReplayFast.packedGroup 6 0x238422084530b5210bc2fe862b110e226c22b85c7035e25544b980c506362cba22bc8d9221a115c2bc86a4835f16a42e389730aca4e1c7738261173e25d4895865f1f5906161cd83d50ba2173c95e844f11c2110422985a9085e06bc48d818511aa0a8c48c4185830a171cab9891d10be226c24b86770cf2526c48a44978d5a1a941898b9f0cbe247a0c2c51b119e236446285fb06ea115c24b9461030a576c46d449790be216c430889b1112189c35686eb06262e7c46d44578cee19e4a4d88d0835f022415288d911aa0834a31885f1136524c0d788c688ab0e6c1ea85a9257a10bc227845308a2110448288c3120e23f43ae820b28c6171c2fd886111ea222404482a50c55112e1b2836706b6540c476444791ca498c4ad440daae617ec4f543698b2651920e7c7370e2106be2b28025064608ec8b982710581061627184eb09ca06ba062c1cf018a06144a741bd87360e740de41cf873a10347f980c5129e1034a45894706d202ac04481cf129624444668cc909ce033c471440d86d202ac0e7894b119a022448884e3081a33244a4440d818a142c4a74369aac2031495441cf818a253c1ce85112321031606288e30a26031406e88e281c3125c26540df87360e7479640dd819e5582062c39d039e25240628203119a115c94f40c5818a03844a6874f088e1034044891106ea45940e7894901ba22443f89267055622cc0c080df073a0e7c3dd814b06d225140a789230896251c27a84d90e6e48c418883232301112e044891106ea03844a691650e9e111c20681cf1292037445980c50302037c3dd8369128a21bc3fc839b09d2132c95084a30a0a40b206ec51d0a42251c66c8942818b031410081cf25ba2522062c0c5088e0e7c1ce893318f6251c274818301c225343a79165011224441ba840d0a3a21bc3fc84cb241e20b445981cf1292037c3dd8369128a560406e436982960da2062c39f073a24cc63d8947088e03844a6874f22ca02244888375081a147439587d5039e25241cd8943018a110c4a5952122422332223c39d073e1b3c79b41cf881a03844a6874f22ca02244888375073a0e7c28d820709d6073c298885b10c621bc9ad8f36881b0224488839b073a17dc2fe85ff12963b144a141cf896e441c4a240e181be022448883751ad6252428d8753040e13ac8d7894501c2251c0c186cd039e4a84446840d128617fc4378497093e42a4265440d81120e6c1ce84412a420f3c21288cd0b52172c2fb894b123610dc31541cf830646bc4a282070a36022448883750a6222f442d814f109a248c26586852b0612948c0886b0f3a17f44a540df811224441cd839d01aa037c4668943037b111ca9040e19ad625241cd839d073e31ec27c84d925d61ce40f7842d128624cc1a884eb03361ba41cd839d06da1ec4804840d201d03161cd839d0c0a112c212408984e2031410f8088818b022406281bd01c224cc4a788e3073a25243d8842f253d03862b2802504e20b04070801f0abe07c422a824f053a1cc488b82850116073a22ac0e1298a0a1491a4221a842513c478421189ee522a0dec089030b0e74288845308010316044821101c20312044c455030a02241108513037914bea688e92837b237419481bc898f141447541bd837a131c47680ed11ca10d4271852f173e23c2297c39911d60e7c10c90f526520e4439788ef068a0c5ca4284b7226a239a263c47526aa2372110c08908aa08848a0831f065223da110c8df259e2372044c455030a088413881bd01da022406b895b126a302c2638b5f12b102260768271037a138c04484c789c615940128c0b058207c4492892f126224843a7865f0d9e0d4437d88af10c613e42828929098e24aa0f8c219063e05540f8830c811303b42978271073a0e7c1b9808902fa060c0c08939128224d42708c0b0d921cb449f83590e9e19ec8a183170cbe22b4453889b10d61a9c2fd85a9232624f2297c39b073e147c290903312a10226138820301da19544338c0b0da6052c0a786e70a72302c2978351011225cc5ec89588dcf0e6c1cf84af126d1b4e2b285590cea0dcc3c281e10f5e1fac3fa86d312820d640d6813922d51b4ea89897b062e40c232ac37304e2080c3dd814f0a72302c883893716be259229cd10712cd14be605814f0296448c1a28369126e02244b2436987360e7c257432188661ec2110c511030906f60de850511a906f600f855f07360e7c0de88c1040e088446b877306d2464c2d4852f11b62e7c1b3831324f6079c838825b049e4c9c19088d1001e2362297c77306d209c43d888c886d310bc36342218442302c46c4221844223241b8875d09c606f4460820701da233c218853310c6216c2fd852111864b3c46385390cf6236c43784ff0da6234a110c75d09c606f4460820701da233c218853310c617ec290822111864b3cadb88c684430e7c1ce8c7b11a61b3428888da837b03b4467852109c60e741cf88f9118e0dcc0de88d90eb219ec11088d70bf610c41b4885b10d61b249df88d30d9a145c46d43698eb214bc25b910711a108863b9836920d2463432a88da837b1dbc8f4418588aa061447c88c70dce088446c867b037a41bc46a875901da233c2908565004a0e6c1ce83692916230446984e70efa0d14a0a835f11920ab49988fcd081e3f423bec77323151b9e0de87732316) (ReplayFast.packedGroup 6 0x18ac1518905011a2352264c75f054218aa24dc39d0805085e3a886ac81db141424c85a90bfe03b404489550936085c46a82a5239201bc95e4217842e447a24dc49b08a6235224dc42f01121d7c1b780ed12aa1ca42d4851f073a0e7c10482a5165e035c3158313079a2234442882d198a484c896849b093a42443c286c9099213844b447298bf617f44aa80ed123112662d485ff003e0aac271839d096e222c27a820b223210dc42d87bd080627b42fe8b9b09321424076851311c912662718b370bfa126428480ed09f2254a284c441122512662fe85f70e521c8428f84e307360e740c1929b09321e14068842d0a22256c489850901111ef615282a301120314605891c89eb1d7425b851f09c60e6c1ce88d922fe144428984f9118e236c46088d306e6053c33e82070d9a060c3de88cf0882109c21280d10bee13d23dec75d086217ec3de488b873a114c20145ffa20e17fa443c51311d51ef643788632b75189e313808f11fd189e97885d111fd17fe2b285590bfe0d14288862712ca14143ce88e703820942313c6271ad6257a313c01f0bfe144460580c5041a259c1a282ab073e189c4ae87bd0cb60b2c16b848d26ba070440188e70f6e4ffa3dec95d12ce4fac8bf8315124d17fe2ff86e9110e259428988e70a0a13e43de895e8f3b13e44af879d12b9221e28988e7003e138c69c80c50bfe0aac443917f124d221e3aa8357073a0e7c1568315126e515c63d88030ffa25743db88930d9a496c37348218aca15640a282508fd70f3c1e8808f0f891f9e4af851109f2259c3dec95d06b21e764b382070d260e7c3ce848d027252ea3cec56512051ab628889748cef114468b466387360e7c71e84951c81171e1b792a11006498a00fc01f0511157e2e58451079d14261ab8761040e060c8bb8533027221748b588930cb6195227ac51d03c21ef4437884f01c1131e1cd839d073e401c24a900c803f441c00f42f18aca1564128c39f0cea123200fc5650ab213d4349801f22d61c3433a401f89ea070400f88e7096e131a00fc025090e13d42b2801f0abe0bc41bf80890a12094415f85c706520e3c33b866311fd19de27a865f0bfe12dc48591d7120917fe28889668b8f159401282bf07360e7c2e3869f1eaa38b47db8fbb1de201642c991cd092a507a2e3c565004a0afc7df8663062e249a284c5ff03e10bc60e08139068a138c062831b0eb608141c387ff10061f8c3db82f10dce1f9c25b879d0c4e25ba27ac34509c60e741cf85c7062613d409c81c10cee0314284832711de1ab440187b722f61b9c49f8c7b12d91ab64289457298225cc4bd874d23ad14260e08677018a04e418984e30d5a0cbc28488fe8fcf0e741cf917b0dce24dc63d895c8a13142497288f68a1303141a284e30fd61f943db87fb10a21e7428486e711b91e761a284e30e16475c27d88eb12d21b9e102818303591ab64b288ef125e081497287eb0fca1edc3fd917b26ba24fc1b1897a8cef0ca4196890889eb171c18985650ab245ac386867509ea45fc33b832d0a130d14062862712ba25bc49492e50fca1fec428945712d2142447446778b8e45ac32d870d0aca156433a84f522fe0c4c1a2832d018a1ab437389670cee4b92373c4e327d6195445688b10fd22014972945712be1b4e28488e68d5b138c49893eb0caa24ac4588509100a515c46f467789c61f9c3f288930ff6214432a850512e9195636687550df5189e1ce839f18f613f41b644f5a2d615942ac870d0cea009427a45c78b8e17fe2b280252179171e1cd839f0b8e17fc31384870cc60b8432a466387360e7c7ea84951f9d171e28889650b8e121c8bf892707360e7c4b38c0b018a0c547df8e2d1f6e3eec3318d572791171e8b5870d12ce196c2e345ff87360e7c2ff862705be19567db84951f75189e1cd839f1df2125477a45ff87360e7c74584951d0d171e1ce85130a0a13e420188e712be257421792f28a7300f42bd93b713c914c63e58368843b20849de400f843a156400c800f0461142e1cd842f079d003e047800e88d7147c28e846a89ef302c06244f5864e0afa10ed3870439127e2898457819e05140e6421d843a115c78d839d1e5215942ac8ee71e7215d42ed83a921b2203437486f321a63cec2f78675287a1aec24f8f0c88af3c6c007803b1cbe3b9c0b681691e1a0e4422b421d843a00dc1428e14843b0a14773839d1e52385404b83a310261e7c05a821d073a3ca400783cd1e7250f49f044cb81f2025c2ba8140893f0d141c080c5092f1dbc1c944578702031222ac257049d112e246870d091510362438406835f15d488541859f7a0ea2007c39b07aa11542e785d10b524af4217839f089e114c22088e1030a25c44ab88d712ee52fc105885f113606bca49892d264e258418d800e835f0e6c1ea85cf257a113c21780c5089653120c2c39b07aa11542e885cf257a113c470844108a616a42178185035e115c04488c51226103448c4457873611540c28f991b76014c1ea85d10b9e4af422788e10882114c2d4842f092e115c46788d529d217ec10691d0892f25644b985fb23b9115e0d7839b08aa06147cc8dbb00a64af4220844f07aa16a424b895508ae0c645974497806255d42bc938c88af255448c892b165e08ec189888b20b506be1cd8455030a3e646dd805307aa17442e792bd089e)))) (q (q (ReplayFast.packedGroup 6 0x1b9c0d680c504060cb4a0788d4804b023400c80dd22ba008c4b881bf12ea02244758359073e122c09c84890cb61594012839d18f6136449d82c122fe24ac15692670fe61f8c6818313227217344824023811a006406e915d037e25d4223808911d6008c28f8565004a0e741cf87290ea2038463d84d912760b04364917f125619f4a5640e1811a006406e915d037e25d43a88729011223ac1ac839f0912196c22380230a3e08844b481830d9a44dc45788a70ff2038443540dd8312008c0848679011a147c04480190aca15641cf848901ba196c33a88eb2916023c4b492f10b52173c4b888e10e5206f4062820506a60c6c6759522837b086419490c922a224ac1a2835f266224ea0c4c08d01ba2412084c08d01ba25ca046c023011200642b28559073e12dc04688ef0912122c09c8675291625b40848183073606243b0859f085e242404783d0831303143b4923912110236044808d0a162372046c189068a34e40464189831200641cf84890cb6122c09c81c309ce060c2a890ff10ba06fc103839b037a157c4bc41bdab2e446421888db037a256a0e1c4e7040e1d4ca3f41bf80323fc20c4c1bf03121d8427b41bf803253620c4c66f00320e7c2458139037e0624275850b121506fe1038019073a25bc0df9275220106fe1cd842f079e0f442e5808b12d610dc46941898272196c1ce839f18f64bac26c91cf02fa1b248bf85510f5e1edc3f788af0df6250497e89308047022400c839d073e239c244848b0cb604e406e895f040e008c337896709d61d4c1ac947f12ba31ec49b91cf260a45fc15689268047022447380dd12be081c1cf8019091604e424485650ab2259433a8759291625740c184e7004645dc084c3532bb6031206fc7692561008e1cd842f07a2042404580df004503761cf8019091215942ac821b03121d9c33a40c38bf6223a044c0dd0033141400c81c30112030c1ff810987361faa061c50b120902260e19107011212dc06189770a16241a061c1c3003202ac271839b07fe0f3c1e8806f0116023c3e281bf0186042428988c0837f302c06284e306a648cc46140c3a20e022425b87bd0186074c28588c2818700640df850b018623720dfd107011212dc00c81bf11dd070e00c839b0386172c5f241c380320e6c1ff83cf0b9e070a0e9c505220e074c0444211862a4d720e9c8d5096e23620e1c505220e022448284b7121102d69c38eda8113144400c80c7016a03140e9895f0386022448a80190156138c4688cc90efa25820e1c96703a6257c0e188e7016a022448a80c5003202ac271821111a233241ff835b12c2037c49b832112a1084600c839b07fe022c1e841d3816a03148ab8018838700640e180b5018a34e40df40b5803202ac27180b512be1d843138965063606fc47381d3252e126c4b341bf8aca15640df851504a102d600c80b5003202ac27189650eb60c6c263850f0422239c1d6895c898f259400c80ab09c6259c36981d386aa197c18d875b073a0e7c1029297247605f40c186c909c2257205ac3ff2455008e468843312a1006605a852b220e006425b80230fce239a011c0190d261454410401f83da05d200cc563003215942ac839f11de145433a92208033007c2ac8019046202d42718565004a131c15f80232296023c46c92f12192173c062897706a648ca011c565004a0afc00f8559003208c401183250d0a074caa4952b04ae05dc24386c2898f007c2ac80190462142c2ff8313016a081c00f8559003208c4284852b09c60e741cf84c718f625b40478183257a4bc48968177085e173c8a9813911c225ec1ac91768bff007c2ac80190462142404792f104c217fca62808c8bff0e6c1cf8fb51fba3f8429f84950246190cad78466898f007c2ac8019046224fc1a684c68ac7007c2ac80190462142e047910e8a130a0400f44f5890e161a263c0b50a56007c271808f257a4bc421782610b9e05dc4708139028a131c477820722ee060c27c896c898f441c05a852b09c612dc473820722ee1e7424dc18309f6257205ac01f09c6156400c8505088e441c4af851f0a2225d427c89690d9a02d41a2849b12e619e43a7823124aa450c4b888a70e5221aa24dc0b5068a141427c89690a2623ac2888975003e138c2ac80190462302c19780c50eaa126c09c84870dce1b0c87f82570ffa1bfca6083151255126e2ac801901da08c205ac5050a2623ac27c89690a22441c4af849b0cc600dc05a84bf05e3211c1d140b5806e131c04b89750d260e8c409879f05e204e4a5d82030169126e282851112ea144c1ac88ea81db0cbc2c3408d86a6031200fc01f073a1144201401f873603b404683cf085e1414076808d003e0e6c1e783d508a6110403788d512aa1ab4282888701ae080c24d8089054a47dc931449b8406035c39489190ac6041c3d08499a2060a42223c36f06ea022448c401f8bfe007c15584e3073612dc285849907aa114c220806f09ea082c88c87bd10c2219c3d18805020e035c06a85090a22144c223808889330e6c1e740ed8a0a17fc28f801f05560e744b884b712ee144428984f922fe25e4476896b125a060c1b9814f0806081c2178453088222d446b89572382216a046c5a90a0a12640768919093610bc04688852206114c89088d48ac7246401185630542031410bc28906b609fa046c729042e) (ReplayFast.packedGroup 6 0x138c24889590aae439c65185790742203c441863b04b645bc3498975a1ae32723a4c5b309c6142424885270a5246144f245a388a20f42284cbc50b6608cc3a4873b0e66168c02a8975090a192c2be86bb04b630ac2b3867522de201c2ea86e90c2a203464e90d30a112f1629385290b66461411984e30912122c02a857d0d76096c8b789e588a205b41e849758b6608cc02a825b12e925ce29385250a52006c00e93f107ed16ce4f28973270e001c2c28c630ade0e8440590850b66187c64e4a1189ca28423c9c0510f2527963a081f909c62f142458b7f0622279435d857d0e76517c28381f903d60cc41328172978b2f144f284850d7625cc9c38c5d193a32146458a490aea0e84404880d2116434c5e58c7716f230149cf883c976b2f445da8bcf179712543c34bc593ca12144b98bc5270e317464e8c7717d632146459133092a4b6a5e2c4e316e70f1c2044b6785aa0b9c67b4b5397760b545f0495b8a4a149c06c93ab12b631324f8d387194527969c38b6713ca25cc6518c5d193a30ac2b989f1044a29245b98b5327021efa5bcc4e3149d2dce6518c9d0de227c42b984e316e631dc1e3840912b215846024b73949208942c9878c96cf04e48784b5389c6164c63b8a4f878e1002524c5db25de31f24f8c63b0c7a314c64249eba75612224f2c00712e627944a99387193a1bc445d8c8a93cb001c4a99359194525ce4b982611802097c4bdc1f903d605ca4bcd3ab091525de6c395091a9d25ce4b98975a51e15fc27185270a4a08c400b8cdc92e7300427185270a4a124466e858126d125c69c38c8a92df17042b3496da70a22aa24ec86303c2127429a496b809e4a724b4c07d004d050e10684b70cf2050a4b3ccfd092a33e24b2cd2919160b9c6ba496180a22f124afc2d518d9257667f82d31915256e6b482eb1909036606c8c5918560b5461b40d981b2341c1698ca292b31244629848892af01440298bc492ab2aec32f8ab892a715b42b88ca292a31444337916c929f2364481467d8cfa51b24a6ce6305d6546a309c0a502de184a075c0e701d623724a5c11b08cd245648a815b095d25262be86bb197d22ee34d83a1101e202c4419085117515de9978576928f0bac741479390ca00bc3c987c6928b383470f82d51c55250e3ca8813274525067c38edb05aa3daa49fc0cf1b2924f69c38ee2803f083c9068145003d04161058104923f1d74315482f89d2247a3ecc82f0fb244823c9c79300e924ee23684ae8fa71f4c3fd49399d0239bc16a8e54926f231c0b9493580d2352a499c5c50b7a159a498c75d240124be3a8865f06361be492b93ec925b19ac2398488925723d40e34929841e457c0e245a38466168c2cd8054924f3c8c16b8ef2924b03ac013492383fe0a5c8d0492188da4c2c27d94b4923f060c8e1945528ad24760c182071921246e21b820b2375246621a906285f303e401782f90aed245625692a30d0e0afa489c59b0b3201b4013410789e614ec0f2930a8173041c08280530056025c03a8a4f017124461b581cc903b20741b448b38b3622ca2dcc64d0b0244a415e8017047608c22dbc5b90a8216da485c02d00e924262ce956e920f11dc326813682870c6ca17935c801f003c0a14905801e4e0a481c00f25d9240600790da8b7f003c2df4537801e14da1f8c00f07e123fe0078c6091fb003c62a48f9801e567a322c00f0c8923de007956491eb003c94548f1801e561a477c00f248123b6007955891d7003ca2248e9801e4a32304c00f0c11239e00790be91cb003c9a648e3801e4d3a11fc00f047d23860078b7891bf003c8cc48dd801e4c3246dc00f21952366007913c91af003c87248d5801e4b7a469c00f231123460079174919f003c88a48cd801e43ea464c00f20e9231e0079072918b003c83b4027801e009a2b3c00f0acd230e10d93009183144c8a248bf869e4bfa45ec62327c1194e7078e1a89a7194c269847e9167003c35885e30a6d22c637885f0911f2dcc76c488b8746102c21e45eb8aae17aa1afc35706bd13262fe84c890670d14419488786ae35fa442c74716a5208636c94408e3b083438e47f381d237d23f5c6d9290d1f9e3b986c68f8b0c7cad247bd841255f23d7c2552b291e8633f95708f3b1d845b3405d80ba311a3b5c05d17951d9e02e8d548e53017463f46ff80ba301a369c05d1ab11ab602e8d408cc701746a8465580ba356a313c05d1aa517fe00791828bd71574a7f45cd89d251fa2b2c4f924a5158e18994f28abf1d4c995455986e64c422a8c689117d143e1a38a488a1703aca9945098aea17aa27bc18d09fa483224bd3130a650cae195849689b3084c94444c782ae01e224dc8550741111e77b8f09059239721d6c43323c90e7e27591e481870824061439d8bf610c49e6439b88a210221afc4e90ca902ee3ac80ba8643268c4cd84b7133d0a362cd825d22b50946007866f0e6e55ec60f4221841a10c42fd8018837b00ec0de41d38e7e1cc435f41bf8d02169a0decb51075106261468e268213081c102820313b900663af89f0801f006400740e186562e7a06ec76b18b50316018938c811b1da491c40898eb23462012c0cf28a5008e1a891788033441c00c839f0112023406e915d11d6122424581bf0cb604e44ba8359004625c4012822112d203143db88af0caa13da062c1830ed6)) (q (ReplayFast.packedGroup 6 0x325c5a9481b9802322c126814d090e3004651800712a6206c40fc16d1761206e2c2869b0b6a21dc408950e8a730ed46858c3f0a722564638928f10f914e629c8c3e8f131ba486c43b5876a1e2468d8313255d1e2618981f9076a30045b74509990a125465243b58f12206c126814d103e328c1da8ca50906321418981f90e66149c0f587410a121b0424a869f26de2aaa40fc789103d250e2438c2a8f130c4c291c1f903d614e40ba43b5862609340a681f90e8208cc18783b51036120429182df058e258c6278c4d186e193415f801d0a5a15ec01e8c43030a2f2a291c3130e8207e4119830f076a148c126814d10361c342408c8b190a30ac1648c690c9a0afc00e89430afa14b465f8c770d261e224a1c3b5185600ec64580070b0a21d635192ac9037206c65182e31855206e16f82e118b10ed629c8509062614e4126814d09060ed45e28c8519461a7c0fc81eb02f20f2c63b8789979656b429f43b586261d040fc8233061e14e41da824d029a120c0f580070d46206c1708d691a0e04a415f81790aba4fe49e987891a7d206e00386a3049a053424183130e8207e4119830f03d632146348129057e05e42ae93f927a631dc3c4c8750a7d14e61268487029914266ba82e1191509363c4824d000e14242b8803921d914264a185090e8207e4126881b00aa08cc18780070f1215c4111858512c61ed4242906117f6344c679939d0a72190c4048bf11a1d250e284874103f2093440d805504660c3c00387890b0a250c4b1906112ea1a8c01e92ac92870b7c3c4481b90361e2427185270a4a0b8416389eb1a0d206e3c485091a42206c16a8cf29037138c9f94789903600ec126887d000e15bc3c483a090370934003856f0752202c842881b1802250c4b0897327a6138c2458b7f19fd25ce1268c010a12138c293852512f233ca4b0c24d10fa001c2b783a910261eb4284811902760b2416781a51a160a1c5fd4943849a300427180550921206e12680070ade0ea43c4c50918da202c842824d000e1e249e98c8a8f131424636880b210a0934003858500aa328c34e913e8e9300b403a8c4912c114c62bf8257222114a601d80311755148e291852918760b6461f452985be0b94685452398da30ac16d8c70849b14240fc85270e8214a4291824d0e921e248c283cb0a5a0c3c026881b12e614c45e78943007a01d41638bba92e71e2429684e3091225cc5bc4bcf994a4d0c5d84bc58452207e17089f09037138c293852517d51e263a4824d0a4614243c48cf905960b1c69f853118ed1e2612687490a46142427185270a4a4eac2448531239e31dc16c83391a451d26126852309c6149c2928cdd091600745bf852d18860b2467c452d8a4e14a45ec424d8a4e138c292852d19ba04541268b7f0a461d2461b803b100e0b7c16d881318d233dc3d68287027606945fc47498a4e138c292852d19ba00740fc85090e8209345bf830d0a460b241638c2b08aa346c6179343175511562cd84548a5b09345bf8523090a14b467f82cb1ae914b629684e30e920f342004749849a314c31d848516fe148c3a48be11b0e00c4a1383a48e931a7c2bc83a1101e220c86b82cb1a0914b61268c530ac2301428481f909c607ac3a48408876b0b2c1638ca2849b1424271848b091214c44b884e309161224291852d0a1214c43c481f90e820ed418691cf025207ac0bc859b00be0974020802704fa09321dac4e309161224291852d0a1214c43c49061051a206c6428c6917620ebc01883b49037206c1638cfc903700f49d18809102620d43ca83af26f62eea3c4c50903f21d041878cb918ba41849d18ca9101220d41d7453183f207ac8d3826302f114b6271848909160eac28481f90e8208cc18790610a5a1e1c2988bcb12ce0bdc1b487cf10220e842ba8d668a63138c24584890a121d040fc8233061e418467f82f70f120e8429888088a5b138c244848b2116202429683a10f1315d46b9452da116202440d87830a121d040fc8233061e41841d5852d12ce33f41d083a30a8a0014233452d903e1e2417b83688a4714240fe81f903d607cc68a8be50a4633cc2968cad178a2d9c6894bc58a1214b46568be5178a12146908579074220248458bcf17a234425e7c50903f207ac3a4c3cd02f114b6284852319e607e43a0830d17ca0eac5e281f303fa07ac68a87490e660a341e88bbf08a200c41d18809106a0ebc68984850d8234848b7825712bd148e5f283ab178a14240f981fd03f207ac68a874909c6149c3a08525275604a42448d1320c2193424a830f0b364a042b38c6d2746202484588350a460f345df8053076e152423184c3179d148e28481f303fa07e40f58d150a46149c29283d11a22017c020852d004e2df41f790c697d74eac830848897cb142468683cb177e0f1c6888599222601342848d1f0aea50746684bc58a12138c29385250a52337400e8bc51a1a2f662cc83c4978b14240fc8c3b100e204c3ca88092116138c2458b7f0e820c3401d8bc5079a0a346888cad17a335dc5e7d2ef1a1d2f16284937b177d2d9e24a8bcb197a4db24f2c28904f20db24bac2c719fd1d262be87488a134e1c284495996ce34cc1668d068e93138c2ab89588b674a3c60045098b66138c284849112b2155c8738c8b194615e41d0880f110618ec3a489e5000e1a6c4ba49e58b66) (q (ReplayFast.packedGroup 6 0x1c7fb42f9800e425a12ec0070c7104960038124849b001c3a541ff800e07fa11bc1810d9e4b0a114c20f1abe05d2111c007186a50120fec8f10d8107e62ae864f0622549c90c41f380be097490b41eb86ae4782090c4371539047e0c1859e80e70f442cc85d280ab155c2e9403988662a32017d16f062100462ba80f92815001e00382810021001e4b8803900e6001c02a802f023e328c6428bb10af200c41d488091026203c84588350f2a21245e581fc823f15ec01e81f903d605cc1d4880921160044111811f176a0bfc19c92fa823f15ec06cc03d284e0ea2017c03900aa0eac4b88073000e14b428c8d0718d22e7467e8b5312ce18f401780532a1e2024409880f211620d43ca8849076e0ecc233846300e214fc25d858f0b22035c08f8121041610cc34c8d2d098a446a02ad387179e00e602a8039000e088c0f980d91856258c1e58229188630bc02c8593007a507c99641f382da088a02ac22302da01520a6c69b2559015601c8c4f000e256c4b184950796310a01cc007027201cc24640078022088c126814d09021c3401c9387046e252400380550b0a0be46428c8b007615bc1d488091026202c8458795210a2f2c63b83b527f2154c0f943b58e922ec217cc223049a0534243895c846f14b49c3824d029a121c11181f903d6257c6344039802209340a6870d090e088c2968963129230da008d387002200e464e41f3997e1a4c2da4039802207cc17c8c8b007201540398c85000e15bc29c803b075220248458bcb18ee0f24640880d21a629245f64039802200e411b8c8a8073132c00883b505f20f2c039850900720b946938d23179615ec0c24509990a31dc64e8bcb0aea00ec0c244cb84460be400883b50da208a46228c5c876b07cc126814d090e0be41e58223002201cc2968c2b189e310c6268c37007a15ec1d4880921162f2c1148c2e85f307cc126814d090e25ea11bc1f3049a05342438d2905ca313a0f9c1f3002227c2114c05f046907ce0f98011270e31c20f9c1f30c7a004411182e705d230ac2bc8229000e322c0b6869b1762543c64e880f0de62e82114c01105ce0ba4615852d18d2088c17c8809211608dc62e825b0b360bfc8ad822885f3088ca87881e846f00441738c8b03e608a41e58bcb18ed08d612d93ce84530b9c00881f300e625945d8950f101e21244098795101220d4845803126fa07f65cb863d049a1464652850900a614fc23383b3097601c434c811f0242035c219820b235a14ca0f9c01100e632146b482e71a4d01ce126814d08ba1204241895a802314b4126814d046a00442408b7f1a0d004611a82230a5a004468395b30b022eec0f9800700aa161411185b30a5a30dc016856f115601cc66641f3844616cc2968c37005a0984118804717f24bbc67d8d0509963332008c011046a088c2d9873303d607cc14181c50452001c43e8585046e56cc02a839703fa2fd45d3802d0ade4f920fec1fd044607acad98283021621f400392ef05f22f2404b82fb0f3e204c9eb42f980aa08cc0fe8745053a001c43e92ef12ae0ed417c8cda876b21f40d187450e6603e44bf8985054218cc4c542f9812e00cc1128cdf02361de43cb82fa846f4bbc6c389770c3e33c2114c2230b66206a008c235044616cc126814d1a4e30fc699811b002214444a4401185062ff49778d25012e088c2d98c3f046a34ccad98bc3005a14b41da822905de1f843f2874503fa1ccc29381eb000e01542c28957044a08dc008828b0f9e4c24972863319ae0e5c085904c846b08d443e82e925de3494003856d216620348698d2f2172187c66b42358afe088c1308231008e346c2d98529046a0ba45e18bfd0af20ea4409879f25de34949e28cd6846b088c68d85b30a5230fc2bc83a9101a434c62b86f3212a2e32111c52d076a1d1439d81fd03f21ccc29381eb0e82149467993ab1a26148c690863d0446342c17382e918da30ec43e8d1b0a622efc1878cad053a334411292ef0506343c68f871117f6042c2b985db0de603e43c689c7046a26e2111c3b50a4634843da8c6d05d630ec2968cf3067221b42ae874103f24bec18792ef1a1e04a41118cd1050a2fec68f82f9177e010402f825d11c648623dac2231a364aba111c3b512b20ed42918d21000e15b42c285250a4e14b467993ab1a2618f4126814d04460bac3da8bfb07fa347c9ce8d0f26a62022296c3b5049a053429682d1059e0b344a98943090e30ea4a9cc591946254c60049438a7207e40f58943251e257ead98172928709344a1814c8a7309340a6848712c514b615583b50a720b5c2968d0b0da234cc09c895dab6625ea296c53905a604e4155824d029a14b4003828101b2120402a895d190a2d9c4af8bb100a2242c3ca88131155257e63b824d029a1c342c293f90aa6157401d856f075219d44058693210d14b609c852d1037346c4bd452d85a604e415580d912ba09340a6803b0902321464e85750752202440988350f2a0ebc63b83cb0a5a2ec4026890a8a730aac29c881b05024e1c615481b876a4e1c40d8959850231b240dc3b5049a0534243881b270e254c9478c8b251e05b45d8824d029a120c64280312a1e202440988350f2a0ebc9be8ca492a734849478ca2903709340a68487076a300440d895f1a41206e155881b05aa09340a6848719e2001c2c28d8702da) (ReplayFast.packedGroup 6 0x44455e4121a89a09a4a2689190241352e304842a9a83236414e4d3fa61e238a69bc2470acd34ce5f088ee98db31b47b64d2f8bb617ba696cd2d05ca0b347474d2d9f8e0b4c7554d299cfa3bac1698f7283cb07940e2458f83e6163a48ec4e7123930ee0fb8c3a83f3195c0fc492d89f624b243cc03710f117ae2b085ea98e70124639481b840e42823dac6e10f6906560ca881a9a4f10d48ef47f382a61fca043c08700fe009a692c51f25b1171e27485c69a4710d4a674141806205022dac37d0b6934863479448993f083464f4d1f841e55a268cce711db60bac7c34d17885250fa68ac2e505ce3a8a689d34701dd0ae604e828526ee063e013818f05713446619949111a1343e3b991468c2702843094d0d8142029429c495792ae4d42685c40307ee341e27c840899f33dac73882d31db52d8e5b1835519f13416464830c9a0733f413f4cffaa1a291a639cc7310d933f619c828899f74e1c7844cf986b2290a5b1ca5506a62d8a67bc74f247533361b1904508952eae2cf84b08e670f04a214459826207fa226c0c708b233341e5844d0e662eaca974cf3952e29cc53f8b5f153133c603183ce99d729dc55d8ab916be2a1251cca5514622d7c51c4cdf9a6e3aa478d82d31f85336e5838ac5160a2d7c56a4cd98e9e197c3534cd795760d645094b338ce6234215cc27905720d0a287c50f1665231646284b099a3029413f412f891604bc66e44d389a6124222cc45929f5333622c8634998728f4aa34cbda70e3c3265cc5cb0c692d865b0824c911f04e44474cad8a221c4e3b287129953170c2b34927924e159a652c6f31be5328e2e593ca993b1b6412648f98e721c4a2f7c57521d617ba318c72d0e7218c226dc8f909b5325e2b790c50b5d18e631c958f0acd16c62b785b10741315601d8dfc82b7056c62a45a78d16169a648cee31cee0b7c7be4711920a1c42034c06902ae0f12645c125025e123221fc43f2791321605388f907ed10f621e83a499030f040134c7f918e009c092817498fb014c0288f5e98f740ac75682d71f91134e269848c98ef165c3484c718eca1c42636cf9705ae39ca634ce7305d63e5a5b7c03b1ca9255e5b7895705c23ae2631cbe1061931865f0923098bb07d40f3817498b707d484c829c98b32f841884c5781fe50d22c7c21906ee4324896858e98ab11c4257447da5c611f499c46e38dc61b7c4994c53902a1232627c52d21e5313654286cf157515ee2bc857b0aea3d12624c57d0b2219d22c7c59b0b1d28be5238317145d088e111824c988f0a641334c458e7e1cc43604c43967e04ba61fc6df0dc616fa1edc3db218530062cc958e876b0ed4600478189d61e0261dc12d121130de35883c483f70fa43e8410b83d207ec0854c35ab8642ba617c51108112d062c8912a96472e3c5a08b2297d71c145f548f7803623da615cf151de20b5c72c45858ec6161260fc15300d9301e14b8310980b081c101899e922b205448a4c018dbe159a47bc01311ed2d8693f868b0acd257e4af8b6096ab19ec18b8b548b4f0efc2d34bfd8196012a5fdc0f9286919461be865122112fe607c807697eb400c81f44d189a249e25f8d27909fe10225f6c51109112fae385824c97cb14448b64be18d1a1a242b34bd1890e10225e7c8f909bd2f26307860b0a6e074a5e2c6730acd1ae635986b904992f0e05080ee97772eec5e190290d3e407a5e1c69d0d4640821c9c3910726079c9384bbf80a203fca744bbb9fd23f9434d8fe2976b100c5d8c409175713e493c4ba79c7e03f407c8de097431d8c3884b9d849e23d446481fe91ef007447b41c983de079c0e44b9795262e3654b84b7151d2dfe12d916e96f354c40de881300161e544854b6f92ae39725a9c05128392c56107883a94933fa41758e9485730ae42b349f191e2132a19bc769066d27ae01e858b12f1096612c921892f757548c249798ade4f524bbc16f02ce16ca4bac16f02ce07fa4b9c56f27ed25c61718f2292cf23d40ff49658252009a4a9c1830d9a4b0a447c953111d258e16f82e31ddd25862b082bc92bf0c5c58a495d8e5e1cfc31b495b833207fa4acc2750acd255e16f82e31e691bd637b86f520750cf619e828892a70bacad849438a96175423484c107ed12e642484b883fb14dc0fe4935814e028c29c4927a13e0fda491c29f14c9242629482be91b71bdc2f8422391fe088a467cee71cf20b4c7b848b3a08a481c9d5487f892a046c31e8cc3179521f617282e71d011c3e126870f06f20db240fc81f05be0b1c744481f9d320b4c7dc481b87da136a3f2c12f004d064e0c9818f004d1f8601590c082b3056409b47df83ce490a3edc37b02aa07fa3e7c021032a42c4270452f8a5e249c72d47b588da4aea3cbc33920891d2e20e91848e93360c03b47458ada41ea3a0c0a503fd1c8e36783510e451cee19781768e6711648ec46d18866035c10587a311124b5448f4007800e248a358c00712691a6600388b28ca3001c4844613800e184a323c0072b15106e003841a801f001c00743f5800e0fd231cc0070fb516d6003942a8b67001ca71459f800e30d22c8c0070c8d163e003904e8b0b001cac94539800e42da296c00724a114a600386508a4f001c8ce4525800e236a097c007025d148e0038e7a8a33001c43f4509800e1f7a265c007119d131600386b0876b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa45cc48fd91fa4bda4eecba71c45275e4eb89dca1231ac45ec418fa6be02a40c75021aa6e12427f0c01323613f5e7f080269f874e1c62f47178e2e285a7e0c51324913a9e4e790211d820b3c7eb4e899d123a9c80c82d71f813a369c38da494a32b0455c84eb142d27ee5288a78939f273c17482d71f85273e74682d11d5127064fd89fd13822d7c4e75087a2120a7283bd3871b3d0a5614a8e209b23033401348df806200ec6c841418012050205ec0bd0192237a83ac2cf1a323b6246fc20f11be24da839c26b064632aa1a3c347141141be5f090309fa74e1c7774e89a0de3a241748fd2a0df0b3c1688eb89e974e1c7064ec59f2636dc7628f4aa0d332ac1ea4ee9a70e3ba2831cf4b268636da827c359209d33fe1d58cc494b7296c67f4a3d890644d251bc0970281143e51b8a3d0a1d275e218843713ad416e83088150915413e1a78a0892f725ec8364b4d886a2d3281fc5fd10dd24965bd865f13cd039e0738924930f10c44c35031aaa60cc2816c5fd0bf6298a637d38718dd403e9c38f18919323241884e4f8346393a2d3c7390b4d3c769c38f1c805f2f84017500dab7a42bc198500982ae12c4803c72f0e6e1cfc5b04249845609227fbd067057e05440b94c3ba0ce30ec0b94ff58266539a6d0cdaf05a236827f9c48d102a14ba525c269131210d45254fcb8e6e1cfc3a18b6096d30a3483683ce8e831d044944a4194822da2352c75928061d643524e859f960b8c1658e849f973abc1648fca9fe300ec0188d9881431ac40ff80a1004d257e4af831506362c925d3cba71fd303f407f8d8c9c47388c7c580fb1b6d3f86463806c9fbf2f8490d47df81d61f7a7eed0d50be13ee6a2a931c8e83032405e88c722b1032e0508740817f032c05f88c69f1342ec71b4f0d91a218da74ecdff01f639da741c9972846267a710d53f29962612688c99712fa0d5c4d243f3a372173c1f94bc5802a342a5dfd3871e252eae16882e91d052c56067947c942313ac50849238cd62f122d1c923151d0fce22d83f289c330042b388fd17550fce0bb813f028e0fcc27085a31537181c69f45a3a87e168a270c3f320da168a1f9c5cb07e6343c2708e9c87e70fcc68784e19f1229ea1f9c5c307e6114468843f388a216ec2e1817723663d7c8388d0f225a11344ae955507a233ec90d8fdd07e6180430288d116b60c84a648a9a87e7257490d844d19f60f44aaa8f5f20e2343c31b83f3064238842708815050a4142270c3211ebe44b424483fd0fa2138454dcfb91536210a1f9d21b27123d7c8968b1507e644d440a8bbf1e1a0d0a7eed1b319f6468c83086af028a0c847108fd5177f330c1b68bbe9fab0a141a14bbf9fbe3d646e48f79177e3f9a786c28509a13a762e184511ba63dfc7ea8fe31fde3ff40189387074a3c3440991111f7e1e7c74e95d91c6d3f569c382811e193f4654b829f14d93f36066804a9f7f011c8d845ed8aea17b41d444b3a54612ca7ddcab906362a4a7dcc177028a01a454d817904022a4c5538a131576461c2e38aae953710cc55084b715353c0e0a281768c734e1c78141d582ae2d8431c873f03aa541a75fcebf1f713ede10c88ea9f6b055c951958f049d3ea622084029f332f641e84f89a43611444ae4f6794ee0c5c55c4f5f83ce46fa7aad5cb13453cee1e0806c9c6b388471a8f7c9e6f14b42b347c38b1a1f0a79ac48d092213e49d54f2b80360074a7886b09e5341b41ea4f23845616948324f1b85e212f2185c30b22913be6018803b1b2d3bde4998ef58bbe178c2624ee7a87e0f422fac33f033112e6407869b097112ce2fa84b29a2f345c8c24edf85ce3f7a229c453185d3b162c691ca9d7f3fd416a8f0880f341b42fa80789d6f17f48e84e9385963b62524ca491e053a3e09682c09d174cfc40a86e49d0f18242124e7b957210dc4d14e75a7fa0e2ca8e8b8e9cc71e94853481d892a2072730d0450a5d397e8c3933a9cbb09d45f04b7b96f639744fe843516ed3976218843713d120be4178aae8b3f1afc2cf8932923b17f42fd8a2090671b3448e452f906614ba726cd2d1e3d2fc65f884028c23184477f41e5877610ea0ddc1ed03c906de0dd81b703fd390686990e091ff23fc26e4e3d986233b416b8cca9c4f4dc470fd3871dbd2d9e76f8ecb16ce3b626bac55323292dee5008b9108662dea466ce771f160b9477144599aea3952096c12d08b1169e2d388cc9c371cdc8744081810228dc1ac94989c1f35cc1444df586ce0a2268cc2e51be9258e4b18d1892b70ddc1c6835b12b537f676f8ee5075e3b626fac2d31ed917869c38edc8bbb17742f0850910d10e4e14083929be717546854d9585120d8c9af41fd8b7a07f264ec7691939361e1b284d89b0713e49834d7f9cea3e741748f889aef00ec01b8dfe92c7258c72a82e11d0135d61748eee9ae709c41b64c6998d23b726b4c1292445359e67e82c096cf2d9c77249399cee0bac7d2488f911e24e231cd2030c71309661293209ab739340d18ebe9ab31ec453f4d3784ea34da668c68d0d1e3d9c5f04c55806e31520c5c18b19a1355e39b872d0d7d35569af8d538dca49e2268c40309a2102202ac55d00a935462fd8aa289a7134c28442c3826a0b0c6a7c277004d158e2b18fa91f061a6c7c34a5185462972526cf731f620b5c73e4269949a262c2198a508223) (ReplayFast.packedGroup 6 0x1094a4785c30b7610ea796d5cd0d461a7c7a14f2b8aae154c8714a6b8c3a4e6a001c63d001a000c53583a89e33205499f92b89dfb113406e40e782b656440734ee79dce1d74a1c4ee7956e1d5c55c4e899f320f5a62ac03d18a90ebe1d791c727453936150931b09911bf63aa86fc91f31cc447c433786ce0cda721ce4314262aec553846d0675390e72184eb09ce2ab42368ab49c87283c50c846d1421381e1ec8d268a771144ab3410789e611b4083853b0e6e519a6fdc26307e535665058d591531368691f95511705040639781009ab70d941444b3da1b23bb2348c6911c0e356a348cea91c86069480e459d8b3a43e2327cb3d19ed16862c68238895712ac2d0864f0d21365638f86a69b23413c50b4d2d80a23722689cd95080d340e36d8ba0929b25347ed8f4505a63b2267ec06b004d1e6e3cd813a99470b5c8144bb5859a3692590cdfb05d2366a173c33f21d10b366d082cd05ce371a54dc66f2aad291e18a831b165128c60ab8174903f00c49a043ed89f20fb42034447903e111a4a8c951267926fe6968efd1c9925ee7fa840689a71aec26949619bd64d0c7b1495ba6be487a476c8c711ba05d22fac37b0fb604b42fa48e7964e28c42748b208beb02942fa48d399fa258468145b582aa05ca23bc61728b911be7d98f7505ae39fa20dc67b137d0cee27484eb155d05665438a5f0546265206ec0dd0eca106ca0340dd82b216d406e8d69271611bc0a2816b028e05b41b6833b05f203ac2ff84511e32344a237c15901ba4e2c6b485b50ee60e340b2816d063e0afca708909293e1814228863521220f4206ec15901ba11bc22884770c691f961bc8197014111be2da81590ee6114431a8637214616ec2e188e711a204ac2378473028a05940b683d1078a006c032895a8b6b16d4228815928d6170c2dd87e50912411413c94968fcb16d46b4815908a2489ca35877d028e05b41e8816b028a4e2c2dd8483201a13e43f295bf148d1f9600d85f50d6116d60ac845128d6328c3be847782da0f4409f814702d6489c19885bb12ba40c4a1f824511a6237405285b4883723b4aad415988a2328c91381590eca123431a86370d8e16ec2e1860103f2525c7a3906e82b30564795833125460f04a7791671c26114431a85c316b62ed413d8d9083f307cc77341599e560cc40aa848d08a218d44ae85c321321cc423b81f90836021469f8d6902660564818441ba1de35ca0fcc45112ba18d40aa837b091a444c3f2807d010a07cc0b781f907960c44a198d69208a33f4850841a8fcb25740aa8f2d07a111de228848d1e560cc431a85c312ba1f941389045206225ec1448d3708ee033454d497b88a22574795848d06621f941389045206218d42e1861523623efc68d8029250a0f4413a850f12f6277463d840b087a3a223f2c45112ba05541bd848d0fca3cb6a1f90ce8fcb18d42e185bb2aaa0f4403e808502de1f940c78f2ca22705548d88013242e433e79a8310a13318d42e185bb12ba0cc431b86c70c022344a4b81f91dce40c2795c4510ee60ddc246849108ea227431a90a30c02180c2e1856708de11dc3be821906b63cac1e8807d010a059c01394e5176918c647686309e8f433c44e4f2b9e560f125aec047046103762e580dc8f031e045ae40dda6920372238c02108e2231248ad2a3122934662e883d6969b0b3473749d793ae50dc21b8b4c948f30dc1e24a3f9ce6346476e4909a1322422346cf531cce0b5c7a346518ca20a72077ca47148612dc51f4099813203ba1fac68d07e9443e6df9109a6863d4a5b6c51b0a3e14845b6510789f24b82880c07d126d43ee35d9196920b241447883f4a1ef15bc9f350f3853e29720accd3f02b234da702c0f91c09056623b81589a1b343446e41fd91e207f436243bb8776352a878c5d10d8543964b8886d20a12d6e4518b5a9fab4c7c4b846df8dbe3f52345c68b21c90d761ae9276993b0ddc64e4df9811637e2368c5fb0da11bae3a786ea893b146c24e447d8aae11f2003c379000d254e2748952925f0d544974d2586e634922e3c2050b8d1c463b1871097eb0c4c5fa50bf806225e2827cab309ce2ae261bc441186d3f2e04383d09e331ac41e84c37877a07ea036c3c700d9292e130825f07ad0ef61de90a0930f09c4088426984d2292c21b8269130e292a45dd367186d15b62b688ba986f44c41ea934b186d345685f8f528cc30c8c3304a498d3a1d124e4c2a3139125c652490f11a2a25c472d4d1585ba0b6c7324a499492345478a82e91cb125a6042896891471cbc7e5415d82ba228c16e82e11e313b7e8278a8b069a2862216c3c7085905764518edf1e1101ce03983d680ff01fc120815d0a1543b61059488a1d743b487550f185be0b641708eae9d0b3a14a804f6b9ef23e1c1688f6aa1db43b474082db1f2d43b616e82e31ce543ae7bc8f8705d239c2874c12d057543961df84ac870b1c841c250db8776183421250d58532485a865c2a52a89431e5098a17096e283a860c6090fa142fe73382eb1d9542f610d8172a17708f4471506fa0de0cc285bc33b06d942a600b87cda77615743e647e58c262f0c3f2442b83de10ac64250a181ce10aa84cc379057507ee01380e703f5275e4eb89dea12f0d6c15e4eeba70e3baa711ca6f157e0a8c4d24b99932626545af89a488ff1224810847e8d53)) (q (ReplayFast.packedGroup 6 0x4ec17a811920be38ba059c1db203a004c1308fbf046a115471782cf0502391a058c0b300e20024005879b016102ce3c8878f0f561e64059813a88ab4074014811303b6201c40987ad0f3e4fa409d41db8226098480e80291f7e4a3c68d8d9b1c1239fc07c81db016d044e1308fbf251e346c3e68d9b1c12044c07c8e7e856315fc13086bb1109044e94787cd1a36366c80e8029022639b40289340822709842bf928f203a004c3e68fbf1c120a047568455046a485c17a8e911a6e18ec7288ebb0246077c4048113069a0ac2728c64b11170b444a1481f81f203fc72547cd8f9a0b5c1308fbf0502207c7604885a32e22144348f36903f098480e80130d764a3c0148d1b26ce1f3468d8fbf1d8639440cd857f1d92207c22a90d5242e45bc69b827104ea185432585911e6e42bc3b9862f0a1e405c4ee888b1d113b267ca81a31c513b0e8c78dea903f3b0c0d180f91ec6014440f4ec3859e391a73ac62f0c5a31223e6c2611f7e1f3476182811ce93b0e94782611a364d9c80e80171f7e15fc1408ec29d8f44a41b189489d8739446c78ec1a056068c7294d8f860619344a487070e0209344688c4e8f9b098480e801700263efc68d8ec1068a068c73a8d8f2a1e1f344098e1d0f2a01444854ec184c2407400b80131f7e346c1408e751bd6391c2bc87cd1ec64e5407c8f949d7b0dcc33d94009d6346e44d04ea3896e53d2740c25320d9394674081a703463942740ce47034a409273acfc9034638ba727ce4f034e06947224e4f9c9e408a640cc810811399622093208a9f03ec01587950f3e01c4004854e9b2b01cc2bf83d68e331c646ca4d87a97242bc15f447d8ac211f2001c5790005343e2ba90b8981f00c49be4525a5ea1492181c73f060504f60a8813c978b08346fc90ec9503433473a43bd80260ef253ac34520e9140628080cf1b0d1ece9c38e108527216c881886706ea1eec149814b250d1df633795788e57086c962460386e61d3c33d872a8c0333ac25b8a75155a2d7c54040dd81ba46e222fc45f0d4d07564ae92f681bb576c22880dd1a1e059c3be82850ee618dc30090a304320ddc0658d0a81bb1dcc31b860121464d543be85c301ba0a1c5e2823081bb1dcc31b844d0b8648a460793550c02180caaa90a30d8e343c189877d04320ddc06e865b03aa0f44744801b0d620d6c10c83d100d205cc09c817d21de0d14605821701561c5c60281ab0f661f8c9c382f281bb113406e8d0e92df17244b74c6998d22a641a98a1889b74cfc9af84da9c1719c42e286c297f700cc1d488130f5a2fec60c4d9d80660bec0d18bfb801a04ea4a1ce0b1d8e2fec6ce894327c63992705ceb11b3a2fee7408ec90aea3a8c5fd8e0a9d5f03e42b78eae9d73002488643f1a13e0fc2759d5a1229a4df2757c14122193a8e14193871cc9250e4a182831d45250e7408eb11d8e3b2430f89431d7215bc1d4939b101a176c8698eb30be20a0475786f707f23b0a4a1cec91d623b1c7408625085e15bc1418e0b1d4603f49e4939b087a4ad440485db0816003404888351d6613444a18ebc9d630f349c38e6507963ac47408ec105063ae476486230aea382c75180fd27924e6c21e92b51012151c2058009211613441db84951d790b1e1638dc69edb05142c34f6b9ed63db27ccc57501893dae7cb82cb1ef127ee4fd89929deb00c47cc44b189624034397918a9c7b3dac674c2c505ba371a522c13f0bfd261652290cb1309321e6fc89f9209a12dc58e4bd5811e469a5dbc2c5199524ae5db8ce900a215ac06248f5990e35ea2a4c5490a8a2f5235bc27305321cfc623822d11dd14e62b3824384863f7a02dc05b0a7109262b5914e836f083c042807d02ce06dc49541bf82ee23d41e480ed041e05d40a98085118e054435b86c3281234044718249037e09ec29b48f591ea03b435b86c302ee4d8c6fc820f02ea02144638c0b192209ccab348f581da1adc0bb91b71bf2083c0ba808502a2502461b81208d6f083c47a86bb02ea07dc35b86bb0b8a3bd40fe48f591c23f3c1078d01051a021447a817502a203b48d88c4501da37e460589032ace258a47acdf9010a01f447a820f1a0203b47ac832d02ce07fc1be95671c7a17ac15e4fcf98ba1aeca0b4f59841e230205ed2cd02a6083c05e88309a5b34b47ac4e8f9bb60b546e04909825a353c74747818f0254ea181c72f060624227bbc0ab051112b680384ac9eaf07d40ba4f01a5ee0c82420d56b1639129e42081e12782129a06cc57101b1371e6e393871e0138c630f95ce9b8f371c1418e309b8f42446e38fcf04aa3d5c68d8fd91eee00dc84c95ce9f9f346c7ec91f11fb615a401b83a9101642147bb80630c3e4dd47e750998c3e3f6a848cfdb1eee415607c85752869413e07c95189fc3095c7f09216a03b09848d84f998c3e15ac85f8547273531a61ac8355141521f6397877320611166634887d08b13a8e01d80371c153206203844124f12eae5d595051d452446a2c943f294910761ea841d07ad140e12a828883a3140c0e8442d885a1f42281c0cf0a2e24442428503190249e47a3c44108113206067921e88e31c6c2388c80827b04f49ed41cf8e5e073a36bc6d704fd3cde38387010b223cda7a1c75b0d4d31c6aaa8c709bf746cc5d9c2611bf5215642a83a8806b00d45d990548877111430283b9079e) (ReplayFast.packedGroup 6 0xa0c6504be7985a0f346c041af8a42147c02983b3211620240d74bdb878e36025eac5210a3e568a3e6d0fb0e121f320a0c575028253a23d9c3c7016a1ecc0e280f9270e3c14a8a8f12838b4e1c6d1418b831607125dbd1e325992ece009801b22012eb63de94c319892e8e1079169126d2e76104955c8f33020c03d87988b7f16fc89c4b79926a2402261cf071e16130c78749479856251c4a182d31b8d251e16a8946917303e445c4b6183020cd24bbc60507ca11149684035806a25da0e6c03503990ac601a82b0968300d473a4975806a25d202dc03500b506de01a81b6921300d44844935806a24d2065c035019512b601a84ac85cf00d41734b3f806a43a2269c03509a52c8601a8d0c962700d480444e1806a1382050c0350141297601a8c8a825b00d409645dd806a17722cfc0350b3d04be01a812e94af00d45b049f1806a31fa4f5c03517d525ce01a8c4892cf00d45a04223806a088a35cc0350d7124ae01a89f0921700d45ce46b1806a1ac2309c0350c25191e01a86468b6700d42d94591806a164241dc035107514b601a852c8a5300d42944509806a1422265c0350995131601a84c485f300d417c425d806a0972092c0350249093601a824c83ff00d40ff48f5854a10dc9cb4519a61611b4a7544f1806a13c428c89228d3300d414c8698911700d477b488580a60312420c035019609fa3b6c3270d0a1db48ae821b1a02121c3604839859e222a1dac73707691f3601a8c4f0e0643ea3e1c14525a51e6e01a80cb18fd1e6601a820f12cd1e4610d88d48f1f42ec481400f82aa003a0f5c4eb03d51e26022944a8e8f005c1598d048e871df433786d90daa11fa39ec2710a1d1cd613893ae8e1f079486046d785ea2052319cb5f14ad16be06e833088df06945fd445584a63cac118437d995642bc8c2437b86fa366422a837b08de0f3a1bdc37b1c060a0c319437b88aa3aac7568e730c3e0df46cc837b0c66095402183c91d4a162c75485752266202c84285af26c21b1634d89428c67396c73984551d560df46cc8ead0c3e27ac1e48ea488df018c739437b9cd63ab42ba8e7308aa3aac30f837b1cb61f0c9d8437b88aa3aac7398e6b0b1a3ab430f897306f5115622a8e5b007a4ec43e38811074a3ab222ac37d1a3636621becead1ce60df477a8eaa86fb39cc75685752216204c3cf837d1c0603e43f0800929d10df675685752216204c3ca8031270e396c1be937d1cd50df612b8fbe86f70a0c701437984ae45ba1bbc58b10e9098e16c82c505b6395a12fc07b02e107de152926283d309e413b8d3283bf0dd481f41cb8396143a036c3cd00d9072e13882790b29070671e8f6a82170a8c06a8104806b070401a92f517e500d601a81cb038224ac0ef81c103d233b45ea81c10216333c0f48ced2726332c1648c3083d300dc0e0810b199e00d42b781cb218a29220efc037006a070441c8c5e821700d42d481df021607047e141df8382072c495803483834bd401a85a903821d1c39a8633011e0df41bb94f8838300d40e5856f0382306ca088bda8383072c01a8ba31c61042e12f95b326c900d601a81c102164bd460a80371af623d43c480350382042c1bc8d2b06ee143c01a81c1021635ec2ba837d06f24d7c6a492f5182a025c0cd8c1882174bd408581e903ee31bc0ef938b1a120dec67a41f783d2042c1448c3d03be34241bd8cf527260b8c69841e986fa0de49af810b06f20df41bb840308a207a40e886a9069e0d5458989c9159907a61bc8377243e143a0e0c03519c6070497a81e9251e0a220f4ccd50382333c9c58bb6838307040ef8f77167d07066188cd505b6333a01ac455006a0704237857f03be0a1c08581e9176647c41f941e983be07dc0f4837d06ee559c131817088df2cfc055837906fa4d7c20183cd26cd0dee0e5837b06fa0ddc17b89bd176629cc8798992838300d4618845503824e4c67682eb05c6317c0ef8cce8383332c0e082d318bd07066658c3103be0b246674035850211547e1828125ea00d4271837906fa55b201ac46f25ea4e2c01a8bf717ce0b54610410b8116042a01ac03708de0de41be83770af600d40e0836d0dd24d7c9c38c9927de31e201ac73d06f21d1c39a874306fa0ddc3878c8d033600d49af8d4488df4e2c0e582330e860ddc9c38c6508de1aec818826526862eb2237c1cb06f60df41bb8c6b05ee11bc52e8a731bf20a7c4c9446f839608cc1bd837d06ee099c04585cf13791156140938719250d066fc8840861737e44e241df83ee07a49478d1b02e5076e2cd830a839b14b4362411986b202da089ce2901f63e8a059d361002e44a2058c9151e6900561408d1b002a4a3c6f58b2104c23efc00a8d1b1bd636f45ed81db0226407400b928f0afe02c41678dc48163363c8948949039a09c41a08eb50e26552a00ac1db02264074014928f016604640ef8015016203e4237401585021aec130901d002a4a3c2bf84550f1e1b5c837478f8d7609849478d1b26ce15fc80e801508aa0ac443e918a8daf144441e4455a8be23e49419031224e0cdca1d86d683bf04640ed8113203a00a400b84550f1e3ecc7638f9503be204c3d6879f1b39115608c81db022611523c7c0f9016111562bc8bfa823302cc13081db0226407401480171f7e3874028890b16f21e2c3c885410af21f2c3d58e530472))) (q (q (ReplayFast.packedGroup 6 0x20dc74a85f1108603f47384843aa4a204c3cf8118906f0a042add3871cb1090e2a9855b04852096a4b8c628ccf1acc25c86670cda2362411c459146a11aa40fc037006200f46c4481989ca2a42383d0350de640da380c7010e0e093240bc4490c0a22723e4cc3f22711eee25b95728f332d6c2cc88fc8f0b210c4cf40578432055402b476ba34615f43b28f0c857708649a2876b0f0a0d6c15d4785843243d43b480dd18161e148cb876b1aea456c1cc934526c637e439887990f3633e47b38d29146201bc46783210d462af4536914101aa294448d479b86b61e6a3cccf5705391e163c2876b268a03741ad8219181637e415d82810f311e6e4fd81111c462d7c0ac479992c6251c4fd831702211e1610c90f50e6223dc0ba81510f050aee15d815102e91e0e04288e28ed7055486e476785322762394d09d1ae91bfe129943e8dd709d46994445a70e3ce2221c145088507ee22281fa8da705a43cd462d8c5a1022089c81f02251b4674e80ff1c0917b685787972185077e24d85ed03bd1ab6865954e8d4319c433ec2712acd19c61a38a0b069a29fa1a3c353068d198e01082b304fd19561b191cf199919461f38e868c87279c18d89d68c7741dc01893871679189e9c38eec8c0741e4ab94591817e05d20efcf751dda0b4c73f4005800a077a2a2c0050c050a4e00282928a87001475e445f800a117a253c005094d11de00284768a430014375451f800a232a28ec0052955146e002935a83c300140f04519800a1e1228bc0050f7513be002889089db001443744bb800a21aa25cc7090e060932256cd2723de10621cec889073a33fc368449b807a2dba0e4c1450a2e0724798879921dd11ae51f8a75169a3952232c9651a09118e8c286508887357c1078173038e07bc3cc43e19cee0bac77143df8db24b821eec63b11290efe9188a7a87670a5c48543b1911e0bfc4b142f18f6a228a0d7ce490c3e392a0c2c005029e0dcc42f885b107e1e145a7867c824715f42c88566800b0ecc002938719110016002803b0a3e146c178405d84324d2a002c1af0246121402e844f000a31045eb812317ce110402e4123800a048c02e8c410792048c5d481851895048e091851f0a362d2c9d141858a3e146c0c284ba82470efc5f58123000a0ecc64a83c718e9061628e851f108a212441a880f274e118a091c00502464f8c1d98c7507921ca2091c1af0a3a147c0c2876b179a0ecc5d793a3101220d42328123022a0ec45dc43b385060efa0c2c56f077e00c41d48809106a061414181af0a3a147c3948c8308ca048c08a8c670763473c221905e830b15bc01883a910261f244324005830a00140d783b1076635842428c5087670ec400281af0766198c242805c876730b41df83fb07650ec60c283b1093635b21d8c5210a3e146c2354185877e06141fd83b10767422c40483b31032208c290851d1852150c1ee43b3a7ea35321d8c3bf030a0fec290851d0a3e2f541d983b1001200042a083a9101242341ef83cd178d061631386d30aea2f6a002c5210a3a147c1f0846508c600140c243e18a42147c41b8783102e203c1d883b30a821a820c2c00b0a8a06141d943bf8ce2147428d852107c213e420383e5077e2f9c24543bf877e10340d743e189da2dc21dfc3e108820f8427781af090a195422790af0a42147428d8b1b16e24cfc3da8b350c8612b428d852107c213bc0d784850caa113c28e8b71267e2cd43da90af16360efc29b89230a31041e083872f0971195632a8671889e0f8232ac51d0a3e146c5b683e516f9190e0d785210a3619c4339851996ea2d7c5bb44ef87f20f82276c44107c1110e0d785210a3a147c28d8487090a4cfc8578b7d08862daa1f0c1af07c22f4402e43e1835e13b4331848107c200dc28e851b0ece0694277885719cd13b61f095a70f06203c89986d289731cb428c43e1981a148428f851b07c22ffc235cbdb097615045e9884487c3303428f851b0976212c4248795101e4e8c5f483e11eca305a1f0c3e117c606bc1e59281174a303c5f741238c86048c23543e18a3e146c606803b07c2305c2b78b4b07510f8660686ff079a0f1c5d283e117fd126e32a93d685e30bc425d43e18a3e146cacd8bd4835f20945f984ed104a1ab40d78d790506323c01e83e117f506be276849b035e0a0c64441af835e00f442a8d7089371ab40d7849b17ba0a0c64d803d09720f346be449b835e15e424d44ed835e15e44128bdf183a304424dc49b09d92fce5f980310d5a06bc5fb83e110aa2fee1fd8d4690ab15e442a4bf3835e2fcc6b84bf7835e15e45ef8c1d1822215642a84ec975300c401d8ba897e7147c28d8b4b2a1d2f6e290851f0a3612ec42288492116203c5ed43e187c256aa412c6ad17be06bc1ff83f9183a300cad58825211a1e0c40490b517c656e460446ad97e606bc369857317be1bfc5fb8729007a0ea4404908d2b560ff43564bf797be0a0c37f4bf3835e1b4c5ef86ff0ece13b442b880f27462fae141872897bf2f7c0d786d30c4e15cc01b83a9101e212428f851b09752f9e2368b6c97bf148428e851b089e1104a6a8b7097b71a841d944b98a3e146c25c46559f7a30b225cc4b925f106be6c28cef035e19545ed83c917bd2f6e32a81af1dea2f6a0d7cd3d035e2f7c5f3908b10122fac8998c2297cf2f9c32a4beba70e) (ReplayFast.packedGroup 6 0xe761548a17069221541cd8abd086e0a948f98803100220b40008441157a0a941ce8aa087370aa450b852b089a268c06e8a9710e22a241a48511024e47cc2b288031b221e9436c847515424a4c055839a90e31b6c1b18cac90df064c896463788a21d9463886370cd62cca21dc44d0876268a23ac4ff12ed0aa69738a97055221bc0e88ac108ea479427184e5019e32cc55942a985524b9c2e3cdf92ac511d62e38a96855321bc154845100010aa623a844d13463f4454b81d104e20aa4093486f885e2c52435c45b1571049e1bf844d13463f4422d8ab90ec208242288b150c6a4a4450b8271001e2b045288a8906263bf40f586cf0302196c09345c786aa2b022b2c56503a20d4c50b45658eca2ae422689a323ca10ee21990a5154103ce22689a3110e0d5c8f29163086603cc55085c708762aaa1d6cab9089a268c1d68ac106ae47942198aa120d607bcac88564875b11344d184ff0db21c4c4bb8345075a2a8242bcd5d10ad2196227800090af2af450b8a9715822ae4acc88559bf2268a2dac331043616d2425cfbf0c690b6616f82d906f511ae2b7846a908b257c21b85e29087449488c4689a2e61a2443645e3948e178a41bc8370636514241bcac3062e2b9a2f1cb17062e2d922efc5df0bc614223f3cf851b6a3dec2ed9424827b250409e8e931ddd1f7612885110ef91ee60fa8c068f1329dc53e87b114e11e0e6fc95668eab19b448246c78b7632a21f8c3f119b908767068ee1043a44ca31ec13d1d7d119e31e849508cd029e9a380a703fd1a468368d3f287d197670d924c8ab705ac0b28551819623722a6d3871b590cd636782ad069e0cd2011c6cf0f72008a279c3b11a2913b67c78f790d463e4a1f0c3e11e35129e1bd865d05be0b2477942d381d6317211ad1a726c605da000c00105a6324416982350002129c73b42d3846a346c169423585a6000473b803b046a3e947cf8fa10ade24f42c084611efa11ac9d48f4c85a70f5c6dc82d30aa208d47d282d309da3dbc32684f3046a222c7d244f38ed63652276c2d3000239dc16782811f150b4e0008e771b7208d47d28ee326860b4c7a68f6f192219342be86bb04b61dac8b743e189264e6211ac001046a0f82125c24b0fce0cc211ac0011cee3e7c01d82350086346c7d0869b074e0b5c4058f6f210a13b422a87451e9908d66dc854d2a1e3e844098795046a303c7a64235800239dc16b8f6f04ae46c4009823509d900062798fa5000236e449e950f0a9a204c7d08795181e156a279c0011b723e8c49e84f31f424a047a685a180a23e62279c54d000324f47cf86911f4205b47be84f3234e09547a693d310e21f2c36380010b420bd417b90611edd1b1e7cf893d02da3df427991a704aa3d343488fa127a621dc40883a51f4513ce49e816d1efa1a447d08fa5059613ca348cd1b1279129e7718139094e24e22d8c58116b9154612b85508ab714c47a644f389e63dba2a8d3431e9915362d483d689e73df42b784ed1cee0a0c71280370752202c8428a491e9a09543d7827118e513b61718f7c894f3b8c09c88cd05a63dbc250c655129111aead092ab074d10ae49a88dc832701f4042819287672f140848a4285b74494ab942d585ba0b6c4a14119997a437c7fe8037074a204c406879f21a60a047bf8fe305aa343c1d985f11fda3fe41fc8fef01fa046216acf7f05aa374c3119517079a3fba1d9c037074a203486985f105021bdc7f142d5997a0a0c65e8ffd1c6e00ac16a8ffb00de3dfc7c483b31fd60f1ca8c8fef1eb6188c21e8257081613443d443b380a601bc7c494e885ab3ff477a8f7e834f3de40d38f80858f0adc6b780f91c5a0b5470842b79d1e368a0dac1b5037207fa153c03d11bd041e27981068313055c93441878eb61d545ca413d85c20b1a09bc189190e1a42080d0170de2404a003c60711ee1e0c2e780dd001e19dc2e185bb000e0adc4ac40078b9e0f343038c330d8e005c007816f0b76008408080dd11ee05b462d867710fa04dc099800707660db209bc017026e04f40c9836c8203173c06e800f02de181c47b816d18b60c4c33b828b0c2a12841e588e3079a170c2dd81150d8e30cc230874d04e20a2413a80ab0ace11ac15b8101120e05f40c3842b0802143c271837b0076201c40987ad0fba04ec94b82a6856f0adc198410188c204048378297188511ae303800f079a30cc77e85c308c205b44a4846a894300fc0218288801f466c31785cf001e129c7af84a120e1129e30388f7051a0a745908c5c801f466c397921b0b36003c1398275010a181c98785511951003e303930f001e466c39792310eca1dcc2e7817704e231cc09487891a7d1286836828d07a1039607283b791ba31721cfc357073d00467388ea10aea128470080370752202c406908521a6004474f861f27f500461db8e99079a0f1c6cb80111d2d128e30f8ca70a8e16c21dbcea1076e188c73843b7876e3804250c2830ab50ede1db8d9701f620dc74f8037015610bc9c38e5909423a5c750843d2a32102c73484d104ae1ea2250cea1076e365c02980fb29d10ede41b8e9f006e02ac2178c391d4215d473880fd27924f7c21f843d256a2024409880d0a8e15342eb85d908160024049908b0f3e434c1e584d1016e17c474b8e9b040e1d4c1db84a109da128c24a84a6906f549440690d31d42)) (q (ReplayFast.packedGroup 6 0x18bc0ef8015203a44ac7df887d0496004c0148123291a43bc744850f08162e9c21e8e3f028237820efc6370c0e19dc2dd89730c5e001c4a48c5b0b9e0a24ae482750d8e21f4125930f11ba44c448380cd11c5048e15e85bf051216fc37486150afa1aec25883af024617540ef41238e1a1d94381852d0c5a048a1d7c57d0d761c3425885bf090a18047ba8eed1f4e3eac1d78b731f3518062df816d0dd2185440f8fdc8b7f1ba430a80151bf617c444082c3902235dc1d142bd8d7625248d18b411aea0af4ad98dfb1aee0a0480e801307a20b0c35783c48587005400085cf0c2a102c851881710fa3f84064873d13ba10f215ec6bb0b9e2d044a484031a0e51f493c90a3102e21f470781f883271b7437085be8117021403e88c7120205d202bc9c119b60a8c7ae403385060b0c68d8057011e47c460595db00fa154c2ab824f1c7205b40458fb11f5a38ac7a99133271e2024409861d21161eb4000803307923e5c7ce835b0f0e124c22784548117022c68d8057011e302c03e91f11c7205b42ab95db00c60f3c140912323161cbc97b82bd032609c44ba844117850af615e8ea708ab18040634057811e015a1c8c35b2a51015e8f88219063e07c402b8557072204a48e242bf814e100a019c9430066068c09d8839022a0afc6e3437784e61baa161d3871e8a346c9c38f45058605b480282831ca600dc821845520760f248208377205d11569c38f451f66410c04582831ca600dc6fb80fd2b9e3ac412a8f6885870b0c9c38d1b1e890b0e161808f0ac90b0e4a1803b270e3d1400a904320820e9c404908b0f96115431e8dc71f663da403e93871e8a010c031902f17960da481e82f5058518f69c3863d1e8911569c38f45008611546e3863d90720a0481545658aca147e36180c68a0f0c5c18a89ff1816277a26cc455002642a2170c70f1a95056e0ad8fca81cf0ee40739204843f3afc31e9428824f251c09382e1043d0b5616a8e84899f239425c4395819e136219dc17902ea01f4215417b88da56f207ac615085e03d40bd812125920cec557843713390cee30a842f01ea05ec0908b15099e284c19d85110fba141c1b3876908023ad438a80c71dce1b2436a8a850ce60d340f28d4b1cca079c53483950bfa147c18f8a76867710bc58a80f502f6133c5098c050c2a048455d8751162a05ec50992c915760cec66b86fd080602ac4a98c0b12a91bf636683d907ce484442688a710a9133e30a842f01ea05ec0908b15086e25f427384cf134a1b3437e840307b20f9c908884d114e0d6442ad14310aa031a37ecb1512fa139c26789a502f630143ae80ab06b2254c32f8c0b018d133e2888c2f06ce3ad4aab89950ce60d345ae8f1c81eb10bc58a8615099e25f44cb86fd0ebe491461787dd0242267c05580c725920c6c07a899c899f10bc58a8437099e0f64a9e84011526284c27c82a510ae2aba267c437085e2c5430a958102422a4c509875f04120a949648aaf0306215c0fb8abb0a2230bc3ee8fbb0156031c1c592950ffe200c09c889b0ff2122c248845d0cb619ac33984cf0e3207942d483ce83ef07dc435d4552421215e2018401015614444438aba8dfb10bc58a861510ae56041ec899712fa08144d286150242267c1f284eb0dfa267242bc42f2a7a215c09046fd932e25f44d28d110d9a4844429884d100a229c8fe86230df9215e4cb8b1512fa100c21484010156559c28884f9134a221c4ce48558ede0cb40fe4741888200022c8c1450e8108a686d82790acd071e0a2820f0b2106de067851304521d541078145038e07bc0db8d1e8453051428982288eab0514a57402f90d200ba080c10120311d1e2b180c68db712dc99291711d4506260c681888d130ba47374687907231b2293c527167d06ee0dd8fc705d2371a0ddc2cf194503260a2820f02e62e8c06481ba86130c2490d430f8d120c3a340c89309dd1956520831506362cb21f4c3e91f5115968018bf50231157619790f0807b00c401e8d9e8a731d8c3aa40f38aae03ca294c08f1a3107ee30281fa821710dc08543b58e5a0ed20afc15f1e75097e0a9825e839b1a040e642d585aa2eaa154c553055111f6343847c830f1d7c0c344b18caa32fa23bc0210e8d0de62bf8378854307bc15043bd803a0ef2121c323048511d60ab84b088a714a461d443b8ade29aa1ddc61b08ed0eb6839826e873b0dfc54042e7864614e20fece0b03f90aa62ae83ba8543078c173421f85960b8c72b41279286371c164894681e715843268c6080d308640348178818f031c55c922f01e62af454b8127054229b4ab180c7043e2ae2093c0c71572219421780c71572493c07980c71572491442b40f390d6031e1548a17018e2b041ce8a8901e62af481c885481e703cc1548a17073a2a240638ac10ee610ec3d840f3818e2b041ce8a890552285c1a88a9710ae049c154852b018e294456080f3142d0e76154852b018e29445608a1704e20e7454b8857089a268c7e880f381e60eb4559439d855214ac0638a5104e229b46fc89a31086037455e40c7873a09c4063439b86a64792063c45307360e7406389870a562af473d89a306c60aa450b8a6d224a000488c84e31b22481c99f871521360fec242813688a7031c4d1839d0db60e6c55e827114da449488c84e32a81031e0638452873b2a241ce95db152d) (q (ReplayFast.packedGroup 6 0x14341fb80a304b90ac620385e510824cfc6404259918637e4017816d0afa1aec0038b7f27b2051c09f81450cb616a41589197065210f412c8b5704e617fc1e38fd68563051c09f81450afa1aec0038b7f0cb616a4335894f04b20ca43e6925e84b337e421e956713f22c741918bc529ba1a9209bc0070d7615f402a886900e60b840428c8512e904be00f8ee7205a431c190862b04061e9a077cf43184e4e92003c6bb000e1284091400781ba173c35d833102aa15f42dd80ef1682468c41e86af18b204bc09b8bb7000e096209bc6bb0b9e15f406e833102aa149c0778b41107a31641b6827103f104be0b6813f028e0f4429e869081df1aec33584510ed500be01786bb01670a04091402fa51e09849b1921d22621aec09783310fb608040aa8bb70b6a4d8400b857d16ba00546fc83130b521f345bf8d95056252cc02a85d3005e465c8b3842f0b2e02cc3748cdd1a8221ccab381370e9a0b0c22088810be224743158019111a290c077926c825f4a3c1309363243a1aec02e80dd0f8a086415894b300aa465c63b8c9d025d149e35d812284fb100c2ce842104fa342a280d3d9270e2d9a25cc2850196009c0a3804a896733441fd83d0891f27e458e89ef209911fe42289c4887b190c4f389d704d21aaca8e8e3a881f0824102898a87bf17ec8479212856f559c00041a98352373c6ec827f0aea362c01b8db51c6a188c95a843d27be02442058df283532ef432d827f1b1600dc08c81a909c60fe46ec8dcd012e176c1e3913321b24f7c6e5880910261d4484688350f3e4ef41f1840f0d9a121c24080111ba20bec24a894b226e190434041a99bb209fc0d4840684ff0a0c0e241a99b1615d42be83f92792202441a81a90b364584325864d1ba237049d684c1190106a62ba8d8b07f237549e48809211636c40d48c19001a0f1c08c8dcb1796374424281bd002106a66c581a91b920a043d941db8aaa12e40ed825b056e485c00d827e856f4f74aab81db04b60d9c2ab855512660cc418389eb048a166c1ef84b3056d0f7e1e382c7850a102215bc49108fe0f7c46e41db8b9212e42ab848f10da0adc5f281da856f12e42ab9557091e21b4280857f0ad22fb409e81470256238c142804d00be0adc163910c891f12e42bf8127208a123a280d55706ce12e42e285c90aae14046b482c08a0329ec918872f0e6e47b225cc3632aad125e105849682e30ca40438170882b504c20a435d89720db212fc97d133e13ac4d24083828a083c12f8929010619121a7c36322a5038e04780e28453023c3e141fd886a429a0adc1451a3d039e399815a81c7051439d402392ca42c45e784830f9d007e0718abf03fa007c1ac8022803f357455b801f018e08a425b8aa901ce038c55f81fd09d60c7c53c8b5f06b2197c543909b15621b349799143085e182c457402381ce357455b801f018e08a410c84b71552038c55f81fd09d637e44d0820b146204e40119155150e426c558422981ce038c55f8d5d156e07f400f80c7043208a4189865f0e464afc54342299aba2adc0718abf03fa007ca5880c681cf07f40718abf152a0d5c6ae8ab709d6007c0638df9045212dc5548157069e479421780e702410d3e00f80c71aba2adc25b8aa9152a07f40718abf1bf2559c1a7831b03d50d3e2179577024108a60fe80e3157e2a546ae8ab709d6007ca2d80c683fb285400f80c701c62afc6ae8ab725ce2a5432f831b02864fac554865d1561007e0718abf1aba2adc00f8a9503fa28542898501019e084c1b2835d20ba41645588b59150e149c2728a79069e3f120fec01f152a038c55f8d5d156e07f43d88405150d07f60718abf06b235746fc8121085e007c54a92c91562038c55f8ab70336182c3fa832d003e2a542178df91aba04843b780e31c1607f42b083e70452497200fc0e3157e37e46ae8ab706fe007c2178121162a4b2450a8ab106ae182c3fa880324c6559c138925c8c171edc3fc8b812582484200fcd5d156e038c55f860b142a033c1aa801f23c2139427b8ab0803f033c2898313003d182e1bf80e3157e357455b8df909d60d5c8f2956704e21ec454340e581d20392303c60b188a183c29b440586b634e20dfc145037d038e3ee95db0a2237e454a81d1142a0d4c6ae8ab701c62144401882d0f6e218c3ff889b018e268410584050c0e04e40a3836327fe2a1c55881810db206ac0559107185e487c7a388c7085e0f6454f94731a7612dc1d5893b1551101654a8d5d156e37e40e88a1506a6038c428880310c61ffc44d80c70c0e1014ab384910cb61c24381867311ca089c554827514ad181e6fc81d1142a031c6ae8ab70e2a4a0c32d82271552055c92690ad1562048430344059aba2adc0e88a1506a6038c42888030f6e031c20284910916196c2368c9f1551038e189831b062a031c0718a78880b218c50a8ab1080a10bca238607840a139c9d94405868a2854558860707b2491455b8b810a221012303cab1142a180455f8345248a0d8c55b8a8709ce3ee48f9460190d6498a0d7cdef01f206ba2dfc4e3068a4792296c67f0cb10ebe009801b048a23ba125c24b13090af62fd875d2605092e3568cae83bf415c56b829f13a1050672e925882470374228895d024618dc2e781f91dfa252481841239dfa18dc4a482710c0e316c33b85cf0c2a16ec00389730ee6) (ReplayFast.packedGroup 6 0xaa2112c12d1c8a029c16c8f1f06f60b8c8148f9327523d84813803b074a203486988130f3e202484687cb2022101c04b93bd27c242549e184e307c6188415186cd0df64f44a5088ae825b029c16c82831e3d029e053812d204e37a41418e45037741547c941679bd203e408d857507f228dc808412d825a029ca3a412d82ea0c4c8d38380814f023c02083131bf2409c0ba91a72052029c81187150de24d141188f9328f612a208dd027023633c47c9411ba02a15d46f48c571f2501861bd806105d63c7a030c11b1fca11842ab83c906f6018480d865b05ae3f1c09a89152731046e08d837b05be3c7a08dc37b00c2406c1bd82d71f8e04d432b83130cb600ec80f8bbb07c1029e22682e306f5018608d82251bd201840ae9027203e0f24899900b101220d4233406182ba08946f482e31fca11842a990b5101220d466384930086046c32d80ab0376059c0b7901f08ce402c2018061078a029c01384230259089608d82e31fca42d440488130f2a1eb4016865b027606ec26c8f61044a01443bc8071015a0572226c175050639142438f93204e44cc409879517f237a40b6808f07032eec28f42a9902a406a10fc28302eb4e1c78f415d85063912080c20f028a235c0ba40b380821b4a023c0472039026e10f809b01660a2204dc28301364e1c799409b81360ff414181010bb618542f74101a70e3c9a04dc2831e5e0aa4271821f0c6a18541c0809b000e04049c380cd203a52f47ee8f3281370aa4913809b1096057204dc21f18260e0415484e30c6a489c286844d0cb615f40009555254a003c3898785019e2f1412f848b0c96390c46884c51fa212dc04d43818552138c10f86350506149c60985950002555420092a5001e1c4c9af80cf090a403c67d933f07021e022cac52705520a0c0aec21f02b9149e154828309c6087c31a8615000e05b408093871e66369c0188fdc86731bdc7ee42a981660a2410fc0b30c6a0a142ca852708064d7c19c8efd043d04061548100816702cc31a45958c6a149c77e800e8ad3265c8f2899e8167172c059853d9a360fca293c527000e173c9b183f28a4f0a24003857d0b9610242588487088d14362d486348a03018c00044d984a61362253ccc523b60b9605785e9229d0b3e8fa90a684c7129c131801105ca0b3c77844df9f3604347a8401d8042007447644c191a609dc9c844b987fe481a1bbc01d00f6311c3c7423b845a08bc11d83768887138c0678442894306040f04475a0fe424a188c1ff036a42dc188443d86da143c1bd442d86c6340a1c2c92f06aa0e121fbd1332216362a1f8c6bd0d6a177c2cf43ed898254e450884e714310b86509882f15250b0e3318d6685633c94a348ed485531bd4383427d8c3e007a12ccdf1194a3782100c14712c907d60038efc83df349c415911883bf143c13882948397385c70c861f1c1905f60ef8acd1392077c59841518196009a09bc24d0b3a137a075c59b0532076c265409f8052407462a409b8cf21a92017c6750a1e19241a14007813e1aec003857d01d652a4194809b026e00bc2898734805f04dc35d80070afa03aca5482650136121c89891a3090220f44a4832916fe00bc4ec851306da1b7c28083c704f904de35d80070afa03aca5482650136121c898894906521ce45bf802f068604dc97489d9147e0324287413781d61ce435d80070afa52a4132809b090e44c44a48343026e0ca42718b7f005e37e4189865b11c213e42878961147e0a24ae480cd07fe24dc807820113ae279c5bd86230c9d04dea5180eb813e35741f6409f8a22026e04d912f013e026c0f181ed03de44c45d993b5079a04dc200409f8afa1aec33a923d01d6027c04d800716fe00bc6fc83130cb6576c0a892832b9205f4a5391d50916033420083c7079a1c6c90e8937275635041009153091e0fdc9bb417d800e1aec2be927922c203341fd8d830b82009c03e807282a30a14075c0eb12de1794203409f813e079c04d857d225e04be22082e0813f15f404d809f002e0214ac8934b22620fc422082a8813f026c2be86bb000e2dfc097809f276a1f342e98869232e44748b3931709164eac837409f8afa07b40fa815102ae231c04f842d0c1a0fc2097c09b0afa03ac13285c1276a4d2c898815107e103ae003802f0f9a0a2204dc57d0d76001c5bf816d02ca05ac09780eb0a16097446e809b1e8d04be0a3813f02d612142be86bb000e2dfc12c88c3025e05f43e68055232e11d488e894f190d05f609788c304b204fc0b5816502da1214017817d08120a241e382b10fe612e20bec329028e04fc0b58165090a001c35d85b3004e05f41e390330fe6321a0bec13f028e37e40b2816b0b66009c0a280ab000e0ca42e0816d027215f435d8b7f005e0c4c1e883c10d62321c0be827512060a1449181cb201e275c1348187252904be4618147027e05140b5816502da04e40038df90d760c4c2be812f07a201cc0008329294e275c4f38269014e1024a8e802701561ac40be9294825f230c12c8147027e05140b5816502da12142be86bb000e2dfc6fc85a9085e0f1c81982c3015616cc7eb83f701a217fc2ca83ed0cd625bc09743ed800e1aec8cb897306521dda161c007078e051c09f816b02da12142be86bb16fe101c1fb82c307da3f5c0f78729124d0fde01786bb0baa20f4374863a8587))))) (q (q (q (ReplayFast.packedGroup 6 0x892234c2a90b9e56ec84d822483bb0fb46ae82a9017612dc12c81dd146243f4102c07d164107761f68d5d055202ec25b825902ae10443278231068a214440187b70662023c3e1934b05b20db409c8147027e4ffc11287e5127502ee1188d5d055208341f6875b032a228443384110c9e14d405d8119085e16a465d8330832b104432783ed068a20140ca82312a46214410282a9042a0b620cac7f70fda104432783ed068a48bc154875906ca0d6c32c82d90a1a474c9728b611ffe081c0ee814b04b21c8411280dd08da12bc1d583c1077211a42e791b509c6065446e848a8cbb051c522465986b60ab4286464f862e0fb21d2c2090749192e0be860f0b2e2d7c2db46499cfa1b1473c4633946629643198a3a856f37e415b45699bf215a2207cdf9081d05f66fc817c891f37e424741df9bf2077a23fcdf908fd097e6fc825e80af37e402b40f59bf203d2321cdf90c8519166fc89c0876737e41d946419bf21a8231ecdf90f3518ee6fc867c813337e404c46379bf21e12318cdf91d6118be6fc89fa849737e412544a99bf212a2316cdf91e0114ee6fc853a82b337e40ac441b9bf2106a310cdf913ad186e6fc8b988c1f37e4354460d9bf2388a21ccdf9087118266fc8924810337e404042959bf20a522f8cdf91ea917be6fc8e828bcb37e468845d39bf238822e7cdf916f509a66fc8268822337e408845cd9bf23012090cdf90241172e6fc8918821337e408443219bf20c822dbcdf9137916766fc89f88b2f37e458e45959bf2279a2c9cdf9135116266fc899a8ae337e44c845499bf2264a2a3cdf912f914c66fc89968a4f37e44e8451f9bf226ea28bcdf913a514366fc89d48a0f37e44e644fd9bf22652278cdf9136113b66fc897e89a337e44d344cd9bf226e2262cdf9135512966fc89b2894337e44e5449d9bf22662234cdf913d1119e6fc89ac889b37e44cf443f9bf226ba21dcdf9136d108e6fc89a4882337e44e343ed9bf2280a1f0cdf913050efe6fc8980877737e44c643a59bf226221cacdf913fd0dc66fc89c285ef37e450042e39bf226d216ccdf9131d0aa66fc89fc84b337e44f942319bf2278a112cdf913ed087e6fc899c834f13f41ca41a187da2ad45088aae82770dc42504135807604ec3d5880f27ae0e947d7410f80223e0c0d3803b16a24f5a07bc2350e8d02de2b1851e812701849f18f208007024c6c68deb22662034869800300b201842518db680071a4c9c38da500b201846f2869b1bda16046db80931b1a37ac899880b210a016405b880d21a600dc03080030c3e17c49f086e91bbe0fe4a6d40b7816e37ac9c38da500b201848738db71b66163486840b79b92024c6c6803700b201846f286a3074e202c84285b71b6e0164030861f1bd50256249906481274e1c1418da480b33a3404982611b92095c6d980031bca025402c8ded090a0f1c6f18ddd103a0bd417b90611b85016600182831b1a379404982611b92095c6d982cb1b860f1c6ee8deb2266164c02c880921161f2c5e582390dae378a04ac09304c205da049d1b306f6000c1e380931bda0b5c0588dc28127001c11a4003a70e369404980031b860254003928f1bda0b5c1bd40958126025400193871b4a372405b80f712ba304c2e583be81ef4e1c6d28003012a024c6e4801f016f095c2e785d122e64d142f140a78a8e25e2001c003012b37846db86231bd5000e9c38da500060254049928f1b920a0c2e7857f0a624a3c024810f13ba141c4e181e910da15847ef40939bd601849c38da5012600dc1418d8c812b4e1c6d28003009237848d891a71bd601846f682831b1a549401b880d0876434c2a388b1192e379c34e80a71b6d000e00180611bd63fc4049cde1074a2034869861d12f2151c6538db680074e1c6d2857f1bc237ac7f880030c9a36dc31193df07a217542cc856680073fc410f80f707fa3fc46f6837b1bd6378485a80f707b2204c3cf821f09c64e1c6d2857f178236346db89dd0c464acc05b93df012a024c0d085d50bb2089428b8853112e000c6f1865709a2525c09a86090b3255fa112cdeb1bda0dec6f090b5101a434c10f8ff1101203dc6db86230be21bbc9ef85d90bae17546c689dd256602541ec883509c64e1c6d2857f1782052c09a8de3198e42ac25284cd109e13ba09ac657026a525c600939881ef37ac6f080f71bbd087e9c38da50506102207bc8bd1b6d002e899880b210a002c6e48de50d4616dc30f8db6801716a42b58177018a002c004943501ee03ec01b91331dea202c8428f791f1e13b42a488752b3a151c2c4861b1f1e334c899880f1092220c409879f101220d401b926b21b2087c25f90d70776216c498421f827256a42e6848508d23e320ddc31b018d05d628884510c6246e42dd895d09e1059e0cf849c82bb15c42b58f20825b46f4930411b8ad600ac75940a780c23bd46f6861f09c600dc2b580ab27be4f847ee85471bbe0fe412c89dd10f210fc64b82070d36520a030c175014e3f9408d812d2b660182096cde9204e06ec096406182da0184814412d843e3912053c0a705b23c7c0ae9027025a02ac112840702ce3e4a112d027014e0dec01d83a5102604b46f4879f02360fe481188b91f2504b6053837b05c640a416c8f1f0b020b247e390270626046c02193a9025a391411283f9015217947278d330822) (ReplayFast.packedGroup 6 0x21a41098079008e4a3c0c54079807212d202dc08100f20a8c00f91b9010201e4151801f0a7a00e404080790546007c04595c902ea01642dd85c3076a024c4b8905104020cfc02d83f2812732fc4378342811700e4ae4950b010201e414f80390546007c609812b151a0e243b884330c6d01e601c93450f06024c02c807900c6116c0f983cd12ba18b490d85f1023101e604f80ab01261e0c0ba80e500b2037403c85e508b605dc31b825f027253dc0d8842f21fe022c42e83211035037601c80c8813f024c3c180390a7a0a22049c09300724d14298409386fe46e43c14081807201640638571012629a404080dd003e10dc9a292e72bb60c4c502860d116a0d64a3784eb10c6187c0334081812629a42b8878301020e22049c0392246116c3c14081886604ac53140678cbe227c4578719228500e601c80810f06007c1b28066810300e402c80c7068a037403c81d106c20854072809f0c6e197c36780810a6206ec106814319ee4fac04984e30312087a040c0dd007201e40e880e506c2027c3678059018e197c10a8637068a082c04081bb028633dc14f93eb0126138c0c48a668103037402c80c703a203941b082150c6e082c9378cf30202348418980cf012613dc40c86da80f32814505829f0a8d00e603c80dd010201e4075863700b2031c01c84b7012614ec045863482571124112403980b204640dd803902562a3422481fa825714c42198388807314c462e817700c64d5c01c838881d7116c03c4081810203ac072807908b60164063874f0cbe16bc18986370b9a13ac36d809329de1a3c97b924d00c604ac0f5842f046104ae2988a91151a10cc97940eb82ea01e2072ca9914de0a7c211409f94fe297c14f84fc8127168c2c4408181ba01e602c878306ce0d6c31e860d063e0164063865f02b2007c3c18399122210e481c83210e4501661f6805918161e0a033ca050546151a02cc1b71816019c1f6809300b201e47078271000e56cc07240798d66001c3d086670cda236414484610d721c04139827507aa1b649394059981601e46b9805880f301e4aeb4059812601e4033828904ea03ac35e901d0afe005c02c94c718b61384269405980ce024c1f6828901d64074009857f002a0aa403c809f181609c413a8081087a016424685752a62204c19387990b7a0fc43ca824f0c2231f403a40eb812609c413983ed0512302c6ab8ba101ca02041c0409398160fb4320828500ce03ac2d8800700f21a4c1bd8061100e024c40690d3094503ae60583ed00f20a1424682830c76398203cc06702da051c09c8c0b06260fb40df845d02560c9c0b581650bfe07fc242848322ba074c35e86b5251e19040528913046a41b4075807907a202ac3a1842f0952171411188d908e6007c20894f705c108d605280270bfe307c1388ff5149d074e1ea8bc91da106fe1f68c0b00ce05b413181bf0c821acc5e4827106ba05720dfc3d518160fb40e982350ec606fa0e9c1d31aae0f5460583ed25d241b4138858501c9098e033816b00ce1ad400386bd064e0594ade83b704c6184413a87390d6224cc150852c876f019c0b683d102ca4a3c35a8007028e302c32e812503fe02942448fd707fe03ae0758e0e84c741b42cc8275210e167c8fd42358d7e355c0e9868308c506fe13880e4832b2a3c152858881d3104400f40e581020db40ae406780ce4ba4074819501ca30920cac27507790396220806781ca0fb41db81bf00ce44e4a048c0b01d20a74138827304ea14e40ca83d5010a23dc4f88169088e0db411a8a3504c5111e07483bd848e14da0cac3c9230a41b403581770d0606521dbc067076e018c1eb43b780ce0f3a1d7c42f26420482074c6c300cf09cc03380e9076d019e033860705390a6e59f829b0c8d019e03381b9a366346c0bb406798161a6413a8933075e0a1414b829904ea09cc2cd85571256383c03394d7024d019e0a381b50372019c48543af87da34e41de863b2b921a64872897120a23f5433f8147075e25921ded1b304e21a641de82d48827226422644118a8e0a9450543ed88a232e20aec3ed003e018430f800302ba3c8488287c710224e8c79043ed8f0609cc00f82830502018430f8e4707023abc0014381803e018430f936312d20e040b68d6918f50ef682285b909190e263c1853b01350b66037801f07124794401880109c61e944168889077a17ec16c891f04be16a4067840708260f521dec8e114190b668f284e3252647bc69342cf803e0b3c2a38a13141a282c3ce91f8859f0b6454c842315460b3c8ff42d985b214c45468a9301ae13ac48d42d9a3fe0e7c4018a9d1cc6113212cc08f04b2001c68d84470c9a15f404d82bb18ba0adc445916f1a81096612c82a90a0202c469a42a98afe118212ccd1b12ad0756a628c868117170c0ea83f3079605a481988fd04f6022a0eac17707960752112c635044a07ec12c8635079631749ab425983ea18d2118c1f507ad08960fd81f502ed07ee0a38605077a04fc0fd4195828e238c01084648177065491780ba832b02ec208864f07da0aa40ca84b704b2108c0eec2190652023c87e419588460ca408c40bb8822193c11883451aba0aa442888030f6e0fb43ad819510ce02ec25b825902ae07740f3820f05b20db4257846908a2426c1128b81015649e420144af8772481449d842f2b76)) (q (ReplayFast.packedGroup 6 0x48e243817680e748f414195db00e6144494195c903a22a6c2388969027e360c24593ab02660d3c007801f018e19c42f08413032a12dc66f4113801e19040ae4073824648f41418511250623e4aab86732b9211c4095800f03a22a6c03983d508824614089803904e20cdc338815c8257001c0bb4123801e48f41418511250623e4aab86732b922a6c24288c500e61104091800722de0f1c46e8f5f183d048e1ea87a9022600e409f89028227074454d93d90bc2431caed8353172d03a600180611dea02ce87b8f62812b31b434386891b8d021600780e880f3003c00f81a100f1017e01b862680a716340a64037805a014c6de804102da3e14042803700be09540b491a716d23ecc1658f75025231cc15a87af0bfe242201bcfab1ea2014c6de802d050638a401b816d1f0a11ac68d8fae810b00b41418e2900a636f401b816d1f0a0f347d58faf0d4602540298dbd079a3ebc016816d1f0a3eac35183c91f360a0c714803700be09547da91a71f664be44078849059614fc7ba8fa709062de445940538c4e00b402985810256439c0598f8480a702140298faf1f661a6c7d540b3810a014c7d786a31f5502160598fb30c4e02147c2828105ba3e52059c0531f5e189c0428f8512da3d44455880b210a4dc47cd806b005a01241408f95058a3dd40948d4f239d0216313802d050638a4015804900a63ebc0428fb319620256a068f50810b189c0298faf1156202c84287451ea213647ba862705a202ca029c085078e014a042c0850506189a042c11300621dec1d1405380a63e6a016c095005a3ebc00a8eed000e3ecc1758e7e805b021404a8e7f1b7a00b47d982eb1dda048c7ba84d902574d0c7a841239cfe00b416b8fb2805b15bc0428e7f2166204c3ca8dbd005a048c9be8f50824702549c38eed0ade021473f90b310261e7c3ca8dbd005a32d4714807500120bec059c2811f2902567d580851b7a39fc01680951ea24df43ca8813100d025600780b31f3639fc7c2809505be3bb41bc86931cfe02146de8095078e0b247ba806b005a3c6c2498bd91e6a17ac2be81e51a2e0b7c12b8eec812b39fc0428dbd0b4a01ac0168faf0d46025478d40b3810a014c6de40859f56003c047801f1cfe02141e583cd0002201cac088090b960ebc84581f309bd02163138085011e39fc9b0803b1f5e0e9c40590851f66159434d82d708c21d147ba8f2b1ea10276047936280a7014c7d985791109014e02980311f564dec062878b0f2a1504845881326e6201c24a8e7f090a3e9a04cc5a50a4633f2007c451001e100c0958bb0807f0b34001400f87da071c8dc83cd0b76170c091812b007e495403e82852aaa2574007803903f2026490d8283013a0ae446382790166208a091c4510c6a0a1409141c787e607d48dc41c59dda3b743798eee83530fec25c41619e060372087c5a5079250fc03583c704de1d2c857816107b6043c2c0882507de08b4013410f8b4a0f24a1f83c704de1d2c857816107b608b4a7e8cfd07de2092054c451038e0ffc04b80a9018225a408a8285268a18e409f8641021d02a61e680979bb209fc0e28281000607142ba83f7101a434c04b80a91b6a0b8413640a98aea0fdc40690d31b16025c0d48ddb2112176c6e680a90bb2175c2ea854b0de636c402488090f96422c01b826d05a222546e0875704fa16a42bf83091a66372c40a83691ba22f2c2a141a9835209f2136c8db21c237542438dda812f0714143833f04da071400885751b1644cc0d18813101a30646da879f21a6025caec82e11b9a373c46d82b684db0fcc19c8ddb035209b219cc1c5067e0ba40084287838a004419c827d03520a1a19cc1c500220ce4143cddb05d20a1c0014339838a3be41a882871baa36d400182e106710d461fe835107fe373a1a8c1a91bae18746978dcc84fb0fcc136cdd71b6a09b413e4309a26620348698db506120cfe14080028613438431183c71b9d0b8630a861f1bae095c02c8378856f0fe46ea40d983fa2cbc06c8bac855f1a6ca878847097d0aa633786c282b71d3c36684e90df622b4453889b0976185c35340bf8a2a02fc0ad429f8fb2331214dc66f21e108de8b3823684a309443be426381da0162126c441185d08de4919430846b537c53f42318e4e0062112c2af0f19069618991ff0ff6440c40187a50ffe1f8c8ed80d5245a216445481a50f260bca111d1250a6507fe126827911e107ee0aa8308803b1d6436d4017802e00720edc441198102f60a280bc8137026c15b41a9800e06a20e9c57d03b505d62aa8174837f01642e341af93b200e20c5c351046d06260a28bb682eb15843284159800e0514a0b41118536130205fc0bf21dd042618b8118820b0c4c11d809b000214a418585e3011e16047af8283047e06bc2b0825704e64ba468540eb884230da072c4370c06041206ec109178a0e941d9409f8c1e197c2cb409383423ba2045d5c9040102060cc84d512f501e69c38f3f0c3e3cf202dc2730073016c8dc80390f06448c02c811100b6020497395db0c1a007c21c82a30a8e0d6403090530c3e51ba02dc059011604443c195db0c1a197c01c918b0e5e448c773805b063e01e42d4831301020dd400f84390c5e17f4151867b08be151c36694b1043e4934190408b80b600e402c812280f3016c01c80590246016c01c80590f06) (q (ReplayFast.packedGroup 6 0x142ec85f310f61f2c148828f01b608e2102c35b298907de2d585f9166d061642f883f246e0eac213842501a21ce40c2418d84e200e20b4c22d1a9d05360c6893e81d7133c33982f08163004404b40a986fe1004201920b09c602ac5b19298813b03041f4401784320ca404790f50b0e1f7c00b83d10e62051c07587d081230d9c54d40638d9e146c30c86f88087107c77f404187ce248a008d387002100ce02c908300710046047806f00423c4c2ba80330022010478483cd01523c447088edb08de187c78783f91a5e3c1a020c033004201041318eda8083008421780410066317402183cf00c63b6a021c57d1db60b8416e80b0808300cc01080111e2a0b5c778814d004200cc0088f1505ae3bc401d8f130aea0ea4407884902323cb425e84931e6900ce0108bbf0aea00849c383a11012423403e803302d2058c02088ed0676121c24280911e0e130c1f14033806615d41d0880d21a64e1c010807d212a10ac783403380424e1c78a86f11e1e15d41d0880f1092046432f803307963c1429f84831e1500ce2ba83a1101a434c78884a31db5008604e82050502010c0fb807d05aa0084309802680430a040fb80211c26025414182810eaa023c01c805904e20aa489195db03e200cc22a89ce8553346c338838083ef17ac6b4896904ee0b0203dc61f00f5073606082be82f714041028259079d029e605810080f7029c9ef401b92060d3a009c013003601ec4754167886e1d7489295ba8203007c02c810103ee0b3c6b582d902ce19bc1288a9b0e0a1c2c1548c4509c60d140e685a90b8a24ac2b4923313da17f413a8a6082cf007c08081f7059e35ac16c875d01ba016454c842314320dbc1de84e30342382c0bd8c69155a47cc40188010f4a20b444483db0cd20b4c55180d7198a059c94942d385a604ba1edc059003e1b0c2489021188a16a40a3891f186e35421dec1f7153204041678d6b05b2007c211875d01ba016429991e5198644941388a6e85b3007c06e8a93157619bc1288a9b0e160aa436083450b5217144788e4d04ea29a2167c1f7085e48ac09082cf157619bc1288a9b0e160aa436085c50cfe23c4097817507963d7a167c01f086e254421141f7876e04046b580dd003e1d443748059077a284c2a38a0b03ee102c02f82cf19861bdc111827114090b3e5058a1301ba0b6416743bd820235ac06e801f00b21a4c1de839f0a62092454683c3803e1d44220809b249610a454883d91065092645a886111121e8c27587510bf6035c98a8b9b236a07f4ac280af04910ef60808d6b01ba1ba402c8693003e1134549835723fe07dc401840b0bf61064061882d094e0b3a1dbc0f5003d0ed600f8a13086e151a0fbc6e900b207dc5098a0d0882026c92581a118d247920fbc01f073e113454e84410136492c2148aaf07b207da1d9c5db212a11d486c400f801e18ca0aec00f02b90e06007838083ab003c0ea409f801e027a167c00f059d0ebe007864a85b3003c16c43a7801e0eba1d2c00f081d04de007813682fb003c0be43a3801e123a0efc00f03bd0e76007847e803f003c00f4057801e015a1ccc00f0c850e560078b228713003c2f14187801e061a1bcc00f0c810dc6007863a86d3003c1bc435d801e3652125c00f04950d06007834086a3003c310434f801e183a19fc00f0c110a5600782948673003c1ce4337801e465a134c00f04d1015600780548243003c09041bf801e06fa184c00f10d10bee007879c85ef003c2db42eb801e321a174c00f0b390b8e007859685c3003ca5442df801e165216ec00f22dd0b3600787768593003c29342b9801e2d1a15bc00f15c90ad60078af0850f003c57b427f801e2ce213ec00f163d09b60078b0884af003c1ca4255801e0dc20fcc00f05ed07d600782e283e7003c58841e5801e2b5a0e5c00f1711071e0078b028347003c5144195801e2b1a09ac00f171d04ce0078b28821b003c5c540a3801e2e42038c00f165501ae0078b4880cb003c5854051801e2e52023c00f15f901160038047050651e4022814502ca05ac0b6813f0b66009c026805119fa0194135806b00720a7414287312316044a035c0c520ed011e038806b234e1214023816502d60cbc41e84870196028c99f91ab0819028e0a2806b008e469c1948007009232c40b6850f06da03a483140478146121c02340a381460f0c491840d07d649e2051c06b234e19ac2c080a3047e121c242804909b63202051c06511ba028c20640b1853a00e2035c0b100e201ac2ad40b180e2001c243840907924e1c007826b003e072c058810d0a9a3d0487b8ed4821b187c769904f1b5502c66cf93431d9501c60b68051800e0f52023d1a90819005600682e9068a0a2487580151cfa025426c8e670b1a35dc32492ac805300a414090ea80531234007813304c215fc0238657016216642b383c70bba100a00ac00d002a15cc80e8029026613640238d1b1b2637fc733913300a22024409880f101a422c3ca888321a60a041bd90e121121bcc2a585db00e237fc2d4800d01f603c436883c71afe1994086875707bd04ce1408094801b3f4c09981951f2e0a0c7d889430ade38ac0d18c19001a04d20cac2811fa505361e580b082673f4c4a1857f02662d74715805f2266204c3d6879f050236747cb41339a3636fc12b910882570a14039c0cd00e5) (ReplayFast.packedGroup 6 0x27406680e6817307d43ab95bb046e13c2033c06303a21332031c0630876019c26281f50cbe050c18d93eb087e13c40a684ed03d613e40ed825080cf07d404892e709da08142c987b1085e005c12840638122082c031806704da10dc05c821322820d9418e8ac9034e2bfc99b885b0fde22fc4608ad88173019c136806301222b9c1aa84432465019e0ba806700c602e40f7843704160244189865f13de034c1148ade81a7197c21b820b0ea60dbc9d2871d116e0e1407787fb0dda1a5406941ef81220adc0a1808f0f860a1a05ccf6d0121019e03192e70172018c374852b01220adc0f782d70636019ca1141ef83ee085a05cc0630416024421b80b902ea083c0a2808f0cc22d5417b4175a5ce018a05cc52b0122019c1948f6c80cf08a4175406380ce28ac0ba80b903de197c42e889310b6068c3a98091040a0774a628a1d14460d1433c8062817305d405c81ef834602443dd81dd144502e60d184370416216c43088290f4600042208a2101ae331405c8d2682eb1ba450f81a3219610dca768001035a110451040d38c2e12ea033c06702ea034c15b839f085e04b604d821681a705d4033959915ce10dc27587b1159a243c10583590cbe51bc09682590bd21b2c06981ef24122b720bac067012205d481c8269041613ac21b8359025a1b2ca3785e920720afc48680d3000207bc2208ace857f0814048417589d6082c136865f012207740478287003a0c5c864819480cf13ac10587530122019c0ba826d0cbe53141ad81e50f6203f40c5417580ce0d6427587530a56024421b91192072217c42d885d1136224c0ba82bf0abe1bec30c861f0e3e1c94163852103aa12dc1ad8ad0858f09a404842bf8122197c134c20515b105d60ee809080cf0d64275820b0dd214ac171809f02ea0adc12c8437223251bc096885f10b6218c30c861f0e3e1c9444d852100ce0bac95b883682eb1ba404f82e309d614ac04895990636516c9f581eb05d6011c2178175042d096615b82bf15c1085e21b821684a310c421b8466842f10cc15a41b1863e086410b82d902ca032a053c437014d06b68f992330832200c27180ab105a381c203419b873e56649318357085e10c4401860b08ce05fe96484f082c313a40cd40fb8ec207d41048535073e56ec25b8065008e08dc143409ba4c60d5c401860b2592011a048c09b01d602449178a6881370244534837f076e113c04d40918ae2007c01c843701f603ac0b08a6f03a228141cd80fb02c229bc0e88a0501d615c400f8091018e139c533828f046e12dc5324161807203ec0758571003e10dc048839f140a0af40a694cd116d03ee2b8820b003e10dc479803925ce281404880c72bb629bc32f84eb0f6251bc1ac92f314be17a40968a670d96482406981ef14c5024607d92e701f602445378571003e10dc50287b1080a297a07dc03901d615c400f8437014e29bc1cf81b71409029e54d85bf04a101a62e880a6805710bc963842f005605dc04e8258805710bc1e8859902ee04e4781834500d20e641a882df04d2058404b952310061edc01584e3058d00ae0d681b102fe03ec015874882831adc0a042dd85164d7a16cc88f212e116216bc06506aa0ada16ad3871d9e0312169c2a5003d08c609f8fd6805f32fc01740ef846203ba15ec1bb01d5096609f88dd12d25202124c11f0272066a0fbc4411629074e0e982dc837f0f3412c419b8d9a40049539136822f00841ae40eb81d62a4c28280eb11862a4a075c1171416051408b8a0b01d60d147e0411781d6066c33880eb068a0922078c0f10a32045c4b540eb81d6127c075824914fe007c2988437141635640c081bf223247ac42d80ab0fde0a2491280211522000c27f80f91f2106fe0df86930a62007c2738a9102564c5c90f8a8d07b20af40fb8b8c849306fc3498531003e09c453082db10862e3427184572136282c0b38a9081d7007c2988437041606fc47d80eb06c20d8c5058a9928de13ac2f4812d0d960f0c54681ef031a034a075ca7f003e14c421b820b037e03ac0e88a990d9e04b427280cf09ee2a42075c01f0a6210dc0df869314160db4288812b080e3d1c1ec8a8d01ae17ec0f782bd082e139c5c687d9152203ac530423584e219c20dfc1bf036e282a0dfc0c702020c9c5398313003e14c416a843705a62a3c0df8a8d046a0f0c54c42358a62007c128866f09c6446442f842d0fd208d20dfc0c705aa007c2988437041606fc12487dd15310b5616a80c685a7031c16982d59ad62a4a169c0c7098e0eacade8157092606fc298801f0a561d74105843707722a3406b85fb19ca46d403784e321de094472142cf8d620f12160c26d00ca07945af8194857f10dc97942a9880e25bc1ec841482eb0f941dc817525ae338423c847b12de021c1e9428f86361c7211bc7b5046d07de27d9283124103963ae85fd01aa042c5ce80e50f4a1a8c446891e800b082c3ae9119199207dc45b885b10c2218c06d831922062224002423988824b220fec2a30bfa1f5c44688a90c5608cc2d489da81d703aca1841698ce619ac11f40d38bce07dc3ae87c10f7e1e544138169262a125c069908082d3446443087a310b620a410580af26d633149bd81fc823705a414440db8bfa216c430886722061e8c444880511522164264862902360e2a002c75d0bfa132475b85ad0d2e)))) (q (q (ReplayFast.packedGroup 6 0xdbc252891705d2289c3de83530ffe200c3fd87fd0fc61e944498041160e197c1af8afb00ca013c11c8aef1cbe106406c80ad015e03c41794065894a008c21a823915dd013e0ec865f06361ef43fe88930ffe1f8c1a9875f070a03bc5ce85e70bd216ac0cf819d22860bcc365857680831ba40238a27094a0c6c011804103ae060c6918afb262e2bba020c047144e0d4c048808f06fe0194053836300061ba418d8023094a0ba448b80dd0ebe013c577844107ae02a4aab85c10081013e3de88030f4a1ffc3f187fb06a60dbc20c8d2301b202b405780f1009e0bb408e929c80cb1ba418d8023094a1ef43fd87ef100620b40238a2706a6245c0328aef0186349c6628b2f0bb6162c2d6822506650196513818106a60244047837f05d2008c3af8441262e2bec97f8fff158a0aac1eb80a9185e01fc0aa8323061a17242594047804a085402381d101722c1a023c145041e085401280910dd2018c0478661017a336a012c0250122174401180cd054a08240328a9b0d261d7c6b58b0706aa01848fe88030ffa200405f87b70f4a1fe441688931112289c0238afb04722bbc21a9585214e33141728418804b008c06682a500ca2a6c04d843701a622dc27180d701c2038c0fb8025019e354c78c8c8081c7008c21b82a5012253b40d680e30882292c80740e380462884acc8af481c3035c01180cd054a10dc06988b709c6019454d809b012217447059495227200440ff877f2092320206bc0d300ca2a6c04d80910d0a0c946a184770022024413b8027045a18e4a76814917f9034e0328a9b0136024418990f11c1619a4069827905cd034e0488315019a019454d80231596038cacc8a1a819b024406680e300ca2a6c2668d6b094a13b41ab802301221744030819b0c3e18942af40cd82860242032c7dd00ca026c1b080d3099a033427640d3868a1f74032809b06c2008c1528437035a00042208af5144203361a28065041a02442e880232b320334a968211062613442c390f1011e090c342917f1a8603cc2428d8720c90336011959910061ff443187b70ff2224c45a8047019901961a287dd00461d7c1bf8d6b160e0ba4252955f10061ff43db87f9105a224c03280bf144e011c57d8239095a2bba023c4e9008d0196011875f094a0dfc174955f0ffa224c40187f90f6e138c28984f9144e2bec023c6e702720582011c02300ca1f740118065247a071c3b081f504120244136831b01c20d141b1836b070e029c0d187ff10061fec0c0889b0f6e20b43f7808f0a22034c09c93ff252a011c0559317125a487c10b82b507d6035c15440d38a220244047923d038e575c823865b032a089c97f828701a6011a070c02300ca024407081c90345038613681f501220d4c047800301f610bc07f80e081f7008c032923d038e1d8418d94c11006218c1a981f5041214ccadd942309c6011c25b928312420a1a011c09101f606543748023017256240e3402381f60654342809106461ba43b681c7013611dc6a180fd03460d5c8bf9549011e17442ae80ed07aa196c09c8d190386011c0a3810f004503ee04882f5011e03ec13683190dd202e40e382150346515c3fe88930ffe226c3f4867b0122023c17a865f058233641af85a9008e041c14382fd25ca08cc1558b190dc903f67ac82150136071a07dc5d1065e0f5465589da81c34b1c0e381f5162a068c070806506a647cc40187b710c61f74617826d015603ec5c08217262e011a070c1c703ea2c540d1812d073d026e04d80a701120d3c57480fd01c228b207ec065099a0d2491984e71602019426681ad04722bd204dc0b901120bec053809101c22f1409881f5056e068c3d884eb085e085c04d80fd0316050e32d855c826302240538143026240e450f41318122566409884e309ca28941978193220e23540f1855d01da121426e4143814e13b43d88091085e14a2098c34b2465038605c80bf81c60242044cc0b011202fc05cc0b9026102fe04880a706524d141a2877525ce02245838b05144e336c36781f10556411493387ef114e450c27195350911029e0538ad9017e02e456a80e1042a2872070c59303ca02fc56d80e1159a05f49318203014e2b6405c8ad50a0a113c8d292dd248e100439881e7159e0f646b2860115a503860538ad9017e02e456a8775012102fe0f280a715b21d5c2c98091247a2b5421b808d159a0c6c14787bd096e200c5688863011e02fc50e95bb046e2b4a053cd6b014e050c56d40a7812203840be8acd03ca164c91e80a715a9050e0f2859301222b546058acd2b32038c50e413180c62c32084c08905c62b9c033826d086e024404780bf14560d4c8f284e7035a2bfc98b8af281a711b406989210d16248c8b640e7835a2bb2069c3eb242902e6046806700c62ba4032828f00c60234574834f00ce019421b8091096e2be4047815721de0c6c51694ed116e138c2738b01035a076c57a408d80c60244044808d00c60224048820515b6019c1949345068a48e4396872f04320194ab9885b0fde0424565815503e2350c15590451ffe2c0488384f911ba13740988170811b12dc0ee8af881130234048406780c60244266808d0876018c26681f50eae131418d806709da0d4ca60880310c6022425b80b9087d02260fa942301120336217817f04a102e60fa8091017210bc1288c2f09ae) (ReplayFast.packedGroup 6 0x9cc14b81b51c1e0e3412e812501024c8c0cc4087851641a2041c28b1aa901fe14b90bb02d60492038c27125f621b4193805480d709c419192fa80cf187c00f40658bfe0be2031c06900a9015e17f830102520c0c02281471a7e17fc0b590c90e6217d4410831080a30cbc02c404f89360ea2023c38327da0e92014c007251e00a2020c2710045009611680198432003c13988ea800b06dc01c80052b022192002c025000a00e400780c701d6007c01180190082108c2a380f5073d010625b80dd003e03ac3af843701ca036c88c84e30342390c99f8cc30fa6557a00cc00f01ba009400280c701d6007c01180411576284c1ab80f500310096002800f18d2003c075803900be001401180250082007c3af85fd2abe1fec88188a9008e2aec2f493d900424e846dd40478072113c08b93d880833574226402581d6007c295802511ea097c8b14025803e0b6c2f24005801e001200cce4d0d464c62002c12b049a04ac0e8923d01ba1ba400f80eb004617f4063803902421444689921f07b206ec9fe8019100616a441680f724fa2a7424e8a0d000a0a3c1a9869b0349005e6dd93d904a6442c9bc8f4e801f48bc011837504324b9c0128c0b040a077404780df2192003c02b864501aa005c2fe804114aa2e1c5938b93168a080c02740418432037c6058205011e432432292390e9a0774973804116862c945298b850d9e06041018d248083302c102821901be023c864805f002e48e4396874d298a0d140ee832925ce197c51c917d00822c3c18b815b1676441c46a40418cbe2d7c28e88e709c64b8446a4017872a028a007c08f2192086406f81dd040a302c973800f040e005c02080d5008e0144035810d00e2013e0c082ad062e1562023c207008e0ae40e5813303020cd40a7813b0fe9011e27582070cbe011c13f81f3062e0072023c65f16be1c8c25b827c8083095c12a81f916be0b2200bd2e71816081410c80df001e023c86492390e9a53140ee83290bfa010405d8047085e10c4027801705bd013e10c80df1816023c86494c5017613ac91c874d03ba081432f841b0a3a005c2504047840e1ec428b85070a3e0c5c4fa4041840e0dd406a843703fa218c3d291190216067c0bc814b03c1003e04790c9298a003c02080bb07760efc5af83e0808348e4396874d0652086421b81fd10c61e9488c810b09c602ac46a92e119010096973922f0046007caed80410eba013c0128547076a2864503820b1816031c0238a0904460b6c0d0909b218d011e2fe86cf008d009691795db009e010401180391816081c00f875d0bfa4b9c10c8375018e018c211825f0a9219ec012885b2206146c25d84fd0d9a087c0cb82911706034424e883b08820f942c483210309018e973801f0bfa035421b806300ca22d2031c01f01aa17f40b38ab500c6019624c885a80c7007c88c87bb09c6390c55681db20662a8c1d5829e809f0c7c0208023003e17f401c92e70432302c9a281f121ea031c1ad82ab0e5e244490d8233009e151c50788a923ce1eea027c01f0bfa081c027842315162ab406a818105261eea027c207003e17f4275802510b6440c3f788a924ce13f2020c023003e17f4973837514262aec3a88041063e302c9a281f1018e0d6c1558a85189a24449338aa70fe219e4277404194ee2aec020835b080a031c03186cd009e2aba031c01f157611342fe80478a8a1f548904041981633aa012c01f01ea565a011cd5d004602440128041068a011c15b875d00c62b9c05c8363014e144404780650272161c2489047243a44c422580070e061c24335867315860f54097867b09562b7409b85fb28ee2b82032c025008e008c0318ae700820d1405c836b143e0d8c05384c5056e1d740c08511086e082c08f8ae1046e08e456f8add096e1eec2fd930310ba0f6487f8407015606aa031c023008e0244197806305362ba2031c0250046011c26282b7086e0104374809b06c2287c45a885b105202442e8808f07aa34641d58441198a2b72023c04106b60222020c02501220104031832b004a01040238023098a0adc21b820b01561ba404d806301223d6450f84eb06b222d4a3891eb10c204e40ec87a3020601bc39d404f89f23a2a023c0250082018c374809b01220cbc3e48047009e1a14aa48d430a061cec0a388e8809f009402080631a72008c048832f0dd2026c0418a1f009e13d42ae404f80820d640128023056e131421b88b510ba224c42d884d09d61d4c745824915c1011e13b834303c62352020c02300820224574895b0046010404482830156009457482b7098a029c04881d12b924d7c50f834d03024b2c8f58ae109c61fac9e395570322078c0f68485010e05ca020c02300822ba401180912aae196c023804f1585011e01180251536042415b84c5086e082c048831713de011c56f404f84f209dc191824302aa248c0e7830d1a8623a4100822d12e1011e357916704f225bc2b3892329f90106048832b004a023402040258122008c57182050111008e6ae80250046010658281090171008e02380410636008c01280670e3a0a9421b84b70e82008c01280670f7a200c4168863054a02e4048808f009e08dc0328a21044232dc66240658046009403382a5086e1d7c1a995bb01cd013e011802500ce0a945118aeb06a606b2020c04706360dfc06e80230ebe)) (q (ReplayFast.packedGroup 6 0x5d200ac02f111d002e0058015002e1b0c0168021234e12141ea89db2b7a3c8a016c00b002e00b40478100805b09bc0804017802a05140058693065e05b402880450112355c01691110aa6155400b83450e2231a2016d0771fa6030c01e9418802b002c0768101036e002c193826301da00b401083d51d020054337869318d2005e1408ec4802b00841ea8e81050635dc3498015091a005c40a940d0d1900b6005832701da098c01686931dd615ac24d83a91016421401d907b018500ee8368e268017002c15e8313011e00ec4ed8147008604fc043822b0486353c61a9064808700ec0058313057a023c137822f1ebe03cc4ed80e5028e04fc357913b029100ee00583130b0e0af2017cc551a3a01ec4a6401785020182005c02f0092005c4ed803b0232002c91e8587027e08b4117802107aa33f4140812f04f6574c0c1400b802e01242c3813f1eda00bc4ed803b045a00841418281025e0494005402f802e00ec0108049005e3d7c08c89db00861ba4025848502d20f543f3841d0295012e7c1856d1f0d010e017803b0042012400b89db045e010c242883d1aea08ac5899064808700bc01d8017028a158c52d82811ef100be00b85870091005e01d8049064608b40108283002e00bc107814503a220c449b8181017500be0218045002e00ec0178053008a2294010816b02ca032c001809711b9010e01d8049149600ec01080170092094c116822f050610bc1ea8281089e0374025865b0086019c0b891670782169c098921e80cf005c01d802107aa01241298281089e48740258169008700ec0248253045e00840ef883d059a000c03095d312ce02cc021856b012d012e0258053aaae077a025c02101d1005e01d8021002e0a04064401780be005c022816b02ca00ec0248253064608b401083d5005e418c09f910f01421bcc16882a11ee615b47b8402f850200ea00bc03b0092292c01d8021226248740248323002e094c117828300420a04831802f02d2110490f851120b6020a00bc03b00420a0c6bb804904a60c8c00688a5002e314c6bb8a4d00a61a32024c03b0042062402480eb00760a0c0108177234e02dc04283530502002a024c03b00420cc40aa90ef007603ac0108049010a0d4c140815c809300ec0248005032600841409062809300841ea8331029a0c1c025804902d602ec04c404b866200841ea814d01c613642da804b0502037c491809480970b34140809501b6259a01dc04b036e00ea025c011016a2efc182826f00cd00ee01d8323011e09ac025806f00f2572411588dd04d6021c07080411fe605a451a850f137e029c77a800280f30a14025406f8646023c135828507aa08ac096804101c2208c0b58524809700ec191808f04d6412c025876707aa021c06f816100de051c03f406f8b4a248c2258491095627aa025c08f04d6412c02f8eeb1e964f6483b856b07aa04b40b080c50dd200242b68c191fa601140a1814e807700ec075804b05a64cd4318404b80be3bac000861d003d00ee025817b01d601bc0b6803512d251e41fd8115050a01e41bc80cd00c2029c1bd803b1ac501e62f0942d06a606f2037c42f01d601bc08983d500be17841d583fb068e0d5405c80411b420eca037c12b07fe0db40d480790125012e144834502f6037419880eb009601bc0b6861302de25a4a3c81670072037c0b081570e121c0c099892282af00e42c18be11ad2055c52e416798aa10bc02f8f4b008e50b4899880308de204c3d28ee90f3e0fe405c8167214e4f0a025c289068a10bc0bd833102aa03ac0258139028e01140b585830196065c01c819501be459c23e8566832f017c7758f4b008e4f6483b8fd30ffe44cc157869b0fc6203c45b80d7110618fc86b404b87aa0a241a283310096065c01c819501761a3c2384197903e51e402f8f4b20ee50b4899846f26f23ba427980c32b8a050a0cac0eb05a60c842f7417b889e0f5cac0817a810344ec8cf800501dd008e040802280ff01fc011407180e2008a035c06b00450196032802280af015c0114193846a008a007c28b001d064614581b0800b0a2c00241418282008a0b4c1690045063e14582c283170e4c01140998132008a0c2d38703890416082802280730a2c01c41838516075204fc28b013d060614583ae82ff0e9c011417d8476008a0bcc377004505d69c382b082e70a2c0be417185160e8a0b3d38704390586707802282af1ee4011414fa70e52720a6c28b0dfd052e145837c82931e3c01141438e6a008a09dc28b049504de145834082670fd401141318516063a097d0bb004504b614583ac824b0a2c14a4121a70e37f208fc28b0b1d04769c38652822f17fc011410f9206008a086c7f30045042e974802282134e1c767410785160bda081c28b035d03f614582ea81f70a2c17440f7a70e50f2079c23f004503c6987802281df0a7401140e7a70e3b5a072c23d0045038e123802281c30a5c01140df84ea008a06dc299004503669c38ed881af4e1c17640d5a70e3bea069d3871da903469c38e14819b4e1c78b40c3a70e3b2a05fd3871d9902f69c38dae817709cc01140b9a70e3b82057c245004502b69c38ee481534e1c17740a7a70e3c8204dc8dd04f6248a005ce3300c2002c7f34097809a0312048d387012e2214782408da70e03145da4089864e3ca2040c04504e2) (q (ReplayFast.packedGroup 6 0x1e0018147000a002c8d9813d000a000402d8fb680070014005800100d2000c1b4800f0315000e002800112e20e440934001800a0004008800b00d2023c15e40018016001403480090afe0da40dc822d001a05dc7af8001000e04dc05d800311d6086c1ce8105078e08c2003c15503d20c3a001c001000a002c0038009050601a41b4800d02ee3d7c09c81b9045a16440be80bb01de0054185838911d6531c6748fe9054a086c32a8003145e257c07c947080030014005800700120a0c2bf8177225a06e42e080010382121409188ff190100060058005001201a41b48177025200040fd92fa8003002c002800700120a0c0348369001a05dc0948f5f0372046c13b81530a1601b43c8839900010056002817d00824bea006c0090016001400381b90b8201a41b485910162161c08c8f5f001a00540ef923d002e05a40c1815f0135005e91e8715039e531c0778a3d030500567f38d2d1f31003601b85a11e91002600380050b22002c03481772b92051c0048267001a005400b824111b9005e005800500d204dc0bc88dc802b017c2f090771f320b14026808b01b100360588bbf016a15d462b800c80130af431c83790169001e14082850016001403480090056003415e85c9000e05046ae85ed01fa36a4222905501a1001e005800500d2001c004802b001a04dc15e8267028e04fc097400d977e33ec2ba83c70121002614080070016001403480090afa121425893d900be41dc2ba910b101220d409083c700560002004c007001600140a380b520ee3f4c9ec80310d3e543ca0d8813101e030c3ca8849059612f406c849302524dec03a8e1f009a2f6404e8cfc800f05dc002c0091816002c0028009065a002c00382610afe46c41b480292b2200ca003c00b000e0054004800d002e57242bd88dd009a023200bc31f0652086402a8ff6802b00241948015007200241ad800d00160d9c1b28147000e15ec18f813f00ca02940cc88dd13c20134a188455018a36a200ac285001a002c184800906b60154436813f02ca001c2bd90772216204c1b38147128a064405d854f022e2374000802300d90036004800b000e003422c852f091a3fcc822831d031900360058007091a0a1400580070af600241ad90450366442c409879f111e047407c8eb90fc100260058007001200841e5826502da00541938059051a223c9ec942d001a387c68a881510fe02b200ac00b001200160b681bf04ca0f2c002958102fd0026005800700124a3c00a80170d2617442de85c500b2177c7e98185007a0f742b3401780120054005928f000e005c12d80190af605ac191801d0206006c229955725ba0b3200dc57b007e442ca1a93a1101a0a8c06980bf1c82039a00cc00b002e170412d8009002a4a3cae48147000e15ec06f806b021625bc01f847d011a01341e28108802f002400a800b251e0a240678007062603ac00b803900be17840c2803d1fba4c6403985d2802f00240b58331028e0054005928f2b92231c1448071003202bc0708524802b00240a28009068a002c9478139000e0c4c2d480170d26174402c801501d64f6483b8fd30bee011c01e950f0ffe2004409880f0fc622243ca884901ae18fc44a801f20fa01dc21b84be802f002c00b85c90b82096c0048007251e15ec0b2816b0646009c00e813b0036032c46e850b005a0d8c16e921e805b002c2bd836d013e279419e80bd0f320b3c16a401b801205ac0a3800b251e001c05580c1020e0d142bd8139027e4b7407d801b06c614440b9916d055a11c407e92fb01a9006e081801b013e53dc0738b530179009e004800b002e096c05d810b00820db41428bf1078e043446e401da0ee4e840614017800a005c004816b02ca0cc40a380bb00ae0066464873f01e2154200bc0050016074c020836c802b17142de86b509961424371836c8013002c0ac800b000e0024130825b0af600541918c53054e15ec0d983a910261e5403b807501fe04241e38d34802b0a9c83b804f26f2030a004c00900b2002c014800900b2002c003888f064e001c62940098016002490e8015000e14bc22c83712a510026005921d001200561b480290afe00ca004c0eb0016001c00a82d3091a1e5c2bd894d0366443400492b3050a047200ac00b000e15ec1988155217a037402a830901d60c4c447800d09e60ec419c9077272a0054401818f0f4a02ac09580c124ca0db47e6833f0566142c0134015868a0aac18980eb06721ffc3f180a902162004444921d01de17dc1a28007062616a42488ccd09c6061c19f91e10c5604d432f80a2801700540a28017002a002c03e821902c6154200bc00b1816005c00a800b028e006200bc00b0652002caed801502ca086418f8147027e005c00f800f008202ec08b8065021e05440cc873102be1cac1cb8455050203dc9ec401780160c7c7944015802a005c005808f0575005e0bb8015802a0084005832d063e0ca400b4015802a02ac005831f25ce0ca419695db002e00d491789691b060014063801f0342010430d87171dbe33ac54191ea802f08645d9921d00ba020200ac00b05120e3c1c6835b068a356c6fa8313063e0ca41968bb30222005432d8d75107a093c00280c7003e1c5c05d810b0c36080c45d8969245e360c6408d0b01ea33ac3c481a109020f2400e83730cf640cc5568aa502b6) (ReplayFast.packedGroup 2 0x800b00060f340028219011e01f415d8163039a2372001c001000a000c01280050006099c00580050002000c10c8177023e004c05d88dc80070014000800b00062e7c0348336800700040038005004a001c0028267000600040a380050016047c05d8fb6800f000c00080050016018c00390c920cd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34095 : (runProg 6 (evenMask 217) (s34095,get4 s34095 0) p34095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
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
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h76 h85 h86 h88 h90 h100 h102 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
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
  have u21 := (R u85 Z1023 85)
  have u22 := (R u86 Z1076 86)
  have u98 := (R u34 Z1712 34)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R Z7683 u118 118),(R u1 Z3 1)⟩,⟨Z758,Z4902,Z758,Z758⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z6068,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u127 Z2834 127),Z6889,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3816,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 (R u85 Z1107 85) 86),(R Z5252 u20 20),(R u86 (R u85 Z1107 85) 86),(R u86 (R u85 Z1107 85) 86)⟩,⟨(R u106 Z2168 106),Z6208,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3049 127),(R Z7094 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z373,(R Z4236 u20 20),Z373,Z373⟩,⟨Z1370,Z5502,Z1370,Z1370⟩,⟨(R u102 Z2383 102),Z6438,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3209,Z7226,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4755,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1617,Z5855,Z1617,Z1617⟩,⟨(R u113 Z2576 113),Z6707,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3322,(R Z7508 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7726 u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z794 79),Z5094,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,Z6098,Z2015,Z2015⟩,⟨Z2874,(R Z6947 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3864,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1191,(R Z5290 u20 20),Z1191,Z1191⟩,⟨Z2203,Z6231,Z2203,Z2203⟩,⟨Z3088,(R Z7116 u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z424 1),Z4424,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1427,Z5643,Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6492,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7246 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z682,(R Z4781 u20 20),Z682,Z682⟩,⟨(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),Z5942,(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6751,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,(R Z7549 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R (R Z7848 u108 108) u118 118),(R u65 Z63 65)⟩,⟨Z951,Z5143,Z951,Z951⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6135,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u49 Z2926 49),Z6986,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3980,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5312 u20 20),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨(R Z3120 u108 108),(R Z7166 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),Z4512,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1491 85),Z5702,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u49 Z2509 49),Z6603,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R Z7290 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z716,Z4834,Z716,Z716⟩,⟨(R u100 Z1800 100),Z5985,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2683 100),Z6806,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3467,Z7581,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1011,(R Z5211 u20 20),Z1011,Z1011⟩,⟨Z2096,(R Z6179 u88 88),Z2096,Z2096⟩,⟨(R u26 Z2980 26),Z7050,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1303 26),Z5459,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,(R Z6387 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7207 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4684,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1534 86),Z5748,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2534 113),Z6663,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z7350,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4857,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6028,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),Z6832,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,Z7637,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3632,Z7701,(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R Z5061 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z6079,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2846 127),(R Z6899 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z184 76),Z3829,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z5256 u20 20),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6215 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3057 127),Z7100,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z379,(R Z4248 u20 20),Z379,Z379⟩,⟨Z1388,Z5506,Z1388,Z1388⟩,⟨(R u106 Z2387 106),Z6450,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3216,Z7231,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4764,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,Z5860,Z1630,Z1630⟩,⟨(R u49 Z2596 49),Z6714,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3328,(R Z7513 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7731,Z35⟩,⟨Z864,Z5099,Z864,Z864⟩,⟨Z2027,Z6103,Z2027,Z2027⟩,⟨Z2883,(R (R Z6957 u88 88) u118 118),Z2883,Z2883⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3874,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5300 u20 20),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2214,Z6244,Z2214,Z2214⟩,⟨Z3094,(R Z7123 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1437 76),Z5650,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6516 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3245 63),(R Z7267 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z691,Z4801,Z691,Z691⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z5959,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨Z2647,(R Z6759 u108 108),Z2647,Z2647⟩,⟨Z3412,(R (R Z7558 u88 88) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3729,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u81 81),Z5147,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z2062 100),Z6144,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2943 113),Z7019,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4004,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u26 Z1291 26),Z5441,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2315,Z6292,Z2315,Z2315⟩,⟨Z3124,(R Z7172 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z503 106),Z4540,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1503,Z5706,Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z6618,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3262 127),(R Z7308 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z720,Z4838,Z720,Z720⟩,⟨(R u100 Z1851 100),Z6000,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2689 100),Z6818,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3496,(R Z7586 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1018 u88 88),(R Z5218 u20 20),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6184,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u106 Z2994 106),Z7056,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4172,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1307 26),Z5463,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2358,(R (R Z6394 u88 88) u118 118),Z2358,Z2358⟩,⟨Z3177,(R Z7211 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z602 76),Z4696,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1542,Z5752,Z1542,Z1542⟩,⟨Z2541,Z6672,Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z7397 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4882,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),Z6035,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2764,Z6836,Z2764,Z2764⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3639,Z7709,(R (R u1 Z18 1) u33 33)⟩,⟨(R u79 Z786 79),(R Z5068 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1990,Z6087,Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z6905,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R Z1153 u21 21),(R Z5263 u20 20),(R Z1153 u21 21),(R Z1153 u21 21)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6220,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3068,(R Z7105 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R Z403 u88 88),Z4328,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1393,Z5595,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6468,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3225 u118 118),Z7235,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4769 u20 20),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1653 u88 88),Z5870,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),Z6731,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3355,(R Z7518 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3690,(R Z7824 u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z914 u81 81) u90 90),Z5123,(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨Z2038,(R Z6114 u88 88),Z2038,Z2038⟩,⟨(R Z2906 u118 118),Z6970,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3879,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1261,(R Z5304 u20 20),Z1261,Z1261⟩,⟨(R Z2238 u108 108),Z6252,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,Z7144,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),Z4468,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1442 u90 90),Z5660,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2477,Z6530,Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z7275,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,Z4808,Z696,Z696⟩,⟨(R (R Z1786 u33 33) u36 36),Z5964,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2669 u20 20),Z6767,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3452,(R Z7565 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z969 u81 81),Z5187,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6159,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨(R u113 Z2953 113),(R Z7032 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z4028,Z300,Z300⟩,⟨(R u26 Z1295 26),Z5448,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2326,(R Z6356 u88 88),Z2326,Z2326⟩,⟨(R u63 Z3136 63),Z7181,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4628,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6631,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3266 63),(R (R Z7318 u88 88) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4846,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R Z6012 u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨(R u100 Z2693 100),Z6823,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3793,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u86 (R u85 Z1051 85) 86),(R Z5235 u20 20),(R u86 (R u85 Z1051 85) 86),(R u86 (R u85 Z1051 85) 86)⟩,⟨(R u106 Z2113 106),Z6192,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),(R Z7083 u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z354,Z4188,Z354,Z354⟩,⟨(R u26 Z1311 26),Z5485,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6400 u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3194,Z7215,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z612 76),Z4712,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5828,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),(R (R Z6683 u108 108) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R (R Z7496 u88 88) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4892,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6867 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3591,Z7670,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7717,(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5072 u20 20),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2002,Z6092,Z2002,Z2002⟩,⟨Z2863,(R Z6915 u118 118),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z221 65),Z3858,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u85 Z1168 85),(R Z5267 u20 20),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2193,(R Z6226 u118 118),Z2193,Z2193⟩,⟨Z3083,Z7111,Z3083,Z3083⟩⟩,⟨⟨(R u1 Z414 1),Z4356,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5607,Z1401,Z1401⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z7241,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,(R Z4776 u20 20),Z669,Z669⟩,⟨(R Z1657 u88 88),Z5890,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),Z6737,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z7534 u88 88) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3701,Z7831,(R u1 Z43 1)⟩,⟨(R Z941 u20 20),Z5134,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6121,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6979,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3883,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1280,(R Z5308 u20 20),Z1280,Z1280⟩,⟨(R (R Z2263 u36 36) u42 42),Z6272,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3110,Z7157,Z3110,Z3110⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨(R u85 Z1478 85),Z5695,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R Z2502 u108 108),(R Z6595 u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,Z4812,Z709,Z709⟩,⟨(R u100 Z1796 100),Z5979,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6799 u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3458,Z7571,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1004,Z5191,Z1004,Z1004⟩,⟨(R u102 Z2072 102),Z6168,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2961,Z7041,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z315 15),Z4044,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1299 26),Z5452,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2342,(R Z6368 u88 88),Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7202 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4644,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1519 26),Z5743,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2528 113),(R Z6647 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7332,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4853,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1871,Z6020,Z1871,Z1871⟩,⟨(R u49 Z2705 49),(R Z6827 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3543,Z7631,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3800,(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u86 (R u85 Z1058 85) 86),(R Z5244 u20 20),(R u86 (R u85 Z1058 85) 86),(R u86 (R u85 Z1058 85) 86)⟩,⟨Z2121,Z6202,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R (R Z7090 u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z365,(R Z4208 u20 20),Z365,Z365⟩,⟨Z1363,Z5498,Z1363,Z1363⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6416,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3199,Z7221,Z3199,Z3199⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4728,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5835,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6695 u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3317,(R Z7501 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4898,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1952 102),Z6052,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2811 63),(R Z6881 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3613,(R Z7678 u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7685 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4903,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z6071,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z2837 127),Z6890,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z181 76),Z3823,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u86 (R u85 Z1108 85) 86),(R Z5253 u20 20),(R u86 (R u85 Z1108 85) 86),(R u86 (R u85 Z1108 85) 86)⟩,⟨(R u106 Z2169 106),Z6211,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3050 127),Z7095,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z375,(R Z4237 u20 20),Z375,Z375⟩,⟨Z1371,Z5503,Z1371,Z1371⟩,⟨Z2384,Z6440,Z2384,Z2384⟩,⟨Z3210,Z7227,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z622 15),Z4756,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1627,Z5857,Z1627,Z1627⟩,⟨(R (R Z2593 u98 98) u118 118),Z6708,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3324,(R Z7509 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z7727,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5096,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z6099,Z2016,Z2016⟩,⟨Z2875,(R Z6948 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R Z5291 u20 20),Z1192,Z1192⟩,⟨Z2204,Z6232,Z2204,Z2204⟩,⟨Z3091,Z7117,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z426 1),Z4428,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1428 76),Z5647,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6500,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z7247,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z688,(R Z4782 u20 20),Z688,Z688⟩,⟨(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),Z5954,(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42),(R (R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2635 113),Z6752,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R (R Z7550 u88 88) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R Z7852 u118 118),(R u65 Z64 65)⟩,⟨Z952,Z5144,Z952,Z952⟩,⟨(R u102 Z2058 102),Z6136,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2932 49),(R Z6987 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z287 86),(R Z3984 u20 20),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1287 u81 81),Z5432,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,(R Z6286 u118 118),Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z7169,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),Z4524,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1496,Z5703,Z1496,Z1496⟩,⟨(R u49 Z2510 49),(R Z6612 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7291,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z717,Z4835,Z717,Z717⟩,⟨(R u100 Z1801 100),Z5988,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2685 100),Z6807,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3489,(R Z7583 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1012,(R Z5214 u20 20),Z1012,Z1012⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6180 u88 88),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u26 Z2983 26),(R Z7051 u118 118),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4148,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1304 26),Z5460,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,(R Z6390 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7208 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4685,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u86 Z1535 86),Z5749,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2535 113),Z6664,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R Z7351 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4858,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6031,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 (R u85 Z2744 85) 113),Z6833,(R u113 (R u85 Z2744 85) 113),(R u113 (R u85 Z2744 85) 113)⟩,⟨Z3566,(R Z7638 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7702,(R u1 Z9 1)⟩,⟨(R u15 Z767 15),(R Z5062 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,Z6080,Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6900,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3830,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1129,(R Z5257 u20 20),Z1129,Z1129⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6216 u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3061 127),Z7101,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4252 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,Z5507,Z1389,Z1389⟩,⟨(R u102 Z2388 102),Z6452,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3219,Z7232,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z647 79),Z4765,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,Z5861,Z1631,Z1631⟩,⟨(R u49 Z2597 49),Z6719,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3351,(R Z7515 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7732 u118 118),(R u1 Z36 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5100,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2028,Z6104,Z2028,Z2028⟩,⟨Z2884,(R Z6958 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1235,(R Z5301 u20 20),Z1235,Z1235⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨Z3095,Z7125,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z441 65),Z4456,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1438,Z5651,Z1438,Z1438⟩,⟨Z2454,Z6522,Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7269,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,Z4802,Z692,Z692⟩,⟨Z1765,Z5960,Z1765,Z1765⟩,⟨Z2652,Z6761,Z2652,Z2652⟩,⟨Z3417,(R (R (R Z7559 u88 88) u108 108) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3732,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z965 u81 81),Z5168,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2064,Z6147,Z2064,Z2064⟩,⟨(R u113 Z2946 113),(R Z7020 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4005,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u26 Z1292 26),Z5442,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2318,(R Z6350 u88 88),Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R Z7174 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4544,Z512,Z512⟩,⟨Z1504,Z5726,Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6620,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z7309 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,Z4841,Z721,Z721⟩,⟨(R u100 Z1854 100),Z6003,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2690 100),Z6820,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3498,Z7587,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1019 u88 88),(R Z5219 u20 20),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2109 u33 33),Z6186,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u106 Z2997 106),Z7057,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4176,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1308 26),Z5482,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,(R (R Z6395 u88 88) u118 118),Z2364,Z2364⟩,⟨Z3182,(R Z7212 u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z603 76),Z4700,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u86 Z1546 86),Z5823,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2542 49),(R Z6675 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R Z7489 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4889,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1905 102),Z6036,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),(R Z6837 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3578,(R Z7655 u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z7714,(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z5069 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1998,Z6088,Z1998,Z1998⟩,⟨Z2855,Z6910,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1154,(R Z5264 u20 20),Z1154,Z1154⟩,⟨Z2189,Z6222,Z2189,Z2189⟩,⟨Z3071,Z7106,Z3071,Z3071⟩⟩,⟨⟨(R Z405 u88 88),Z4340,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1394,Z5602,Z1394,Z1394⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6472,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3227 u118 118),(R Z7236 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4771 u20 20),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1654 u88 88),Z5871,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6734 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,(R Z7519 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R (R Z7825 u108 108) u118 118),(R u1 Z40 1)⟩,⟨Z917,Z5124,Z917,Z917⟩,⟨Z2039,(R Z6115 u88 88),Z2039,Z2039⟩,⟨(R (R Z2907 u88 88) u118 118),Z6971,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z269 u38 38),Z3880,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1273,(R Z5305 u20 20),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6260,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,Z7151,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),Z4472,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1468 u21 21),Z5662,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2478,Z6532,Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R Z7276 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,Z4809,Z697,Z697⟩,⟨(R (R Z1787 u33 33) u36 36),Z5966,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6768,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3454,(R (R Z7566 u88 88) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z998,Z5188,Z998,Z998⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6160,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R u113 Z2955 113),(R Z7036 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4032,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1296 26),Z5449,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,(R Z6357 u88 88),Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z7185,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4632,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1512 26),Z5739,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2525 113),(R Z6635 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z7319 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4847,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z6015,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨Z2695,(R Z6824 u108 108),Z2695,Z2695⟩,⟨Z3536,Z7617,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3794,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 (R u85 Z1052 85) 86),(R Z5236 u20 20),(R u86 (R u85 Z1052 85) 86),(R u86 (R u85 Z1052 85) 86)⟩,⟨(R u106 Z2115 106),Z6198,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),(R Z7084 u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z357,(R Z4193 u20 20),Z357,Z357⟩,⟨(R u26 Z1314 26),Z5486,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u106 Z2375 106),Z6404,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3195,Z7216,Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4716,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5832,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),(R Z7498 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4893,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,(R Z6046 u88 88),Z1912,Z1912⟩,⟨(R (R Z2778 u22 22) u38 38),Z6868,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3593,(R Z7671 u118 118),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7720,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5089,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2003,(R Z6094 u118 118),Z2003,Z2003⟩,⟨Z2870,Z6916,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1171 85),(R Z5286 u20 20),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z2197,(R Z6227 u118 118),Z2197,Z2197⟩,⟨Z3085,Z7112,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z415 1),Z4360,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1407 26),Z5628,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6482,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7243 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R Z4778 u20 20),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5898 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R Z6746 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R (R Z7537 u88 88) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3703,(R Z7832 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z948,Z5135,Z948,Z948⟩,⟨(R (R Z2052 u36 36) u38 38),Z6124,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2912,Z6981,Z2912,Z2912⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3884,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5309 u20 20),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z6276 u108 108),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3112,(R Z7161 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4500,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1479,Z5698,Z1479,Z1479⟩,⟨(R Z2503 u108 108),(R Z6596 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3255 127),(R Z7286 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z713,Z4826,Z713,Z713⟩,⟨(R u100 Z1797 100),Z5980,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2679 100),(R (R Z6801 u88 88) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3460,Z7572,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1005,Z5192,Z1005,Z1005⟩,⟨(R u100 Z2073 100),Z6170,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2965,Z7042,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z317 15),Z4048,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u26 Z1300 26),Z5453,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,(R Z6372 u88 88),Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z7203 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4648,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1528 86),Z5744,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2530 113),Z6651,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R Z7338 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4854,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1886,(R Z6022 u118 118),Z1886,Z1886⟩,⟨(R u49 Z2706 49),Z6828,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3547,(R Z7632 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3810,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u86 (R u85 Z1059 85) 86),(R Z5245 u20 20),(R u86 (R u85 Z1059 85) 86),(R u86 (R u85 Z1059 85) 86)⟩,⟨Z2122,Z6203,Z2122,Z2122⟩,⟨(R u63 Z3025 63),(R Z7091 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R Z4209 u20 20),Z366,Z366⟩,⟨Z1364,Z5499,Z1364,Z1364⟩,⟨(R u106 Z2380 106),Z6420,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3200,(R Z7222 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4732,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5836,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6702 u118 118),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3318,(R Z7504 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4899,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1954 102),Z6056,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2814 63),(R Z6883 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3614,(R Z7679 u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7687 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z761 15),(R Z5058 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6072,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2840 127),Z6894,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3826,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u86 (R u85 Z1110 85) 86),(R Z5254 u20 20),(R u86 (R u85 Z1110 85) 86),(R u86 (R u85 Z1110 85) 86)⟩,⟨(R u106 Z2172 106),Z6212,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3051 127),Z7096,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z377,(R Z4240 u20 20),Z377,Z377⟩,⟨Z1375,Z5504,Z1375,Z1375⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6444 u118 118),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3213,Z7229,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1628,Z5858,Z1628,Z1628⟩,⟨Z2594,(R Z6711 u118 118),Z2594,Z2594⟩,⟨Z3325,(R (R Z7510 u88 88) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7728 u118 118),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5097,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,Z6100,Z2024,Z2024⟩,⟨Z2878,(R Z6952 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3868,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z1202,(R Z5298 u20 20),Z1202,Z1202⟩,⟨Z2205,(R Z6240 u88 88),Z2205,Z2205⟩,⟨Z3092,Z7119,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z434 65),Z4440,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,Z5648,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6504,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3240 63),(R Z7263 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z689,(R Z4783 u20 20),Z689,Z689⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5955,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6753,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,(R Z7551 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,Z5145,Z960,Z960⟩,⟨(R u102 Z2059 102),Z6140,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2935,Z6989,Z2935,Z2935⟩⟩,⟨⟨(R u102 Z288 102),Z3992,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u26 Z1289 26),Z5439,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2312,(R Z6288 u118 118),Z2312,Z2312⟩,⟨(R Z3122 u108 108),(R Z7170 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4532,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R u49 Z2511 49),Z6614,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z7292 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,Z4836,Z718,Z718⟩,⟨Z1817,Z5996,Z1817,Z1817⟩,⟨(R u100 Z2687 100),(R Z6816 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3491,Z7584,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1016,(R Z5216 u20 20),Z1016,Z1016⟩,⟨(R (R Z2105 u33 33) u42 42),Z6182,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R Z2986 u42 42),Z7052,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4160,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1305 26),Z5461,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2351,(R Z6391 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7209 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4688,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1540 86),Z5750,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2537 113),(R Z6667 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z7381 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4877,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),Z6032,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 (R u85 Z2745 85) 113),(R Z6834 u108 108),(R u113 (R u85 Z2745 85) 113),(R u113 (R u85 Z2745 85) 113)⟩,⟨Z3572,Z7640,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,Z7706,(R u1 Z12 1)⟩,⟨(R u15 Z768 15),(R Z5065 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,(R Z6083 u108 108),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6903 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z186 100),Z3831,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1136,(R Z5260 u20 20),Z1136,Z1136⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6218,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7102 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z401,Z4321,Z401,Z401⟩,⟨Z1390,Z5508,Z1390,Z1390⟩,⟨(R u102 Z2389 102),Z6460,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3222,(R Z7233 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),Z4766,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1644,Z5867,Z1644,Z1644⟩,⟨(R u49 Z2598 49),Z6720,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3352,(R Z7516 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R Z7787 u108 108),(R u1 Z37 1)⟩,⟨(R u86 Z902 86),Z5101,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2029,Z6106,Z2029,Z2029⟩,⟨Z2891,Z6959,Z2891,Z2891⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R u26 Z1236 26),(R Z5302 u20 20),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2236 u108 108),Z6248,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3096,(R Z7126 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),Z4460,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1439 76),Z5652,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2465,Z6524,Z2465,Z2465⟩,⟨(R u127 Z3248 127),(R Z7273 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,Z4805,Z694,Z694⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨Z2658,(R Z6762 u118 118),Z2658,Z2658⟩,⟨Z3420,(R (R Z7560 u88 88) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R Z966 u81 81),Z5169,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2066,Z6148,Z2066,Z2066⟩,⟨(R u113 Z2947 113),(R Z7027 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4008,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1293 26),Z5443,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2319,(R Z6352 u88 88),Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z7177,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4548,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1506 26),Z5728,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2520 49),(R Z6623 u118 118),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3264,(R Z7313 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z722,Z4843,Z722,Z722⟩,⟨(R u100 Z1863 100),Z6007,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2691,Z6821,Z2691,Z2691⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨(R Z1021 u88 88),(R Z5220 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2110 106),Z6188,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R Z7066 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),Z4180,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1309 26),Z5483,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6398 u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3185,(R (R Z7213 u88 88) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z605 76),Z4704,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1549 u90 90),Z5824,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2543 49),(R Z6679 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),(R Z7490 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4890,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1906 102),Z6038,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2775 u22 22),Z6838,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3579,(R Z7662 u108 108),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7715,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),(R Z5070 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1999,Z6090,Z1999,Z1999⟩,⟨Z2859,(R Z6912 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z199 1),Z3848,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1155 u21 21),(R Z5265 u20 20),(R Z1155 u21 21),(R Z1155 u21 21)⟩,⟨Z2191,Z6223,Z2191,Z2191⟩,⟨Z3079,Z7107,Z3079,Z3079⟩⟩,⟨⟨Z406,Z4348,Z406,Z406⟩,⟨(R u26 Z1395 26),Z5604,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u106 Z2393 106),(R Z6474 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3228 u118 118),Z7237,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4772 u20 20),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1655,Z5872,Z1655,Z1655⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R (R Z7520 u88 88) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z7828 u118 118),(R u1 Z41 1)⟩,⟨Z935,Z5126,Z935,Z935⟩,⟨Z2040,(R Z6116 u88 88),Z2040,Z2040⟩,⟨(R (R Z2908 u88 88) u118 118),Z6975,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3881,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,(R Z5306 u20 20),Z1274,Z1274⟩,⟨Z2241,Z6264,Z2241,Z2241⟩,⟨Z3106,Z7155,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),Z4484,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z5683,Z1470,Z1470⟩,⟨Z2479,(R Z6584 u108 108),Z2479,Z2479⟩,⟨(R u127 Z3252 127),Z7277,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z4810,Z703,Z703⟩,⟨(R (R Z1788 u33 33) u36 36),Z5968,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6794 u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3455,Z7567,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3745,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,Z5189,Z999,Z999⟩,⟨(R u102 Z2070 102),(R Z6163 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2956 113),(R Z7039 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4036,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1297 26),Z5450,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2328,(R Z6358 u88 88),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z7186 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4636,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1513 26),Z5740,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2526 113),Z6639,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z7320,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4848,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z6018,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2700,Z6825,Z2700,Z2700⟩,⟨Z3540,Z7622,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3797,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u86 (R u85 Z1053 85) 86),(R Z5241 u20 20),(R u86 (R u85 Z1053 85) 86),(R u86 (R u85 Z1053 85) 86)⟩,⟨(R u106 Z2116 106),Z6199,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3013 u90 90),(R Z7086 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z363,(R Z4196 u20 20),Z363,Z363⟩,⟨Z1341,Z5487,Z1341,Z1341⟩,⟨(R u102 Z2376 102),Z6406,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3196,Z7218,Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4720,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5833,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6688 u108 108),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 Z3300 127),(R (R Z7499 u88 88) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4895,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1917,(R Z6048 u88 88),Z1917,Z1917⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6875 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3595,Z7672,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7723 u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z5090,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2004,(R Z6095 u118 118),Z2004,Z2004⟩,⟨Z2871,(R Z6930 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u85 (R u65 Z226 65) 85),Z3861,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z1180 u88 88),(R Z5288 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2198,(R Z6228 u118 118),Z2198,Z2198⟩,⟨Z3086,(R Z7113 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z420 1),Z4364,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1425,Z5639,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6484,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z7244,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z676,(R Z4779 u20 20),Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5902,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6747,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R Z7538 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3716,(R Z7842 u118 118),(R u34 (R u1 Z45 1) 34)⟩,⟨Z949,Z5137,Z949,Z949⟩,⟨(R (R Z2053 u36 36) u38 38),Z6126,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z6983,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3885,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5310 u20 20),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6278,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3115,Z7162,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z486 76),Z4504,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u85 Z1481 85),Z5699,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2504,Z6599,Z2504,Z2504⟩,⟨(R u127 Z3256 127),Z7287,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,Z4827,Z714,Z714⟩,⟨(R u100 Z1798 100),Z5981,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2681 100),(R (R Z6804 u88 88) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3462,(R Z7573 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1006,(R Z5209 u20 20),Z1006,Z1006⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u26 Z2969 26),Z7046,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4124 u20 20),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1301 26),Z5456,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,(R Z6376 u88 88),Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z7204 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4676,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1529,Z5746,Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z6655 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R Z7341 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4855,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6023 u118 118),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2738 113),Z6830,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3551,Z7634,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3811,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u85 Z1063 85),(R Z5246 u20 20),(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z2125,Z6204,Z2125,Z2125⟩,⟨(R u63 Z3037 63),(R Z7092 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z369,(R Z4224 u20 20),Z369,Z369⟩,⟨Z1366,Z5500,Z1366,Z1366⟩,⟨(R u106 Z2381 106),Z6428,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3201,Z7224,Z3201,Z3201⟩⟩,⟨⟨Z618,(R Z4751 u20 20),Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5853,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6703 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z7505 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z755 79),Z4900,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1959 102),Z6060,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),Z6884,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3615,(R (R Z7680 u108 108) u118 118),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7697,(R u1 Z6 1)⟩,⟨(R u15 Z762 15),(R Z5060 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6075,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6896 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z183 100),Z3828,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1119 86),(R Z5255 u20 20),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 Z2181 106),(R Z6214 u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3056 127),Z7098,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z378,(R Z4244 u20 20),Z378,Z378⟩,⟨Z1376,Z5505,Z1376,Z1376⟩,⟨(R u106 Z2386 106),Z6448,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3215,Z7230,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4760,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5859,Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z6712 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3326,(R Z7511 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3668,(R Z7730 u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5098,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2025,Z6102,Z2025,Z2025⟩,⟨Z2880,(R Z6955 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z238 65),Z3873,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5299 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2212,Z6242,Z2212,Z2212⟩,⟨Z3093,Z7121,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z437 65),Z4448,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1430 76),Z5649,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6512,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7265,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z690,Z4800,Z690,Z690⟩,⟨(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),Z5956,(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42),(R (R (R u34 (R Z1736 u33 33) 34) u36 36) u42 42)⟩,⟨Z2645,Z6757,Z2645,Z2645⟩,⟨Z3399,(R (R Z7555 u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,Z5146,Z961,Z961⟩,⟨(R u102 Z2060 102),Z6143,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2940 113),(R Z6990 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4000,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u26 Z1290 26),Z5440,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2313,Z6290,Z2313,Z2313⟩,⟨(R Z3123 u108 108),Z7171,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4536,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨(R u26 Z1501 26),Z5705,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2514 49),Z6615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z7307 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z719,Z4837,Z719,Z719⟩,⟨(R u100 Z1850 100),Z5999,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2688,Z6817,Z2688,Z2688⟩,⟨Z3495,Z7585,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1017 u88 88),(R Z5217 u20 20),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6183,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z2992,(R Z7054 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z4168,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1306 26),Z5462,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2352,(R Z6392 u88 88),Z2352,Z2352⟩,⟨Z3175,(R (R Z7210 u88 88) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z599 76),Z4692,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u86 Z1541 86),Z5751,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6668 u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3293 127),(R (R Z7390 u108 108) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),Z6034,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,Z6835,Z2755,Z2755⟩,⟨Z3574,(R Z7641 u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,Z7708,(R u1 Z13 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z5067 u20 20),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1989,(R Z6084 u108 108),Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6904,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3832,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1151 u21 21),(R Z5262 u20 20),(R Z1151 u21 21),(R Z1151 u21 21)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6219,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3063 127),Z7104,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4325,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1392,Z5594,Z1392,Z1392⟩,⟨Z2390,Z6464,Z2390,Z2390⟩,⟨(R Z3224 u118 118),Z7234,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4767,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1645,Z5869,Z1645,Z1645⟩,⟨(R u49 Z2606 49),(R Z6729 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3353,(R (R Z7517 u88 88) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R Z7796 u118 118),(R u1 Z38 1)⟩,⟨(R u86 Z903 86),Z5116,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨Z2902,(R Z6969 u118 118),Z2902,Z2902⟩⟩,⟨⟨Z258,Z3878,Z258,Z258⟩,⟨(R u26 Z1242 26),(R Z5303 u20 20),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2237 u108 108),Z6250,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3097,Z7127,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z447 65),Z4464,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1440 76),Z5657,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2475,(R Z6528 u118 118),Z2475,Z2475⟩,⟨(R u127 Z3249 127),Z7274,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,Z4807,Z695,Z695⟩,⟨Z1783,Z5963,Z1783,Z1783⟩,⟨(R Z2668 u36 36),Z6763,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3451,(R (R Z7564 u88 88) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z967 u81 81),Z5180,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 (R u100 Z2067 100) 102),(R Z6152 u108 108),(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R u113 Z2952 113),Z7031,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4020,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1294 26),Z5446,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2321,(R Z6354 u88 88),Z2321,Z2321⟩,⟨(R u63 Z3128 63),Z7179,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4552,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1507 26),Z5729,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2522 49),Z6628,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),(R (R Z7315 u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,Z4845,Z723,Z723⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),Z6008,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,⟨(R u100 Z2692 100),Z6822,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3505,Z7604,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨(R Z1022 u88 88),(R Z5221 u20 20),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u106 Z2112 106),Z6190,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),(R Z7082 u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z349,Z4184,Z349,Z349⟩,⟨(R u26 Z1310 26),Z5484,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6399 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3188,(R Z7214 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u76 Z608 76),Z4708,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5825,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6680 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3297 127),(R Z7494 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4891,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1907 102),Z6039,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6866,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3589,(R Z7668 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7716 u118 118),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z5071 u20 20),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2001,Z6091,Z2001,Z2001⟩,⟨Z2860,Z6914,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1167 85),(R Z5266 u20 20),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z2192,Z6224,Z2192,Z2192⟩,⟨Z3080,Z7109,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z408 1),Z4353,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1398 26),Z5605,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2394 102),(R Z6476 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3229 u118 118),Z7240,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4773 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1656 u88 88),Z5886,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),Z6736,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R Z7521 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3699,Z7829,(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z940 u20 20),Z5127,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6977 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3882,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1277,(R Z5307 u20 20),Z1277,Z1277⟩,⟨Z2248,Z6268,Z2248,Z2248⟩,⟨Z3108,(R Z7156 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z455,Z4492,Z455,Z455⟩,⟨(R Z1471 u21 21),Z5694,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R Z2501 u108 108),Z6592,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3253 127),(R Z7284 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z707,Z4811,Z707,Z707⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5974 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6795 u88 88),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3456,Z7569,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3746,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1000,Z5190,Z1000,Z1000⟩,⟨(R u102 Z2071 102),(R Z6164 u118 118),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2958 113),Z7040,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4040,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1298 26),Z5451,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2339,(R Z6360 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3152 127),Z7187,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4640,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,Z5741,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6644,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7331,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4851,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),Z6019,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,⟨(R u49 Z2701 49),Z6826,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z7626 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3799,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u86 (R u85 Z1057 85) 86),(R Z5243 u20 20),(R u86 (R u85 Z1057 85) 86),(R u86 (R u85 Z1057 85) 86)⟩,⟨(R u106 Z2119 106),Z6200,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3018,(R Z7088 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z364,(R Z4204 u20 20),Z364,Z364⟩,⟨Z1343,Z5496,Z1343,Z1343⟩,⟨Z2377,Z6408,Z2377,Z2377⟩,⟨Z3197,Z7220,Z3197,Z3197⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4724,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5834,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6692,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3316,(R Z7500 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z752 79),Z4897,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨Z2806,(R (R Z6876 u108 108) u118 118),Z2806,Z2806⟩,⟨Z3596,(R Z7673 u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7724 u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z793 79),Z5091,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2009,(R Z6096 u118 118),Z2009,Z2009⟩,⟨Z2872,(R Z6946 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z5289 u20 20),Z1190,Z1190⟩,⟨Z2199,Z6230,Z2199,Z2199⟩,⟨Z3087,Z7115,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z421 1),Z4368,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1426 76),Z5640,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6488 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7245,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z680,(R Z4780 u20 20),Z680,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5938,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6750 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,(R (R Z7547 u88 88) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R Z7846 u108 108) u118 118),(R u65 Z62 65)⟩,⟨Z950,Z5142,Z950,Z950⟩,⟨(R (R Z2056 u36 36) u38 38),Z6128,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),Z6985,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3886,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5311 u20 20),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6280,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R Z3118 u108 108),(R Z7163 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4508,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R u85 Z1490 85),Z5701,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R Z2505 u108 108),Z6600,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7288 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4832,Z715,Z715⟩,⟨(R u100 Z1799 100),Z5984,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2682,(R Z6805 u88 88),Z2682,Z2682⟩,⟨Z3465,Z7577,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1010,(R Z5210 u20 20),Z1010,Z1010⟩,⟨Z2095,(R Z6178 u88 88),Z2095,Z2095⟩,⟨(R u26 Z2978 26),(R Z7048 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1302 26),Z5458,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,(R Z6380 u88 88),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7206 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1530,Z5747,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R Z6656 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z7344,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4856,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6027,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 (R u85 Z2739 85) 113),Z6831,(R u113 (R u85 Z2739 85) 113),(R u113 (R u85 Z2739 85) 113)⟩,⟨Z3553,Z7636,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3813,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u85 (R Z1075 u81 81) 85),(R Z5247 u20 20),(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z2135,Z6207,Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z372,(R Z4232 u20 20),Z372,Z372⟩,⟨Z1369,Z5501,Z1369,Z1369⟩,⟨(R u102 Z2382 102),(R Z6432 u108 108),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3203,(R Z7225 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z620 15),Z4753,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨(R u113 Z2571 113),(R Z6704 u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3320,(R (R Z7507 u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),Z4901,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1965 102),Z6067,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2826 63),(R Z6887 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,(R Z7681 u108 108),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34095 ok34095)
