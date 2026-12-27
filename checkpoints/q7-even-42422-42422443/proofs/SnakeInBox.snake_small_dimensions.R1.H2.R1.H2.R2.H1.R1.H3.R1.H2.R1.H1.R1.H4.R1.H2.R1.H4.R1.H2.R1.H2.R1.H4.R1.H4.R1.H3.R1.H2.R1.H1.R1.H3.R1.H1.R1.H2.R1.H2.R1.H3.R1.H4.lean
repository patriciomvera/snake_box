import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522871) (lf 9003001993354556440618) (lf 57349)) (node (lf 1564833) (lf 1135001672419213336) (lf 1564833) (lf 1564833)) (node (lf 1564847) (lf 8265123229802647207990) (lf 1564847) (lf 1564847)) (node (lf 13282196222757367775272) (lf 8560136001704948105224) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 79791760605869320014209028) (lf 3178857) (lf 1098999267706437724) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 9297996768450533867548) (lf 57727112241189) (lf 57727112241189)) (node (lf 1843407) (lf 891789698409218060) (lf 1843407) (lf 1843407)) (node (lf 139104664576213) (lf 909828289194442764) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82208726765350394861289480) (lf 837765199141748782) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 846771849111306380) (lf 9298086847040151207976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16644751572) (lf 12819300400) (lf 16644751572) (lf 16644751572)) (node (lf 68727732084845) (lf 846777894948012052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1261021641035644936) (lf 8264925050528321617936) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802102669463) (lf 8265096202707324796972) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 9002812838871671652388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3342663) (lf 909830483788398640) (lf 872488965)) (node (lf 6509830169) (lf 102259413696536) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 1135026961187029064) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 1044909887589253128) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3449251) (lf 1098981670956924988) (lf 10403029131)) (node (lf 128104447385737) (lf 6420241649148895789096) (lf 128104447385737) (lf 128104447385737)) (node (lf 118211795902611) (lf 909832138022010900) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 8117477196528920117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 963849490866044944) (lf 3422724115) (lf 3422724115)) (node (lf 855780147877691534) (lf 783720896652492844) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675210) (lf 1098983324385181746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719037) (lf 8117459186528457113620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698127515) (lf 954842291477479440) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 1008901980485484590) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 8559955857719852957704) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 9002902910864219226148) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3277139) (lf 120953527566384) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 7600815248872875294748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 180326886875144) (lf 630578720997998600) (lf 180326886875144) (lf 180326886875144)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020136461) (lf 3506559) (lf 1098989367538319434) (lf 3020136461)) (node (lf 129205167055019) (lf 7895990182247599030312) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804051) (lf 909832139095752740) (lf 14832804051) (lf 14832804051)) (node (lf 1693423836756623464) (lf 6936714443421567451156) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 29139004497941) (lf 6420223621556246741008) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439284441139) (lf 981879282806980652) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057749) (lf 111063493083210) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093889000144529899614) (lf 747687701318516772) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85837127663781805736280084) (lf 9150548910053085855760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 8265096203806836424750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 828753600028393480) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 891803990382477350) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 8560235103986494619698) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 9150359765465805717532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 990866691188293640) (lf 7315480589) (lf 7315480589)) (node (lf 16846315731) (lf 9002758782482003574796) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 774711497837576227) (lf 3154255887) (lf 3154255887)) (node (lf 59926403964941) (lf 837761894499958824) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672326) (lf 945860936248999974) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615723) (lf 101165002260500) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 774698305577123856) (lf 1677910035) (lf 1677910035)) (node (lf 64324987412501) (lf 8043618180232095678508) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103322218709) (lf 127556167499880) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067553) (lf 846766893926055972) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939732) (lf 954855485616750616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33538661785629) (lf 138546787188788) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 1044909887320358920) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 1098969576329019430) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 990889780730806320) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 95662343831576) (lf 1564827) (lf 1564827)) (node (lf 175930450870304) (lf 8265096210403906191418) (lf 175930450870304) (lf 175930450870304)) (node (lf 16712016101) (lf 8117459179931387346952) (lf 16712016101) (lf 16712016101))) (node (node (lf 79174032212100) (lf 3342697) (lf 9002902924058358759484) (lf 79174032212100)) (node (lf 26940786647049) (lf 1008892084880998428) (lf 26940786647049) (lf 26940786647049)) (node (lf 15034073232) (lf 1044940126306500620) (lf 15034073232) (lf 15034073232)) (node (lf 139104664461525) (lf 1098979473544347660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244966473436872712) (lf 136350381572148) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 103365704188044) (lf 9150539916047970631720) (lf 103365704188044) (lf 103365704188044)) (node (lf 51133398278219) (lf 115461539381296) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 990893083024130068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946378259) (lf 837748699420852240) (lf 1946378259) (lf 1946378259)) (node (lf 7010591510958326464662) (lf 9298122878036193493036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 630578721870413832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 1044936279626416164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1098981670956531760) (lf 2483134469)) (node (lf 10805813393) (lf 123151745351704) (lf 10805813393) (lf 10805813393)) (node (lf 56630687883271) (lf 8043744299713359953998) (lf 56630687883271) (lf 56630687883271)) (node (lf 8389501029) (lf 6124985642184786214924) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 3219847) (lf 9003002008747719229510) (lf 13624270987)) (node (lf 1044928033423917192) (lf 774711499716657192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1089988771796639890) (lf 990873288258060308) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16712130743) (lf 8560235083095773691916) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 6198808649475800924176) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 7600842279266732589100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956382669815962) (lf 945864779774967878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345000124) (lf 8560199058696801173524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 1116971880478736400) (lf 14698111115) (lf 14698111115)) (node (lf 11585104750433446281242) (lf 837765193034842158) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990887) (lf 6272631650169745866760) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 909817291930681380) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 134148204101680) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 8264898035527627112476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302214667) (lf 860277697908342792) (lf 5302214667) (lf 5302214667)) (node (lf 2105577) (lf 6567779557548658819084) (lf 2105577) (lf 2105577))) (node (node (lf 95118293049483) (lf 774698305241579536) (lf 1044950569519480914) (lf 95118293049483)) (node (lf 8633913990596238000266) (lf 9297942731852075089960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832804051) (lf 990882084351082532) (lf 14832804051) (lf 14832804051)) (node (lf 136905775456441) (lf 8117306064141126238228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801187861) (lf 756683907067609104) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816619585683) (lf 6863008545114027376684) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057693) (lf 1098989367538212938) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 8117315080136474017828) (lf 2105567) (lf 2105567))) (node (node (lf 86322065875085) (lf 9150593946049359642640) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124077) (lf 9298167915131978907694) (lf 4094124077) (lf 4094124077)) (node (lf 2007269) (lf 747672312182259720) (lf 2007269) (lf 2007269)) (node (lf 3440927) (lf 1044936279760633894) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 9003056040948131495986) (lf 13745036271623)) (node (lf 127005338443943) (lf 7600842270470639566876) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495254456089526284) (lf 74774039224328) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 2007157) (lf 8560054939110678544396) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 783720904101576748) (lf 5301985295) (lf 5301985295)) (node (lf 33538393350157) (lf 9150422822457658785832) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134423) (lf 105014501408806) (lf 14430134423) (lf 14430134423)) (node (lf 8255135803) (lf 990873288056373268) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659591) (lf 8043555114444149587984) (lf 5838659591) (lf 5838659591)) (node (lf 64324987297813) (lf 954857684640268332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135030266232520916) (lf 1099005867393450088) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056865) (lf 990882084149395492) (lf 1056865) (lf 1056865))) (node (node (lf 270363) (lf 1116985074618007576) (lf 270363) (lf 270363)) (node (lf 103916399599773) (lf 1008922871206674484) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 7748434226463977652232) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 1044928579018031146) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 108863999754288) (lf 1335429)) (node (lf 1826959) (lf 981880382318559256) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 1135020364117164104) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 909801898767892488) (lf 1925227) (lf 1925227))) (node (node (lf 92368641532036) (lf 3482023) (lf 8117513251714218213436) (lf 92368641532036)) (node (lf 101716168335525) (lf 9298086840443081441308) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033483997203) (lf 1098955282677751820) (lf 50033483997203) (lf 50033483997203)) (node (lf 1135043461982748884) (lf 846753703007846412) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731956873) (lf 123151745351747) (lf 9731956873) (lf 9731956873)) (node (lf 61026049810471) (lf 9150548923247225389096) (lf 61026049810471) (lf 61026049810471)) (node (lf 104575551798932480008470554) (lf 134153237332016) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 7305757411287486660628) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959644179) (lf 963849490866274320) (lf 3959644179) (lf 3959644179)) (node (lf 9076653868811560468630) (lf 9150593961442522431532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2105569) (lf 6272559592575707807752) (lf 2105569) (lf 2105569)) (node (lf 3211529) (lf 7453331372673524531236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 108858899480624) (lf 11074084997)) (node (lf 319523) (lf 1008922871206674456) (lf 319523) (lf 319523)) (node (lf 98531217821735768159698950) (lf 8265123246295321624660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 828743704692031500) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 8560235117180634153034) (lf 7453250302387237781643)) (node (lf 90068884478223274941366282) (lf 8043555127638289121320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 81371108990996) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 990868891083964428) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 6862891436130552741904) (lf 12013723795) (lf 12013723795)) (node (lf 3288719401) (lf 9150368781461153497132) (lf 3288719401) (lf 3288719401)) (node (lf 53332555816989) (lf 108864469827654) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 945837292856688660) (lf 1056891) (lf 1056891))) (node (node (lf 15944730714125) (lf 9298086833846011674640) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393267) (lf 954858784151896110) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990819) (lf 6936714436824497684488) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 8560280132286187012132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79187223900077411688054791) (lf 3473751) (lf 7748524321546269409330) (lf 79187223900077411688054791)) (node (lf 1026915284316102818) (lf 774704901304713244) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 129207314800843) (lf 860280996443275272) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 7453223273088327909388) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049477) (lf 927831143100301328) (lf 1098999263142969436) (lf 95118293049477)) (node (lf 33538393350187) (lf 954855485616848936) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832803989) (lf 90167202013220) (lf 14832803989) (lf 14832803989)) (node (lf 16712114361) (lf 8560036929110215540756) (lf 16712114361) (lf 16712114361))) (node (node (lf 83418980840616371656237060) (lf 8043537100045640073232) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1089971177395601554) (lf 7896026213243641315372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369885) (lf 1044950569250971730) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 765702099828031524) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638221) (lf 774704900767711256) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860085) (lf 102259413696564) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449944167) (lf 765686710691774472) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 8117477210822571278374) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852209157) (lf 3514795) (lf 1098981675520393276) (lf 40133852209157)) (node (lf 6715398561535624495238) (lf 837755296490618908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339945998) (lf 860268902083624972) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528305913909) (lf 846753699786522636) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 927836092177694764) (lf 11745222795) (lf 11745222795)) (node (lf 59927477723173) (lf 963862685005971496) (lf 59927477723173) (lf 59927477723173)) (node (lf 9076798001593970114710) (lf 891817740988891178) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 828760197903564820) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 783705503489703952) (lf 12282159239) (lf 12282159239)) (node (lf 1396180759362289702) (lf 1116987273641525292) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1135030266232471708) (lf 5460866824533992112136) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105593) (lf 828760198977306660) (lf 2105593) (lf 2105593))) (node (node (lf 221207) (lf 819749693805658136) (lf 221207) (lf 221207)) (node (lf 103916332482716) (lf 1117010363385823284) (lf 103916332482716) (lf 103916332482716)) (node (lf 1908841) (lf 909828288926007304) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 101166479147050) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 127555697705008) (lf 1204363)) (node (lf 270365) (lf 4832264216) (lf 270365) (lf 270365)) (node (lf 1736836) (lf 1135023662652096584) (lf 1736836) (lf 1736836)) (node (lf 16040943819) (lf 9002956938666584981512) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3342709) (lf 990895279363031100) (lf 5033287691)) (node (lf 128105521160359) (lf 8265105201110486532124) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020455122562727954) (lf 105013292957716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 783705503086870544) (lf 10805715081) (lf 10805715081)) (node (lf 11142328842320922066958) (lf 9298140890235679752232) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 138003542139091) (lf 945860937054306354) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 8560136008302017871892) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85232590957988797898440714) (lf 837748700360425488) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16644513974) (lf 837765192095268910) (lf 16644513974) (lf 16644513974)) (node (lf 942183) (lf 6936642379230459625480) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 9002857874867945439268) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155205) (lf 3539279) (lf 990907372917112880) (lf 1155205)) (node (lf 1368227) (lf 6420223628153316507676) (lf 1368227) (lf 1368227)) (node (lf 126457663250566) (lf 9150593986731289870426) (lf 126457663250566) (lf 126457663250566)) (node (lf 1958119) (lf 7748299120674179547148) (lf 1958119) (lf 1958119))) (node (node (lf 1140957189) (lf 3383707) (lf 990902975944425546) (lf 1140957189)) (node (lf 129204361732267) (lf 783718697629237288) (lf 129204361732267) (lf 129204361732267)) (node (lf 1531287651155091538) (lf 105014366699556) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 66528440393833) (lf 1098955282677858316) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161436819) (lf 8264843985735028801552) (lf 14161436819) (lf 14161436819)) (node (lf 3288702993) (lf 94562832252972) (lf 3288702993) (lf 3288702993)) (node (lf 8389369947) (lf 945866978798223434) (lf 8389369947) (lf 8389369947)) (node (lf 1007735) (lf 1044916484659019796) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 9150539902853831098384) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109995) (lf 1116988373153153070) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 9003056033251550101540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8117477217419641045042) (lf 13355786375)) (node (lf 1368103) (lf 7600833263271384809500) (lf 1368103) (lf 1368103)) (node (lf 128656686538890) (lf 909832137216704520) (lf 128656686538890) (lf 128656686538890)) (node (lf 16846332147) (lf 738667311950757900) (lf 16846332147) (lf 16846332147))) (node (node (lf 774704907278172292) (lf 774708756574732316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 24741897609229) (lf 1116985074618105896) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482325) (lf 860285396503117862) (lf 16443482325) (lf 16443482325)) (node (lf 16712016057) (lf 6936741465019331723284) (lf 16712016057) (lf 16712016057))) (node (node (lf 116558702747794) (lf 6420241635954756255760) (lf 116558702747794) (lf 116558702747794)) (node (lf 33538661834773) (lf 9297978762848117375020) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709890977949) (lf 1044956072647655516) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 8560054952304818077732) (lf 1958079) (lf 1958079))) (node (node (lf 121508719730837) (lf 774711497837576216) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107765) (lf 116553870278708) (lf 8389107765) (lf 8389107765)) (node (lf 7449927751) (lf 846751500763267080) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 990883184735125542) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 1098989372101787722) (lf 40134926082057)) (node (lf 8486322024707295297670) (lf 1116978477548339228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893197967) (lf 860280996711710732) (lf 13893197967) (lf 13893197967)) (node (lf 112434528969722038816768052) (lf 1044912086343614476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 1116987273641295907) (lf 13892968591) (lf 13892968591)) (node (lf 103915460059301) (lf 1134999473396187176) (lf 103915460059301) (lf 103915460059301)) (node (lf 16711950549) (lf 105014769844266) (lf 16711950549) (lf 16711950549)) (node (lf 16846250171) (lf 8117369114535909539860) (lf 16846250171) (lf 16846250171))) (node (node (lf 13745439023113) (lf 7600842263873569800208) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 8265069181109560524844) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 630578717843881992) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 7748434241857140441124) (lf 3187075) (lf 3187075))) (node (node (lf 10551960966120767406094) (lf 963864884028997656) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1135011022429847708) (lf 1117015860944044084) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66527500509225) (lf 101164197445640) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 9002920928561263624234) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 1044928579286925354) (lf 155653)) (node (lf 1826977) (lf 95661001654296) (lf 1826977) (lf 1826977)) (node (lf 8657543217) (lf 9298167919530025418806) (lf 8657543217) (lf 8657543217)) (node (lf 13282196222757233557544) (lf 846751503984590856) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 92918464454791) (lf 3211625) (lf 1099005864776204392) (lf 92918464454791)) (node (lf 26940786663433) (lf 927827290380369948) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101190289) (lf 909832137485139980) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028069) (lf 990893082487259148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035172900632860393480) (lf 1008901984982138926) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103365704237220) (lf 7896161319033439420456) (lf 103365704237220) (lf 103365704237220)) (node (lf 16644833494) (lf 105015977410608) (lf 16644833494) (lf 16644833494)) (node (lf 68727732084829) (lf 891813891221798932) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1261025489527685128) (lf 9150368766067990708240) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 7748263089678137262088) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 846777896021753892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3424585) (lf 990895278289027120) (lf 1409359877)) (node (lf 270353) (lf 113254932742168) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 1117015860944044104) (lf 47834058006599) (lf 47834058006599)) (node (lf 1126030764498567338) (lf 9003056017858387312648) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476770955) (lf 3506553) (lf 9002920943954426413126) (lf 11476770955)) (node (lf 128105521160329) (lf 774711498374479912) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361361107) (lf 909808494965243924) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 8560199054298754662412) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 1008885487810838544) (lf 5570207763) (lf 5570207763)) (node (lf 1071961176664260774) (lf 6715398563727063498796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191345281055680184474) (lf 1098981670956818492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 891794097328144404) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 963849490866438160) (lf 12550627475) (lf 12550627475)) (node (lf 67624059232307) (lf 1116988373152989230) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 666607518889443336) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7748542328248197529636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 1098999263142838320) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 7822176177757792567324) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 860268901815189512) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 8560280157574954451026) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 8043564134837543878696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1745107) (lf 909817291058266148) (lf 1745107) (lf 1745107)) (node (lf 1693423836756607080) (lf 7305649324896429572116) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 46731190542357) (lf 756683905725431824) (lf 46731190542357) (lf 46731190542357)) (node (lf 63225878437907) (lf 1008900880973856812) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332555767837) (lf 111057922941002) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 828753601907441700) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 9298122862643030704144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 8265105211006091182126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 6936723444023752441864) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1044926379994775590) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 8560280139982768406578) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 9297933718055750565916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628045) (lf 1004423672310235144) (lf 7315628045) (lf 7315628045)) (node (lf 16846315699) (lf 765688905688498188) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 774711505823563816) (lf 5301739535) (lf 5301739535)) (node (lf 33538393350181) (lf 7896044225443127574568) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 945847187588923430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615707) (lf 846758097833033748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 7600833256674315042832) (lf 1677910023) (lf 1677910023)) (node (lf 33538661720085) (lf 8264979109117012951084) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890928797) (lf 127550597431391) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056893) (lf 891802890870849572) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615939724) (lf 963862685005709336) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810925) (lf 1008919572671742004) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 74774038839304) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 101166478655530) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1044932977064558640) (lf 1106053)) (node (lf 1826971) (lf 927837185984806936) (lf 1826971) (lf 1826971)) (node (lf 1441222253529661472) (lf 954876376337989704) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15638241449) (lf 891787500258377736) (lf 15638241449) (lf 15638241449))) (node (node (lf 756683911430455428) (lf 3244397) (lf 7748542341442337062972) (lf 756683911430455428)) (node (lf 57727649128485) (lf 1116978477548503068) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 1044912086343999500) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 7748479264659274694668) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035244966473436856328) (lf 136347495456820) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1433647) (lf 9298113868637915480104) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 120959097602096) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 1044936278552674324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378251) (lf 79169669464080) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651925158) (lf 8265123224305089069100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 9002641686692668473352) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408135) (lf 101166076493860) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 909835981346619440) (lf 2483200005)) (node (lf 15100813469) (lf 136347495497752) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 9298122896727891165262) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389500973) (lf 6272559594774731063308) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 3375485) (lf 1044943972449714246) (lf 11476885643)) (node (lf 1044936279962468488) (lf 7600833269868454576168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089990970819895442) (lf 1044940126843371540) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16577880279) (lf 945832894810177548) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 6346382602065745772560) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 7822203208151649861676) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 990900782491205702) (lf 1810525) (lf 1810525)) (node (lf 1153060609606779068) (lf 909808495837659156) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 1134986279256653840) (lf 14698373275) (lf 14698373275)) (node (lf 11585104750433446215706) (lf 8264979110216524578862) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892515) (lf 738665108900970504) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 9002920925262728740900) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 990893085037396018) (lf 2617368583)) (node (lf 95119098552453) (lf 9150341751067296202780) (lf 95119098552453) (lf 95119098552453)) (node (lf 7181393995) (lf 738665112055087112) (lf 7181393995) (lf 7181393995)) (node (lf 17181819112) (lf 828752500785184780) (lf 17181819112) (lf 17181819112))) (node (node (lf 86321394720901) (lf 783715955024183312) (lf 1098993765584830546) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 837761893560385576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319253) (lf 1044940127917113380) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130745) (lf 8560027921910960783380) (lf 16712130745) (lf 16712130745))) (node (node (lf 83418980840616371656237074) (lf 7600815242275805528080) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 133603213631667) (lf 819749695013699628) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369941) (lf 1099000918181838922) (lf 8389369941) (lf 8389369941)) (node (lf 2105535) (lf 8560036937906308562980) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 9298167898639304491024) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 9298276001523035996206) (lf 4094124061) (lf 4094124061)) (node (lf 16443547813) (lf 9002758780282980319240) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 8117414160427787976742) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338247) (lf 3440993) (lf 1098976173398786098) (lf 40133315338247)) (node (lf 100616656707719) (lf 8264925057125391384604) (lf 100616656707719) (lf 100616656707719)) (node (lf 182526178721804) (lf 1098983321566609416) (lf 182526178721804) (lf 182526178721804)) (node (lf 68727597867123) (lf 765688909715030028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 94568939159596) (lf 9731956875) (lf 9731956875)) (node (lf 59927477755949) (lf 9297996775047603634216) (lf 59927477755949) (lf 59927477755949)) (node (lf 16577650887) (lf 1098983323579875366) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 1044916484390125588) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 8264916043329066860560) (lf 5838921751) (lf 5838921751)) (node (lf 11363716799950764785684) (lf 963864884029227052) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1008927827197329564) (lf 134153237332076) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17249050873) (lf 1044925280483147812) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 1134999473395925016) (lf 270359) (lf 270359)) (node (lf 139100906021037) (lf 1117009263874179124) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781959) (lf 8117369107938839773192) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 93465736511530) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 111063023042608) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1008901980485435416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 981901273039798344) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 9002920909869565952008) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3178869) (lf 8560235109484052758588) (lf 2885787659)) (node (lf 92919941079177) (lf 8043735265026314502172) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222141603906) (lf 860277698713649172) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 9002857861673805905932) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 702640708586242064) (lf 88520417976457) (lf 88520417976457)) (node (lf 11142049619144025096206) (lf 9298122875837170237480) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 104576584825608357357895706) (lf 134148203995184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 7453331363877431509012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107127827) (lf 1008885487811067920) (lf 6107127827) (lf 6107127827)) (node (lf 136901614297257) (lf 9298167914032467279916) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843361) (lf 666607514862911496) (lf 1843361) (lf 1843361)) (node (lf 3293449) (lf 8117414159328276348964) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122437) (lf 3440975) (lf 945866977925742640) (lf 1122437)) (node (lf 352291) (lf 1008923970718318616) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 9298140914424935563348) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 6936642381429482881036) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3506557) (lf 945866979670638666) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 8264916056523206393896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 1098983322371915796) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 9003001976861882023948) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 702640711539064848) (lf 14161207443) (lf 14161207443)) (node (lf 3288719377) (lf 9297942734051098345516) (lf 3288719377) (lf 3288719377)) (node (lf 6241869909) (lf 108858899685446) (lf 6241869909) (lf 6241869909)) (node (lf 1056887) (lf 8560280123490093989908) (lf 1056887) (lf 1056887))) (node (node (lf 33537051025429) (lf 7896161305839299887120) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 963865983540854830) (lf 103916399583387) (lf 103916399583387)) (node (lf 1089999768121016482) (lf 7305649318299359805448) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522841) (lf 990882085223497764) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 8117459203021131530290) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 6715389547731715719196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 120410416439435) (lf 105012487651336) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986896979) (lf 7748371178268217606156) (lf 7986896979) (lf 7986896979))) (node (node (lf 702640716170477700) (lf 1134996725959720976) (lf 1099005860212736104) (lf 702640716170477700)) (node (lf 26941055131661) (lf 963862685005807656) (lf 26941055131661) (lf 26941055131661)) (node (lf 2007253) (lf 1098983323445657636) (lf 2007253) (lf 2007253)) (node (lf 17249018089) (lf 747678909252026388) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108525670547) (lf 8264898028930557345808) (lf 117108525670547) (lf 117108525670547)) (node (lf 1089973376418857106) (lf 8043600165833586163756) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 105181121531399715726983196) (lf 115455969452114) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2023663) (lf 828755800930730020) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682637) (lf 783712100156669976) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 1116994970222805044) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986815079) (lf 9002776794681489833992) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 9002920926362240368678) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 990900782021443654) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 85766739230748) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339913230) (lf 666609717040283660) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329169461) (lf 891789696731316236) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 954857689941966892) (lf 13892706443) (lf 13892706443)) (node (lf 59926403915789) (lf 981877083783888936) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101255893) (lf 909832139498405930) (lf 15101255893) (lf 15101255893)) (node (lf 16846315739) (lf 6936777493816350752788) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 6715398548333900709904) (lf 14429642887) (lf 14429642887)) (node (lf 1396180759362289686) (lf 1135001672419442732) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794719) (lf 6051162634893771505672) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 6936777502612443775012) (lf 17249018081) (lf 17249018081))) (node (node (lf 221199) (lf 94562832187416) (lf 221199) (lf 221199)) (node (lf 138551150198956) (lf 1008926169741606964) (lf 138551150198956) (lf 138551150198956)) (node (lf 66527500755017) (lf 945857085945036808) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162419) (lf 846770195682263082) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 12348915760) (lf 1335435)) (node (lf 6509830173) (lf 123151745187864) (lf 6509830173) (lf 6509830173)) (node (lf 1867908) (lf 1008923970718318664) (lf 1867908) (lf 1867908)) (node (lf 16040943787) (lf 8560280116893024223240) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033385995) (lf 3252619) (lf 9003002003250161090620) (lf 5033385995)) (node (lf 128104447402121) (lf 8265123215508996046876) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222074355730) (lf 860285395295158292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 891789699281633292) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 79168327057424) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 96218744414351) (lf 9150593959243499175976) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439131) (lf 990896933328093234) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 846758101054357524) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 7896044212248988041232) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 95662343880750) (lf 136351858475176) (lf 136351858475176)) (node (lf 942187) (lf 7305577260705321746440) (lf 942187) (lf 942187)) (node (lf 3408145) (lf 7453376408669798318116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 1044950569250865200) (lf 11074183301)) (node (lf 1400995) (lf 756690502795198492) (lf 1400995) (lf 1400995)) (node (lf 126458200121478) (lf 9298167939321234718810) (lf 126458200121478) (lf 126458200121478)) (node (lf 1958095) (lf 8117234002149041668108) (lf 1958095) (lf 1958095))) (node (node (lf 24740957921293) (lf 3408255) (lf 9003002010946742485066) (lf 24740957921293)) (node (lf 102815948431499) (lf 6862972514117985091624) (lf 102815948431499) (lf 102815948431499)) (node (lf 1531274456545771540) (lf 860285396368900132) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 70926621122665) (lf 738671705970737172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 7748434236364146507923) (lf 9150287701274697891856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288670225) (lf 927836086473228332) (lf 3288670225) (lf 3288670225)) (node (lf 6241869853) (lf 990902975072010314) (lf 6241869853) (lf 6241869853)) (node (lf 1007727) (lf 9003056024455457079316) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 9298113855443775946768) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 1135002771931070510) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 738665112927502344) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 1098968476817391652) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 8560199075189475590194) (lf 11208351879)) (node (lf 30239724216359) (lf 7822194192156302082076) (lf 30239724216359) (lf 30239724216359)) (node (lf 128657491845258) (lf 909801897895477256) (lf 128657491845258) (lf 128657491845258)) (node (lf 16443662547) (lf 9002749775282748817420) (lf 16443662547) (lf 16443662547))) (node (node (lf 774704907479523460) (lf 783712100156727324) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 59926403964965) (lf 1134999473396023336) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832803989) (lf 105015709843494) (lf 14832803989) (lf 14832803989)) (node (lf 9445854497302812360888) (lf 8560054943508725055508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 116558232961156) (lf 774698304234946576) (lf 116558232961156) (lf 116558232961156)) (node (lf 64325524299827) (lf 837764093523214380) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103053766869) (lf 1044956066809110620) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 765702103854563364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 783718697226534936) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094009373) (lf 119852807815220) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 909801896485978120) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 9003001991155533185062) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79790579942186610048679940) (lf 3260771) (lf 990907379091210322) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 1134992876326256668) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 105012756086796) (lf 16040714439) (lf 16040714439)) (node (lf 112434676543674628493180980) (lf 76973062094860) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 1116987276527599660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 95119232770189) (lf 7896134297435675148328) (lf 95119232770189) (lf 95119232770189)) (node (lf 136354475983060) (lf 1098983323848310826) (lf 136354475983060) (lf 136354475983060)) (node (lf 16846119099) (lf 8560090972305744085012) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143619751945) (lf 7822203192758487072784) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669491) (lf 9150512896649229615148) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843423) (lf 828739306377019400) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8117369123332002562084) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 981879282806915096) (lf 1319067) (lf 1319067)) (node (lf 138551150084252) (lf 1135030259721961524) (lf 138551150084252) (lf 138551150084252)) (node (lf 13282196222757368004648) (lf 1098979473275912200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359031) (lf 945849387484594218) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 9003056036550084984874) (lf 155655)) (node (lf 1269911) (lf 819750793317302296) (lf 1269911) (lf 1269911)) (node (lf 175925887369248) (lf 1008908577555415098) (lf 175925887369248) (lf 175925887369248)) (node (lf 16712016103) (lf 9002857859474782650376) (lf 16712016103) (lf 16712016103))) (node (node (lf 92918464454789) (lf 3260777) (lf 134152767570028) (lf 92918464454789)) (node (lf 57727649128487) (lf 954848888547246108) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695889) (lf 1004413776973873164) (lf 1695889) (lf 1695889)) (node (lf 139104933028053) (lf 1044936278015803404) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10035244958226898321416) (lf 116553870114851) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 95119165653132) (lf 8043735271623384268840) (lf 95119165653132) (lf 95119165653132)) (node (lf 16644833492) (lf 108864469516336) (lf 16644833492) (lf 16644833492)) (node (lf 70926889558125) (lf 909828289731313684) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1261025489527668744) (lf 9297942718657935556624) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135801968418983) (lf 9298113870836938735660) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 8117197971152999383048) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293443) (lf 909828290805055524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 1044938474622779440) (lf 2483101701)) (node (lf 6509830161) (lf 116553870278680) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 1135030259721961544) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389501035) (lf 1098953083654602760) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624254603) (lf 3539321) (lf 8560235114981610897478) (lf 13624254603)) (node (lf 828755251310133384) (lf 6715389554328785485864) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605361377491) (lf 1004413777510744084) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 9002920912068589207564) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570256915) (lf 1116971880478343184) (lf 5570256915) (lf 5570256915)) (node (lf 1071961176664260750) (lf 6862972516317008347180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675162) (lf 909835989198389318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 9002902902068126203924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 981863889644355600) (lf 14698111123) (lf 14698111123)) (node (lf 11584825526706189451290) (lf 1135002771930906670) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1876131) (lf 9002677715489687502856) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 8117477209723059650596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 127550597431344) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 7895963154052764991516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 666607518017028104) (lf 6107553867) (lf 6107553867)) (node (lf 16040714415) (lf 6272631652368769122316) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 774698303698001936) (lf 990907373990936658) (lf 86321394720907)) (node (lf 8633913991695816810658) (lf 8264925063722461151272) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416787) (lf 945846088077295652) (lf 16443416787) (lf 16443416787)) (node (lf 16712130805) (lf 7453223277486374420500) (lf 16712130805) (lf 16712130805))) (node (node (lf 29138736029701) (lf 6715371526736136437776) (lf 29138736029701) (lf 29138736029701)) (node (lf 92487031301390908245950482) (lf 1116987273641361452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389402717) (lf 122609103372362) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 6936723459416915230756) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 8265123208911926280208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 8265123225404600696878) (lf 1548349) (lf 1548349)) (node (lf 1908965) (lf 8117315064743311228936) (lf 1908965) (lf 1908965)) (node (lf 3359007) (lf 9002812839971183280166) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 990889781804892210) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 783712100559470620) (lf 100617059377319) (lf 100617059377319)) (node (lf 182526178721866) (lf 1044940126038065160) (lf 182526178721866) (lf 182526178721866)) (node (lf 16309182643) (lf 6936741460621285212172) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239499) (lf 774711499381112872) (lf 3154239499) (lf 3154239499)) (node (lf 26941055082509) (lf 8043618178033072422952) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248573974) (lf 990896932522786854) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 891794094777827348) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 7822194185559232315408) (lf 3691192343) (lf 3691192343)) (node (lf 64325524299813) (lf 9150422824656682041388) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218653) (lf 1099005865245966440) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 909817289648767012) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414155484147122316) (lf 981877083783626776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570810909) (lf 1117005965339246644) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1098953083654111240) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 846770192460939306) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1098976173398310960) (lf 1138821)) (node (lf 1237135) (lf 954858784151683096) (lf 1237135) (lf 1237135)) (node (lf 175930450772000) (lf 1008919572671742024) (lf 175930450772000) (lf 175930450772000)) (node (lf 16712016041) (lf 7748542312855034740744) (lf 16712016041) (lf 16712016041))) (node (node (lf 92368171745412) (lf 3260781) (lf 8117477222917199183932) (lf 92368171745412)) (node (lf 57727112224777) (lf 1134992876326420508) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 76973062479884) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 8117414146134136815628) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79724190736521) (lf 116553870278691) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189349415) (lf 8043744278822639026216) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033349713947) (lf 127556167467056) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 101165002752020) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 927820693310439440) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 9150566939844758159404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 6051198663690790535176) (lf 1843421) (lf 1843421)) (node (lf 3457287) (lf 1098979475154960420) (lf 3457287) (lf 3457287)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 945864778902454320) (lf 9463472261)) (node (lf 123156108116112) (lf 138546787188760) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217785703672605851654) (lf 9298167932724164952142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 666609713886167052) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624369291) (lf 3391869) (lf 1098987168515063878) (lf 13624369291)) (node (lf 1044936279962452104) (lf 7822194198753371848744) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1089990970954113170) (lf 1044916484390510612) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880247) (lf 9002956940865608237068) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 6420169578360718196752) (lf 12013707411) (lf 12013707411)) (node (lf 3288719405) (lf 7895990184446622285868) (lf 3288719405) (lf 3288719405)) (node (lf 6510321755) (lf 990900776048754758) (lf 6510321755) (lf 6510321755)) (node (lf 1139548161054572732) (lf 9002920916466635718676) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8043618171440365453450) (lf 7822347307946563190800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916399648939) (lf 9150422825756193669166) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 6567779555349635563528) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 8117513238520078680100) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 9002857882564526833714) (lf 4764852231)) (node (lf 125905692598437) (lf 9297915703657241051164) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521035) (lf 1004392885984198664) (lf 6107521035) (lf 6107521035)) (node (lf 1990771) (lf 6936714439023520940044) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743109) (lf 89619861766160) (lf 1044956067077619804) (lf 95117487743109)) (node (lf 1417261) (lf 92363808997416) (lf 1417261) (lf 1417261)) (node (lf 1810645) (lf 1044925280483532836) (lf 1810645) (lf 1810645)) (node (lf 16712114409) (lf 738671709997269012) (lf 16712114409) (lf 16712114409))) (node (node (lf 83418980840614172431630340) (lf 7822176171160722800656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 837769598262853778) (lf 7600878308063751618604) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241820701) (lf 990907373118521426) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 747687705345048612) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 9298275985030361579536) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107771) (lf 1008906378532012084) (lf 8389107771) (lf 8389107771)) (node (lf 1876133) (lf 765686706665242632) (lf 1876133) (lf 1876133)) (node (lf 3522847) (lf 8560136018197622521894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666164743) (lf 3473761) (lf 990895284463304764) (lf 22541666164743)) (node (lf 100617059360903) (lf 9150368772665060474908) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 1098953083654496264) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 9002776796880513089548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 819749701120606252) (lf 9731956871) (lf 9731956871)) (node (lf 59926672416781) (lf 927833887450136616) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036119) (lf 105014769352746) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 81371108605972) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 9150359758868735950864) (lf 12282159251) (lf 12282159251)) (node (lf 11363716799950764670996) (lf 981879282807144492) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1135030266232520860) (lf 134148204101727) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105597) (lf 90167201628196) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 783720896249823256) (lf 270351) (lf 270351)) (node (lf 139100906021021) (lf 1135023662652096564) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 9002812823478508863496) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8117369126630537445418) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 115461069619248) (lf 1204359)) (node (lf 2214830105) (lf 1116988373152940056) (lf 2214830105) (lf 2214830105)) (node (lf 15369674885) (lf 1008922871206674504) (lf 15369674885) (lf 15369674885)) (node (lf 7315742763) (lf 8117513223126915891208) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3277173) (lf 945859283089244220) (lf 5033271307)) (node (lf 128104447402149) (lf 8265096193911231774748) (lf 128104447402149) (lf 128104447402149)) (node (lf 102157552558725185994768402) (lf 860278798225293332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147507) (lf 7453376395475658784780) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940489) (lf 756683904919994384) (lf 9731940489) (lf 9731940489)) (node (lf 11142328842871013457934) (lf 8265123222106065813544) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 104576584825607806998102042) (lf 891817741525762098) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852565098911132447113276) (lf 7748479269057321205780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107127819) (lf 1116971880478572560) (lf 6107127819) (lf 6107127819)) (node (lf 12416630952) (lf 9298276000423524368428) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 6567707497755597504520) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 8560136017098110894116) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 990902974870536240) (lf 10000375941)) (node (lf 417827) (lf 1008926169741606936) (lf 417827) (lf 417827)) (node (lf 126458200178887) (lf 8265123247394833252438) (lf 126458200178887) (lf 126458200178887)) (node (lf 7449731119) (lf 7305577262904345001996) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 3539325) (lf 9002956974950468698186) (lf 1140957195)) (node (lf 102816082665643) (lf 9150359772062875484200) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158293) (lf 860278799299035172) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 1044912086612508684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 7600761199080276983824) (lf 12013756563) (lf 12013756563)) (node (lf 3288703017) (lf 819749693805723692) (lf 3288703017) (lf 3288703017)) (node (lf 68725718605909) (lf 1098987173548294214) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 990873289130475540) (lf 1056879) (lf 1056879))) (node (node (lf 18143888187405) (lf 8043735258429244735504) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001394393259) (lf 981880382318772270) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 7453223270889304653832) (lf 1876069) (lf 1876069)) (node (lf 3244315) (lf 9003001990056021557284) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 9002902918560800620594) (lf 10134560903)) (node (lf 1026913085091496068) (lf 6862963500321660567580) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128657491869899) (lf 860285394489851912) (lf 128657491869899) (lf 128657491869899)) (node (lf 7718199347) (lf 8117306059743079727116) (lf 7718199347) (lf 7718199347))) (node (node (lf 774698310208405636) (lf 94568939094040) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416811) (lf 981877083783725096) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745045) (lf 1098968476817285156) (lf 1745045) (lf 1745045)) (node (lf 141303956185273) (lf 765693303735009300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 9150341744470226436112) (lf 117108525670533) (lf 117108525670533)) (node (lf 8929061901273685835922) (lf 8264961094718503436332) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890978005) (lf 1098993770618060882) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023615) (lf 6936741473815424745508) (lf 2023615) (lf 2023615))) (node (node (lf 121508719763613) (lf 85766739034136) (lf 121508719763613) (lf 121508719763613)) (node (lf 4094074925) (lf 1135009369000722484) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 801715503818473480) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 945847188461338662) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 1098987173078532166) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 927827290380206108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198023) (lf 860277698176778252) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187077582389332) (lf 945832893065068556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 11745222791) (lf 11745222791)) (node (lf 59927477723149) (lf 1008898681950765096) (lf 59927477723149) (lf 59927477723149)) (node (lf 16711868629) (lf 990896932791222314) (lf 16711868629) (lf 16711868629)) (node (lf 16846315707) (lf 7305712375291212873748) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 6862972500923845558288) (lf 14429905047) (lf 14429905047)) (node (lf 1396180759362191382) (lf 7822347323339725979692) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 778331) (lf 6124949611188743929864) (lf 778331) (lf 778331)) (node (lf 2105569) (lf 7305712384087305895972) (lf 2105569) (lf 2105569))) (node (node (lf 188431) (lf 927836086473162776) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 1117012562409111604) (lf 138551150198940) (lf 138551150198940)) (node (lf 66527500754985) (lf 990893082218823688) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195187) (lf 891806191956049962) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 729663413244969092) (lf 3260743) (lf 134152767569968) (lf 729663413244969092)) (node (lf 2214797329) (lf 136347495333912) (lf 2214797329) (lf 2214797329)) (node (lf 15302557828) (lf 1008926169741606984) (lf 15302557828) (lf 15302557828)) (node (lf 16846250187) (lf 990866692060708872) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3375481) (lf 1044938474891575356) (lf 5033517067)) (node (lf 101716168319113) (lf 9298140883638609985564) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410953392339) (lf 891817739512496148) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896951) (lf 9002902897670079692812) (lf 7986896951) (lf 7986896951))) (node (node (lf 1204243) (lf 79169669234704) (lf 1204243) (lf 1204243)) (node (lf 131403384971431) (lf 9298167911833444024360) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139083) (lf 1044940128856637490) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 9002857866071852417044) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 8264979093723850162192) (lf 10537361547) (lf 10537361547)) (node (lf 136351858475176) (lf 954858784151732270) (lf 136351858475176) (lf 136351858475176)) (node (lf 106994141370981130044981282) (lf 7453151213295266594824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 8117459195324550135844) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1220741) (lf 3195219) (lf 115455969345584) (lf 1220741)) (node (lf 1466531) (lf 6862945485923151052828) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442438) (lf 12818571312) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1958063) (lf 8559955859918876213260) (lf 1958063) (lf 1958063))) (node (node (lf 1946296333) (lf 3441023) (lf 1044946171472969802) (lf 1946296333)) (node (lf 129205167038635) (lf 783718698971414568) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531287650685304852) (lf 891817740586237988) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1693423836756623476) (lf 6567779561946705330196) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1220629) (lf 9297861653864642740240) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 954857684640104492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 68725718605853) (lf 1044946177043005514) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 1098959680724369428) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 8043744265628499492880) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 8265069182209072152622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 9002749773083725561864) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 101166210220070) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 56627600613383) (lf 7895981168451274506268) (lf 56627600613383) (lf 56627600613383)) (node (lf 7315628107) (lf 945830694914506760) (lf 7315628107) (lf 7315628107)) (node (lf 16443662515) (lf 8117315066942334484492) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 783715955829489692) (lf 1171471) (lf 1171471)) (node (lf 33538124898317) (lf 819747495990444072) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416725) (lf 860290894061338662) (lf 16443416725) (lf 16443416725)) (node (lf 2056315) (lf 765693307761541140) (lf 2056315) (lf 2056315))) (node (node (lf 116558702747780) (lf 6715389541134645952528) (lf 116558702747780) (lf 116558702747780)) (node (lf 29140480991253) (lf 7600896322462261133356) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733455517) (lf 120953527591004) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 801730896981262372) (lf 2105473) (lf 2105473))) (node (node (lf 6936696433977169445004) (lf 92362466721816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107757) (lf 123151745351732) (lf 8389107757) (lf 8389107757)) (node (lf 6912794663) (lf 945830694041813000) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 1044926380263669798) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 1044956072177893468) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 8264961085922410414108) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165199) (lf 860285394758287372) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 1098955282677366796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 1116987273641484332) (lf 1187857) (lf 1187857)) (node (lf 103915460059277) (lf 8265069178910537269288) (lf 103915460059277) (lf 103915460059277)) (node (lf 15034138836) (lf 1098971775352168490) (lf 15034138836) (lf 15034138836)) (node (lf 9298289549712696230074) (lf 801722104780570644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330320810210796666888) (lf 7895990169053459496976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 101717107859607) (lf 9298086849239174463532) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827035) (lf 6936606350433440595976) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8560090981101837107236) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1008900880973791256) (lf 1319063) (lf 1319063)) (node (lf 1564859) (lf 1135043453861691444) (lf 1564859) (lf 1564859)) (node (lf 13282128667113555558440) (lf 7453331357280361742344) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424567) (lf 8560280135584721895466) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 1098971775352274986) (lf 155659)) (node (lf 1269903) (lf 837765192095219736) (lf 1269903) (lf 1269903)) (node (lf 175930450870320) (lf 1135009369000837178) (lf 175930450870320) (lf 175930450870320)) (node (lf 15638257833) (lf 7453376393276635529224) (lf 15638257833) (lf 15638257833))) (node (node (lf 756683911430455428) (lf 3309929) (lf 8117459208518689669180) (lf 756683911430455428)) (node (lf 57727112241161) (lf 981870486714122268) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843345) (lf 945832893937762316) (lf 1843345) (lf 1843345)) (node (lf 136905641205973) (lf 101164465881100) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035244966473436872716) (lf 136347495333923) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 103365704237196) (lf 8265096200508301541416) (lf 103365704237196) (lf 103365704237196)) (node (lf 1794139) (lf 111063492804656) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 945857086750343188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 819734300642934800) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 8265105209906579554348) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 8559919828922833928200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326211) (lf 990893084097871908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 103361341259824) (lf 1409392645)) (node (lf 794657) (lf 119852807815192) (lf 794657) (lf 794657)) (node (lf 43435608825863) (lf 1135043453861691464) (lf 43435608825863) (lf 43435608825863)) (node (lf 68726792478765) (lf 6051198665889813790732) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 3187075) (lf 8560280150977884684358) (lf 11476787339)) (node (lf 1044936279962468516) (lf 6862963506918730334248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 981902380739747986) (lf 945837291984273428) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130775) (lf 8117513225325939146764) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 1134986279256260624) (lf 5570453523) (lf 5570453523)) (node (lf 1071961176664227982) (lf 783720897994670124) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956933029609626) (lf 909835982755938374) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606975676) (lf 8117477200926966628372) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 1008885487811231760) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446281258) (lf 8264961095818015064110) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1925351) (lf 6125057697579801018376) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 8560199067492894195748) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1099005860212703280) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 8043537106642709839900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181295691) (lf 1004384089891045384) (lf 7181295691) (lf 7181295691)) (node (lf 1958121) (lf 738667307924226060) (lf 1958121) (lf 1958121))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 9003002015344788996178) (lf 95117487743115)) (node (lf 8633859947400709554314) (lf 9150368779262130241576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 990896932388569124) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 7748371182666264117268) (lf 16712130793) (lf 16712130793))) (node (node (lf 46732801155093) (lf 6862945479326081286160) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031319405306755432466) (lf 1135001672419278892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510321693) (lf 1098989372571549770) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 7453232293481722200100) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 9298140877041540218896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 9150593962542034059310) (lf 4094124085) (lf 4094124085)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (node (lf 3408159) (lf 846777896155971622) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3375457) (lf 9003001997752602951730) (lf 1122313)) (node (lf 96218610196615) (lf 783712101901647900) (lf 96218610196615) (lf 96218610196615)) (node (lf 182525104832524) (lf 105012488142856) (lf 182525104832524) (lf 182525104832524)) (node (lf 9224480056519836713138) (lf 7305676342096147333132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239495) (lf 1008898686447255592) (lf 3154239495) (lf 3154239495)) (node (lf 59926672416805) (lf 8264979106917989695528) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134471) (lf 1044940128051331110) (lf 14430134471) (lf 14430134471)) (node (lf 8255332411) (lf 909808493555744788) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838675991) (lf 7895981161854204739600) (lf 5838675991) (lf 5838675991)) (node (lf 64325524299797) (lf 9297996777246626889772) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053717661) (lf 1099005860212703327) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056889) (lf 945846087204601892) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615890572) (lf 1008898681950502936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 1135020364117164084) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 7453286321284087955464) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 891806189405732906) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 103366441533488) (lf 1204357)) (node (lf 1564815) (lf 963865983540641816) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 1117005965339246664) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 8117477194329896861704) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 92368641532038) (lf 3285391) (lf 9002920938456868274236) (lf 92368641532038)) (node (lf 57727649128457) (lf 8265069172313467502620) (lf 57727649128457) (lf 57727649128457)) (node (lf 63228026200147) (lf 122604942622732) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135041812513980628) (lf 8560136003903971360780) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956877) (lf 123151745351715) (lf 9731956877) (lf 9731956877)) (node (lf 25841409253391) (lf 8265105207707556298792) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357961290) (lf 12818677808) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 1098979474081218580) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107144219) (lf 954842291477315600) (lf 6107144219) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 9298140892434703007788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 6124985639985762959368) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 7305757420083579682852) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 990900775847247920) (lf 10000343173)) (node (lf 303139) (lf 1008919572671741976) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 8265105231896812109908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 6567707499954620760076) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3416479) (lf 8117513259410799607882) (lf 13624500363)) (node (lf 1400875) (lf 7895981175048344272936) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1044957719029415956) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 8560280119092047478796) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 702640710196887568) (lf 14161191059) (lf 14161191059)) (node (lf 26941189365777) (lf 8264925065921484406828) (lf 26941189365777) (lf 26941189365777)) (node (lf 68725987057755) (lf 1044943978019749958) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609204125884) (lf 8117513229723985657876) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1286173) (lf 7896134284241535614992) (lf 1286173) (lf 1286173)) (node (lf 103916399648923) (lf 927837185985019950) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 828752500516749320) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 945846088949710884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 7453376416366379712562) (lf 4765048839)) (node (lf 774711505958748292) (lf 6420241642551826022428) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291233317385788735498) (lf 860278797419986952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 7305649320498383061004) (lf 7852679251) (lf 7852679251))) (node (node (lf 95118293082253) (lf 79169669324816) (lf 9003056064037875679324) (lf 95118293082253)) (node (lf 26941055131685) (lf 927833887449972776) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 105014367191076) (lf 16443482325) (lf 16443482325)) (node (lf 136905641238713) (lf 9002749779680795328532) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980840616371454885892) (lf 7895963147455695224848) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1089973376620322978) (lf 7822239236948668891180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718556701) (lf 1044950575089516626) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 9002758795676143108132) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 756690501989793816) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 1116992771199516724) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 8117333079141820743688) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 9002902911963730853926) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 1044938479991849020) (lf 40133852209159)) (node (lf 127005875364007) (lf 9297942725255005323292) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322848423038629232654) (lf 1099000913752653832) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727597867061) (lf 101164465389580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 94568939323436) (lf 11745239183) (lf 11745239183)) (node (lf 33538124849165) (lf 954855485617012776) (lf 33538124849165) (lf 33538124849165)) (node (lf 16577650839) (lf 860285396771553322) (lf 16577650839) (lf 16577650839)) (node (lf 16980599003) (lf 1098959680723877908) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 9297933711458680799248) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 1008900880974020652) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 134155384815724) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050849) (lf 1098968476816900132) (lf 17249050849) (lf 17249050849))) (node (node (lf 778273) (lf 94561490010136) (lf 778273) (lf 778273)) (node (lf 139100905906333) (lf 1008923970718318644) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 846777894142705672) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 9002812842170206535722) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 120958627840048) (lf 1335431)) (node (lf 2214830097) (lf 1135002771930857496) (lf 2214830097) (lf 2214830097)) (node (lf 1867988) (lf 1117009263874179144) (lf 1867988) (lf 1867988)) (node (lf 7181262891) (lf 945830695786921992) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3309941) (lf 8560280145480326545468) (lf 2885804043)) (node (lf 101716168335497) (lf 9298113862040845713436) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438002440724053245970) (lf 860280997248581652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147495) (lf 8117459182130410602508) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 774698303697911824) (lf 10805715085) (lf 10805715085)) (node (lf 11142328842871013425166) (lf 9150566937645734903848) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 121510733439179) (lf 909832140035276850) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 8117414150532183326740) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 1134986279256490000) (lf 6107389979) (lf 6107389979)) (node (lf 136351858475176) (lf 819750793317351470) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 828743704423596040) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 846766897147379748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 3490127) (lf 1098989367538040880) (lf 11074117765)) (node (lf 1351843) (lf 6346436651858344083484) (lf 1351843) (lf 1351843)) (node (lf 117661570228358) (lf 9298167937122211463254) (lf 117661570228358) (lf 117661570228358)) (node (lf 1958123) (lf 7453151215494289850380) (lf 1958123) (lf 1958123))) (node (node (lf 1946263563) (lf 3359103) (lf 8560280153176907939914) (lf 1946263563)) (node (lf 96218878664843) (lf 9297933724652820332584) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045589) (lf 860280998322323492) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 9003056020057410568204) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 7822122127965194256400) (lf 14161240211) (lf 14161240211)) (node (lf 26941055115281) (lf 837764092583641132) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398294557) (lf 1098987168514957382) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056863) (lf 9003001981259928535060) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 8265096187314162008080) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 1008901980485648430) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 8117306057544056471560) (lf 7315726437) (lf 7315726437)) (node (lf 3277083) (lf 1044925280752042020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 7748542335944778924082) (lf 11208302727)) (node (lf 1026915284114751620) (lf 774704902646890524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119860593516682) (lf 891817738707189768) (lf 119860593516682) (lf 119860593516682)) (node (lf 16577896691) (lf 8560027917512914272268) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 756694358065217564) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538124898341) (lf 1008898681950601256) (lf 33538124898341) (lf 33538124898341)) (node (lf 16443416725) (lf 105014500917286) (lf 16443416725) (lf 16443416725)) (node (lf 17249018041) (lf 828755799856988180) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771907383428) (lf 9297915697060171284496) (lf 85771907383428) (lf 85771907383428)) (node (lf 33538661834789) (lf 9150404810258172526636) (lf 33538661834789) (lf 33538661834789)) (node (lf 139103322218715) (lf 1098993765584724050) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 7305676355290286866468) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 1008892084880637976) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 113254932742196) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 101164196954120) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560280133385698639910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 990902981044699210) (lf 40134926016521)) (node (lf 8486322021408760414342) (lf 1008892084880834588) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714443) (lf 738667311078342668) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187077582389300) (lf 990868890009862156) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706439) (lf 1008900885470511148) (lf 13892706439) (lf 13892706439)) (node (lf 90673421238059478307651596) (lf 1116985074618269736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16711950551) (lf 1044940128319766570) (lf 16711950551) (lf 16711950551)) (node (lf 16846250203) (lf 7453286327881157722132) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 783705504831881232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107957927) (lf 7896134299634698403884) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 6272523563778688778248) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 7453286336677250744356) (lf 3162371) (lf 3162371))) (node (node (lf 778263) (lf 954857684640038936) (lf 778263) (lf 778263)) (node (lf 1135011022429847708) (lf 1135026961187029044) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66527500738633) (lf 1044936277747367944) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309875) (lf 9002902914162754109482) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 891816085010481200) (lf 1089541)) (node (lf 270361) (lf 1008906378532012056) (lf 270361) (lf 270361)) (node (lf 15302557828) (lf 1117012562409111624) (lf 15302557828) (lf 15302557828)) (node (lf 16846250155) (lf 9003001974662858768392) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3424633) (lf 9003056046445689634876) (lf 9597722763)) (node (lf 128105521160357) (lf 9298167905236374257692) (lf 128105521160357) (lf 128105521160357)) (node (lf 133605092925651) (lf 891794096455729172) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986798679) (lf 7748542315054057996300) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 954842291477086224) (lf 1812111379) (lf 1812111379)) (node (lf 131403384971407) (lf 9298275998224501112872) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139035) (lf 105015306715186) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 7453376399873705295892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 927820693310603280) (lf 12550643867) (lf 12550643867)) (node (lf 16644513960) (lf 963865983540690990) (lf 16644513960) (lf 16644513960)) (node (lf 1892581) (lf 8117233999950018412552) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 891802893421166628) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1351813) (lf 3227987) (lf 1044956066809086000) (lf 1351813)) (node (lf 1351717) (lf 756690504137375772) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 860264503768612872) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 666609717912698892) (lf 16040943823) (lf 16040943823))) (node (node (lf 3020038157) (lf 3473791) (lf 9003056054142271029322) (lf 3020038157)) (node (lf 102816082649227) (lf 7600842277067709333544) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287651155091476) (lf 891802892548751396) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 1693419988264583272) (lf 828752501322055700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46730922074131) (lf 6346436645261274316816) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466419) (lf 963864884029063212) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 1044946171204460618) (lf 6510321749) (lf 6510321749)) (node (lf 974943) (lf 6272640672762163413028) (lf 974943) (lf 974943))) (node (node (lf 85835946946058649289785356) (lf 8265105194513416765456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 9150512897748741242926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 747672308155727880) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 846767993437683750) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 8117513246216660074546) (lf 11208417415)) (node (lf 56628003266567) (lf 8264916049926136627228) (lf 56628003266567) (lf 56628003266567)) (node (lf 6241738765) (lf 990896930509520904) (lf 6241738765) (lf 6241738765)) (node (lf 16577880243) (lf 8560036924712169029644) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 783712101566103580) (lf 1140973579) (lf 1140973579)) (node (lf 59927477723179) (lf 8264961092519480180776) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 891817740720455718) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 801722100888240148) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 6862963493724590800912) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 7822257251347178405932) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103053766813) (lf 1098999263142862940) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 101166076002340) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 92363808899096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 136347495497780) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 990866690986606600) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 9003056034351061729318) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605869320014209030) (lf 3342691) (lf 120958627971164) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 837755297430192156) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 891817738975625228) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320661) (lf 9002812825677532119052) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175837705) (lf 1135001675037114412) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915460010125) (lf 9150512894450206359592) (lf 103915460010125) (lf 103915460010125)) (node (lf 136354475983060) (lf 105015306240048) (lf 136354475983060) (lf 136354475983060)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 1261025489527685140) (lf 8043564121643404345360) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802102669479) (lf 8043735273822407524396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827031) (lf 7305541231908302716936) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 801730900873592868) (lf 3227907) (lf 3227907))) (node (node (lf 1319055) (lf 1116987273641295896) (lf 1319055) (lf 1319055)) (node (lf 1564855) (lf 1008906378532159542) (lf 1564855) (lf 1564855)) (node (lf 108807751456828358694338600) (lf 8117414143935113560072) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506487) (lf 990885383758381098) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p33187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff48d150f58bde43d28c1c2372305461611b9184a2b31da48ac518f8c2e463a899c5bf2265449611e912482bb08dc0ae5147881e451a8aec57d22b944562009114a3fb00e420d51078b8a441a87cc55f21f1443e01e910e86471004191432988020ca212ac23704a9093e11b824e88ff160423f42c384760b0a163c23b058d0b1611d82c48a4315f4290438b87fe0e2a1c7c3ff071d0e461ff839087870ff41e143bd87fa0ef21ddc3fd077509de11c827684e708e41394279847209e2164c23b059143b605390ec869b08f41a64351847a0d42138c23904e113c62bf84f087130ffc1c4438d87fe0e321aac23d06a90d3e11e834e86a708f41a942cb84760b2a294c57d0a5114962be85248a4715f429145278afa149a8b9c5cb22e5462e11b918a83cf08f40f3512b87fe44aa8fdc0392215137601e84dca2eb04841a29175029d47e60bf91f790d61ebe45087ae8f8f1f1c0fc485390e2214a3fec8a10ff947d602d8212a3e718f432551f1856a0eea8f7c0731bad47b60cf81dca3d713440ac51e98f4e225a8f3c5ed0bca1b6a8f2c1a904a1478e07a80f1003947862b987690b0d477e7749023036e39da8eec6ef0abe1ca28edc5432391476620080ef2229475e11b80312352167c06d51d5846e17948b8800b04ed474e10c83cb031a07028e8c1a9239f03ac10951cd90e6472e0e087c3902e1f0a8e4c2272361162e2b9858aa38f00cc20e51c58bca183a8e1c6390c6e16ca8e0c86b113f228444f51bf8ae6086c2a18586a37b46f48df81bb037a35c28dfcd9f036e36128decd991afa06e46ff51bb8b9a45fa8dcc7450e9a1c928dbc76d0e4d46d65158073135146ce3b69151234e16ca8d8c5730ed2161c8ad840a877f0ff41df51af8062015c04351ad8c2a024c2ce82b110fe1fa640487e8a3571d1c39551a980ae09da8d3c5ed0bd21d6a1a2c2350689469617582f51c8d468e37883bea2a31db48a851a1910e1e4e4328792a33f00bc046519d8bc610e28cdc2390bca09ca8ccc59d04c61e2443f43c187fa0f028cbc3fd0de20f028cac19f03c5464e3af866f0e210c9e200832684af08dc2e582568c870c8c32186410b650ace1198093056546465dc83331351463e119809d0565463611b82ff2305462e2e6803f04a94626091802b06d212d48909187a23a05323d3c8650f4d461601b824ea30700dc12b51818da20e7a3d4c8090f5145fe01f80da9c3345fc25b84b31c3145fe70a84b51c3d1bf62d085a30df945f60a481c0a2f71d8c20451458b7a00948a251798b7e1854119809322660ac48bbc7e30f9d45d63f987a28dab094c3b5875a8d931b2436a875a8fe7229c3f95173846e00ec12a51718b8e036a87ac37721e945be17d803701b545b60528456a2d706840ce8456a2d315fc0b7801d0336084a3f6c8b90fd91eee43486eb915e1eea129c6ed0dd616ca06dc23704a5035e06b800d01b509d611c8274a2cf029422c50f5847243d200dc61d08b2115400d86f30b6545960f98106a2c71bbc2af872aa2c3063c289515f814a116a8aec6f3094614922c4c573044e45642c4915b902621be438886ea2b3089c2065157806a04a400e51558dd2065c1d4515387fa1be48a8c6370eb5453e2be83fd0df61d6a8a6c03d0835452e342872883cf199409c835083cb07940fd81e6a29316ec12351478bba013c21748a980fa1e463e888a90f214516117914386ca0bc41245141835e15ba89fc6f10eb544f63b68724a277213445c87aaa2730a3412251378b3e10e289ac707096e19ea899c22f00520bcc12451318766084a445c89b111544be1b2912d8e1219ea3c1c783112a19ea895c6b302ea0e32894c00d0835449e08a8088a24b198c37d8352a24712d4091814ea24317041b48248a23f053c88ec7d50f4b223c3d2511b82ce1a6488cc1830d82445e3d888711145135e26b8158a22b18f4193511382ca1a6c1ba86c122231fec45c889c84a31bbc292415d8b8e09420acc15d001e0562048c09105ce0b946c440919ae60bb46dd408f8122002c04746d38d8e1b4c3ad48258252055a095c621015e1162094c12b0252084a3edd1110fb50c9620083248e5f1604322847e8e5b1cb43a1872e8fc305bc10947898f121f8240fc865103d206645388248ef31de440c5111914e2202415c89110551f8e45387e290831e0c42048838baa10b23bec77d1105206e3be881aa21f135420c47f58b9a106a3eec7dd11521fd2886c8a90fb913762e484dca217171420d44dd89ba1072190c401064144260128021003e441420d510789aa1072882c5cd0b8a395a881c8a70fb51f9644d87e4a20308dc12b50ff90da1e7e448879ea1fb08a406581de82df05bc0b9801ca1f705c40b6801ca1f31bbc0d08524a1ef0384199810888d318ac05f8468a1eb018c13b50f383e61b941d58713100622e445546918106021400e468b8d22168c34550f19cd6398c1798fea9cd70b9c17282cf1cd543be7238f6d05c23d42876c23906360b0a875cfbb1ede0bb472d50e985e60b9c73e50e7833a068422d50e583fe081c0f150e386ee0e62122c22f0489438611c85a9069609e286fc74b0e86067c1df50dd80b6017c10950db85220c2220fc039083d436686c90db0042009471350dba1b236340148d70a1b3008c013802b1ae5435e16f82eb05e23d4286ac2270811) (ReplayFast.packedGroup 6 0x7c40b3816507522fc45e7833f0d6609941c8442790261e84071822324f204220c9c48117ca038c5ef82230f7e0f1448589070a5615942ac856317fa2fd45f587630dc6111405c840b06720ccc5a283e917a6065c940885b10be215c4158835100e22ac232846708e211bc1d583a90e2223042ec8651117902e622286e301c6204c4068809106e20b444785130a1e11c42378467118206540c9848f0c62176421380b922a1495e3df899517f24a2c19c8b4507de2ff43b4822524ad4a3607c8488a5170f1491a5289909e1392461c06711854a1e2848bf4a50b01d40845283916621bc2c2526f844a01d4926c58b23ee060a45ac6f111691efe92687bea4ab00e420c523b8a8e496a320c321064e190416447bf8f7e2d144ca833924aa48ec5fc8a790f7e2d144ca80bb042e0f142408be501c6041c3cc879f105e20441f8840b0de21cd445ac471088611145fa85571169498e3d7879ca47726543df8b45067248ea92fc1c30dd621a48f0523ba47629e23dfc7bf132a4936926848717f1493692f8a788f7f49bc5fc857b24aa1db453c821907d62f4c90583c5121249341998ba3080218f48f9860b0c0e094c3ad87bf0a56153429d872517d62fd432b85b305720c94191820704ca094424e86b48f7f02f40c681c30f7e1e7c9318a1ca5031ba42228512a49b49bc5fc928114f208641e280bd249a041a940c0e309022f92937d25507d62f4c53c85470ed229e40c68219078a49bc900527f881249f690d8182a4f703a4239527980ea2872934c6fb0a5149565fe926917f229e410d85490ec20f1492a5277819a031c00e52758a52149c24e8570a4b34964278527388461a840b584e4a4e306342a4821b24df21a437580bd038549b62d18350a4d349a45fe526b86660384932526994f2121c4ca80bd04320f14933ca1d24c648dc8bd5265881648dc083526389022f7c5f2807501c6040a930c2b5064949660f383c28f7b1ef43d7817ea467215c3dc48b58356149a3e3c6eb0f8d1f0e3e188b4a41749649058bf915b20f149308a7907de2d143b48227066a48ca930d20b17f2497e1e2925d8436151c3b4925ba42e480292cd20b17f2089c5fe876124af0f142a29255a40221cc40a917aa4a7065c289525185960c12927c05704e947c63b085450c5647c49005165a2ca070a905c3c515b2121c240920b132a2f7c5f280770446038c084924d8f3e2044202524b8bca09d2924c1670305491e0d08526a48b17bc21d5243831e14f4920c6e30a2548fe0d586fb0a4d48f62a28584a4770f1410d8547236148e632b85b2a46f1e844095235844e1da4919c40b2463204c437858aa45f1da4205522d80620952915c0ef241d48a68ad9200a44f1cc490052258b8a4712911c5c30c1d48860e1921f8f76480290ec0312311486e3d88812a4334584045521790e6205486a521580660232909c82f0f31484607782b5241f18f4192520d8c8a0c92905c33b090e2652904c635062d481e2f1860ea40b0bfc8c252038b8a105a8f8c71323a3223c43451b3850e3daa8d6c81310de47fa8d2c7e90f9146262e38254a2f306845fa516180a6015410951518f0a1f128a5c1f910f5021e0098086a2931b8c448513581c60422897c031049d448631e8322a1ef04e4332835291871ebc0c148c18e2216f438948bf847246ca45ec2332359190e20086428b0f1d942c348bb8b7a44d245cc5c1225d22de1fe91f0915f15f48e848ad8dda4542453c2f123492286117918891370bcc8bc48918aea4582441c40f110521c6015912090cb08bc8a4485d8ed6452a120c22f04810ac611982b0889f10442274817844643da217c40f085d098e118826284c308c41304247845e091a121c22f048509261178248868f08d41a344978826125a215c40f085510b6207842c8863103c21844938826124a24dc4130935125620984948a2315d428845138aea144a238c57908e1143e2ba850e8f6f205c3db4815902e2052403c817100d200640b88008f67205c3d941f990e207e23e0c8710f8120b6438882c906f21c441b480990e221723d0c8710f411ec643887b08013202400447d990121f623c2c8650f09218e43288628f2f21943cb484390ca210a3c3c8910f0d20d644888349093228442447f991421fe2427c8a1109d208e4508822911f22bc4564859915e2162423c8af108d20a64578828900b22bc40247eb915e1faa43bc8b910ed1e3645c878c90af22e442b484d91722132417c8b9105d200e45c88028ff722e43fd478b911e1e2a44ac88f1129066644d819890c3226c43047f191361fc23e5c8a70f951dde45387769077229c41d4741917e1d0243fc8c30e8121f645d874090f723043a04879917a1d0243bc8b70e81167643d859c90eb21e42ce47cd90ee16723e5c8750b391f2643f859c8f8b21f42ce41f98f9607e23dbc7cd03f11ed63e481f88f1b1f140fc41998f6a06623c5c7b7033101463c580508f0f1e3402840098f0e00223c2c78500111e063c080088eff1dfc004477b8ef600223bbc7770011450e11785bd228514562ba851489c315dc27044e38aee138a272c57709c911be2bc846e88e715e4239449988261262900c5730b0d16162b98584a3cb15f48f251ff844e47828ebc29323ad475614a91d484a315f412851af852646ba8d5c74f235546a611c91a8a347)) (q (ReplayFast.packedGroup 6 0x2d141968ba301de445419a8ad904ca2f3c2438bf9044e1da48b1811b143a48040b288c310d5162605c8193168a121c5fc846f844e1da42a383db24b5064e05c848717f2064c1138769090a2f942378229019e4aa4900886b10ce21cc3d78857102a16245d180ef2422046c5e98067143a1fbc1e6818317fa07c43b6928125611fbe3b490d48b1302e42438bf90ed2089c23792a92402219c41780cf045212145f280e9116e4a945fa855d0a0911be05c848717f2064c1138769090a2f944848a790a8e4804433880310ae11bc5d184010c7a03bc9089115064a2f4c15782b9031a0f2c94083ab17ea1b74372857d17fa1db48db875b234e47cc2e1923888df02e42438bf9062a1da41138a790a8e480443486eb10ce20bc2428be517be2424198863501d24a9456c847317ea108c2be8bf108de02cc08780cd022e031c948816f17a60ff4905446f83260e5e184824d0496106a18ac0b9090e2fe411380b9090e2fe40c98769090a24249468b45236229e494b83dd07922ff45e9819f23461bc48cb812b062a0afc077911508de1fbc06592a1072e079c29490150b124a1c80952a184da4a661a4801c8fdf08a40ee811b005e04b402b801c88df02e40c9928d062a03bc88a8485168a121c5fc91b114f24a5c1ee8bfd07922f4c0cf919702561bc48d1876904ca079c2948bf50a5a162218ac193168a02e42438bf9236229e494b83dd17fa0f245e9819f232e0abc3b68769090a2f945d1863501d20c543f7846f10de480294bc0b9090e48d45fc51b18a8e0f6c8d8528d8172121c5fc8769251a4aac53c528d8172121c5fc81930ed212145f28547240246c443383df07961fb44178bfd17a648445d180e9254a4a845fa82af0356465a0cdc19b033a1a42933c58d1bbd482e0d58212a3ef032c8b448bd831a22f28bcc19b033a00728b1c1930a5614b48bc48bd87a622f25f5c165030526561c18350916f064c8ca81e317a6061c0d08bf5254a4a0445ac85910611e6e0cf919688df064c2a2852d25622ff2234c58b23ee061205cc8b5132a064c4848223017211a4115833b06720ccc56c8b4517464a642408bfd0b1a11bc05980d1116e2f4c1e6926688df2f940c9890908de078c5e981a122d60f345fa8539088a4232234c0b9132a22d40c9890906760ccc56c8ba3080218f42348bfd0eda192c303860b04a612248db872b0b02159c94b875a88d32fe445a8769132a088c05c8339168a0ccc5d192a9240221cc40a8bf9032611a45e9928d241511be90581ff256511a63b483cd21a902e64ca8223116a4ab405c8b4509022f9405f80e3020e1e643cd879f105e20a4408846912162ff423784710e6a1032485c76307ba1192234c52b0ab215945fa8bfd088a11a242dc76f255d02e60c992ad116a08ac4ca822312121dd42408bdf17ca038c05c80b301a2041c3cc882f10b6242c5d188b717a62fac5fe929922c62b645fa916d00ee11140478dda97d71d8c1e69264916f067c45b920b03c204b48f1490b8456064c31a92a508e22fd422181a10a460784483c12f098e056a05cd2ad09022f945ef88b5132a064c95a81930456088c484890b120e14ac2ac85630aca2fd45f58bfd0ec64ae45d192b317a60f3405c840aa5731d8c071855917ea4a9441c881508194ade4178470a56b443c0f252b3833e22dc15a920b03ba04b4180803b23c54ac68b18bf4a55f1bc439552ad97f222d43b492ab8b124aa60c985450a5a2ff45fa876d22c54a9e355875aa54b1114951c63508e1197e32f875aa54318d418a529f8efa1f42905c19f24154a7693c8106a53701640445179a2f2078a94ac6ef0aae1caa938c7770f9e092245ad271132a064c484848117ca22d419d833315b22e8c94c929517f94a6631e84010eea15ec8f9860b0c0e094c39591b70eb6158494bc6570d194a564ca8a7924e202f410b83df24cd22d64ca80e3032629e405e8217020e1e643cd879f105e1bac40888b517a60f2c948840b0e6a11c422e9026916b085c0c980e3017a041c3cf8811251e2ff43cc882f116a1cd4317863524ca2e8c1ed8b4525270ad49308207232d4a460c683cb03854a3e1ef8763081549e63cf8811081949c653c8bf90a8e265405e821724e22b6419d876924f2480431e886d17461e7c92b528b8f3e21b48f0527194f22fe42a38995017a085c0c989090ed24804436879f24ae2e8c200863d24f20ce45a2927117fa1db48f9860b0c0e094c24491b70b0203e43ad83250cae0ae42d95271968a21a4375821703260f7c93881c317a6061c0c782b517ea1bec1e05279842e1da4900886d0f3e495c5d191b1020e0f6c1e580dd168a49845e9525781c20ccc08352178a921d84900520b856a49843a783c09183063445ec6e50755217e29481e7077d216e2b18418905b485c2c548078b9210720c9c193090e2fe44038193090e2fe4415c2270ed2162a403c769078a485a0c9c9950326495a3dfc40b0bb31c4c213c88f1019064e11187bf09022f940718193084e1cd43b18bfd07de2d1419c80bf020e1e64417847108df110c2228bf50dde491a213c48117ca038c3df83c508ca2d1421383ef17f9109e1e2848117ca038c2328427168911961118339017e4992213c3c5044645ec4058803101e1ebc3df848117ca2f7c90583e917a61b9421383331746287403a818302be) (ReplayFast.packedGroup 6 0x334c6678cbb18aa135430a87cb192631d444983611175315e119843f0baa103c0128c571a4235ac261861505b63554122865525b5315e11985d5081e315462b835f10ca1f3c3bc87cb1106185c30a846d08b2350262bcc550466347c26a84cd0c2a326c68d87cb06d2224c45d4c558ca2193c2618d1898a331ac6338c5718ca31246288c550c2a103c2ea822f05b619441af87cb0f9e090a62cc6150f95310e2d3845884e304b420b8271083530fe091864f092d173e420881c885f0ea48c74271895e4c9c1fe83ff0802002c006800f003e00f4019803f007209c413c827b0b4e16a42e785e505960d5461f842f1a5e33c464e8cbd1a2a16ec16c812106ba09143eb87a7029e06e42668d2a885f0ff420082cb085e32ac6218c93192e16ec21f82d9048a12b63e8877d0bf910be1fe83ff06aa100416584af085e31246288c5505b204841ae82410fae1e9c0a781b9099a317a217c3fd07fe0d5420082cb2652116c62c845f012a31d4217843f099a3562217c22f0092103c1fe83ff06aa320c3bc8777085e048c09084df095a346263ac4cd198d31c63e787d70eee1e9c05b814e987f0ff420082cb191231c463f8c7d187e31d463c843f06ba012422c886508da1f3c3bc888299e71264660c8430fad320e3c787cf00fa02fc977824506ba16ec68e4c59994234946798c591982345c207823305b2024c024835d02424cac9774c79991231c463f8c7d190630fc63a8c79081e08d41ae812100920274432932b8f0a1f5a994c7510412130c2668524a64f0ffc20093258bde018c13c53238b4e004c13c532181124c7e00980d2a63b00f426d8418a6370c0c06c531988ea04aa98bc05908754c562e48416a627163427e441f8b92107a26cc4d9082d4c462c6856a883f136420f530f8ca200ac12487cf0fe604841a287d5112a12d4450867b0cf21d7c889530d87fa0ffc09c866506a94bfe2e29302a5fb171420f51078b1a1412675c03d220d33a6445862c99cf0ff42008c9499cb00fc2e6841c99bb093420d4cdb8cc60e6266cc65d069d32d61e58bd4825b04b465a92fd0eb21d2c66d829f0c95313e2c68570825b04b466c8c4f19b60d7c66e8cea989f336c62783ff19c31b641cc4cdf8b861a3266ec3ff0da20e6266bca71079a29ea627d2fd047e313c1544c9581460b0a627cc4f095e00cc20d92fd19b6335c67385bb025a336413d83ff0b9233ac674865105ce090c3ea88950cf21adc1cc4c4f992a2f4c6274c9599b60ffc1cc8ce70b7604b466c92fd04f6009443287cf0faa1de444a84170d6e32546708ce70b9233ac67486510cee337c38384fd0b1a339264ac3fd0caa105c2e48ceb19d219e433b8709096a12c437f8cdd192a4bfc6724cdf89be139c66f930b887e1754024842ea23b00ac0a6911d048d4c2627393018bc610ea8e3c655024e125a0f3c5c909a6471a096d2fd04f60ff41ff834f03ce04b432e8ce1192a33ac25a83690056170412387d5112a4c0435b839919b54c1e1248679260b22543ea53038066106a980c3fd07fe0d3c326865d0cf233aa97fc1d907e94bf61ff839519b54bee01892f98b96095297bc6e510ed4bd61ec83cd17a14bce11d82390645198e3b8860d0c95197e331865ea5e316342444bfd803a478c5fe52ef80560902976c5c923f94a8e07492a2a5d71d143a9864aa5d31a640b384e48f231e4412352e783561bec29251d18ec24742972c22100ea11a2075c0eb01da0072971c76925c308942c552df8d4205ac1ba52dd82ce1a6427152db8fb21f2296cd0451c420a247db4df79bee4b5e96b8f890512406296bc28f051a3d7a6fbcdd71bee0a2c6d748018b164b4c4008872a2af028c11d9156a5ab200c46052d382ca4b4634d8374a59f4b3c17982ed1ed54b3e73c82e71cad4b369668e6f05ce392a966c2f305da3d7a965ce8705ca3e2a964cfb7208a0b9475a52c790d6162a962c17509e14b0e1108182a5831a6435e52bf82ca059c5a8413782ca4aca099c1370266084a8f8c6e523e14af624e8502a57715142a3852d15394ae61768fb2a56b0034009808ca5671d94926c22124994ac6005801301b14abe10f92ad87b245ea955c3fd033e084a954c19f0781438603a8bea932b43844ca516382d6458a950c80510191e6e1f6879aa45f089c91752538dd2494a94cc565045646528b2c18f0a6e45f210bc2170f421f048b2529781ea09b4193528d808e098a8b4c64522d14a2603a8182a50f187c164525b828208540e052398dc61c4a3ffc1830f621ffa3dec7bd038d483641a886ca417150411091d0825b04b41a651d1a402474438851b1900221fa8cbd1e3064d45a607c8326a2c71a841b94157802a055a86ad289106540563db883897fb0adc1924bf990061e341d4815f067e0e320c8c19107512fd607c920c97e31e143f34be580ce09642f882aa97bf1d8c93e840c805f00bc8b0801c97a700cc20c4bcf834215640f14ba3826200725a2c1ab077d2b662d085ad0d19093e127917f001a29e62d082c6943b0aec94c4909902a1022461c6ed059122de205858983860c563e088128327038c08340b9921202e4243848517f22f7c5f283150ed2089c0c98b45065a0cd45d18ad9080203bc88a826704ca2f3c2c48a79045222dc06280cb22d22fc4939884d10ce162a45bc0b90b1229e411483150326))) (q (q (ReplayFast.packedGroup 6 0x48c2098905112e22643d38008920b16d43278123082619e435b8fe1108a1ea4004d123029a2f640378905016e00227f0c64f024631e663c84969da3193c0918e9586d23f826acc64f0246104c6ac8e951da23f86146930f048d3b46209864f1d2a3f84768827b050e392c7218ff786ee09da7f0c64f0246211424b84df0876393c21f8bd89da31e24725835106de0ddc7218e978bae4a3274ac36906ce0d441a98e591c9a392c1b78377075a390c72282310bae0a1c0238615233135666ac836106d239226accd59051e0a347234d598c9e048c5ec843f1ab2125c24c84df0a0e10ec27e845b0b1a3a542848e969ab3211441d87d91126219433d86791cb21c1c35b91071ca91dee09185a30b6a167c00f800f00161dec72d8d8b051a356473f865506ba091c3e787d110761df424b84df0876140474e86b70bff175421f85fe9ab3048c72d828d1d123ae463382470fae1e9c0a68bd906a22b4421f807507263a744c78505090610e2633c28d06c60d441a98e9306de0ddc1d68e611cda175c02382db04c63564122477b8246168c2da801f001e104c7688fbb1c4a08bc14690851fee41ac633836306a20d4c850836f06ee0eb47f090070bae011c0498263221a1dea633cfbb045e389463382469fef0a34091801f0caa0d7412387cf0fae20ec3d38497029e137c0dc84fd1fa716348684ed18b4616842da801f001e00347688dbd1fa644cc3e7883b1fee37b4697850708b611847094ff7824636f489987d70f4e053c0dc8e1f036e381417981af167a0d4c23080bd07d6384c4c78571090611627e9c2f306ba0d8c6f68e051f9e0d4c6e583a1075a0a048bb8dd29f9f0d441bb8dfa9da3048c2d185a10b6a167c0068ed108c2118c7d58fb508b61164896858d0a0e11b47d085d5087e0124216881d1082125426f84fc9da3048c00f800f001a002c209822f05e60a3412287cf0fae20ec3c98c6706ba0d8c768804700923f3c21d84df092a141c22d84611fa53f3e83a90551fbe3f3a7e9d07920ba3f4c7efc37706a13b4641d91030ef2007c007800d0016104c3bb8093012a3b441a8835306de3f7c21f8ff70876137c24b84950b32141c131845b1fa60ddc83c4ff79fee0eb48444fdf816a01f2768c00d0016417422d84590a0e11b424a84df08764154660c43f1105319e3eb87a7029a2f640378c7080db168c2d085b5003e003c2098ed1024601b48698fb91d6e388c1798c67226633049934c67845e007c007835d06c64a64834909f21060ddc1a98fdf075a09fc023900518ce0912993c123003e003489987d70f4e053c0dc90cf2626137c24a850708b62fc623090be80db16842da859f003e003c006800b00da3edc7108eb5045e0da45f892ef908a1ea43ec9123018221c25f8c64f0246007c006800b092e126426f85070876116c85590bd00920254977406d8c9e048c2d185a10b6a167c5f891051b0e0da403692ef264e1264283845b089a3a8a993c369264708bc422883b0fb2224c438862b0cf501b609180491d3210ec26f8497108a1ea43ec814d00da091a977c369045e193c09184130eee0024449884525dd2fc60918413264236e4991836106ce3df47ca8f8906a20d4c1bb83a1075a3d2c7ac8231008e1854170809317e20aca991d3210c9e048c9918497108a20ec3d48893224619ec45d81af0dfe313c7d85323a642137c9915151812a184c8a8532388c64c4c7d853218c9e048c11782f306d221c4987c7cf0faa20ec44a92ef892e19e426f86b70a013b4679c8f3b1d96368471e864f1da244cc3ea88950cf619e498787070d6e137c7998edb8b1a13ea768c2f306be0d949778efb1e323c2c1a9837707420eb47688edb04fe45de30a824522ee0aca987c64f22661f3c3ea883b112a124c33d85070dfe1c1c799858d0ad14bbe1af83511df5461e8c39132a5330d741a89068815b02b405783c0a31f1acc962512d8b42167c23a8439002611626b0c3ed253134c669882469ab344343e84d559a3e1af26a7c89d0d81350600c80d49a631fcc3e748b7843222da697c1270caa1262695cb3707962942692c6d10d1934863b386bd081a347e40a88a4911b22544464d1d8ece103204bc3df16cd012e11880970096002268dc0650039346628484989a2f1ddc3d14d15835e448a67dc01301a933e6016932099ef003c00c80d299eb0a8c1ff8cf18db20e7266cc3fd07fe3362677c4b50c9e44b2669c2590549333e01681152535332e1798244998f01f48d085fc997b17542fe4cbb8b86134c20e46178c2e46948c74cb7816e1dda64dc95b192f0ccc5904c9387fa0ffc20082c526460b0a644c3331541214602b8278906b20d44284c83824e1dda63fc167258231f688b817e98f3137c2804c7584f60e52633c0932655132e3ca80c2825f196c09784cb09513196005801502b5317e1a7834d0b52005413c4c5781460b2a256c5d5087e12b262ac621015e0b2a628ccc1092d09c6012835f10c904b6096932704e216d42e685c50b9210041ff859f04e609ec13c805707fa168400982cb0b4600541aa8c510082002c20c8c5718aa34c426693291a56116c22e8d2498af332c6b28d6119ee347426184d505b60d7c6a7930f195531561fe84010596315c65b8cfb19de33e426a84cd004a31541af8c9719ea219498288ba98af1754207823318ae) (ReplayFast.packedGroup 6 0x3c4c28f81d50425143621f8049112e01f423680fd25e1142e22d8459051a0bcc12287cf0ef211b444b8507107612c4327850b0936137c21d93131e41142e14682f3048a1f3c3bc846d112e15f43eb87970962001c23a8f21193a147423b858d0bea112c3ad84918a0a1a9c27e444b818606bc2b8876b0a0909c679e8ecd1e5609c422c87cf08da1de444b84751e450116209809508c23cf4766864f045e09c43e7883b008a124477e81270eee0124791843b09be112c24d44919e7a3b3413887cf22060a3433a8e9706de0d42022c2710faa22543eb87970f9e20643f984b11e6a08bc3278cb1012a104c3e585d30ba217542eb8f23087211b42278507092214342858777008a010c2c685690ad61bfc0d786151dfa1ae478d836505de19dc06182230ece452a30ac35f068a19dc35d91b106e909c6146862704e23bf2216c5b50b3e38fc7138e41051a185425887cf0fa638ec445842d095a38d2216c78f087210ec26f842d08ea38da2cec6b70a0910b6236883b1032193c309806d0a0e113c003849a80db16342b486ff0c5900262d185a10b6a167c00f800f001a002c209806d001216742168e3f1c4e3904117864f0c2a1f3c3ea87791076225445c8e330fd238dc30987cb0baa38d421d84df0fee124c71785070a121dec71d47e988b61164283846d0926225c26f843b1c691e3e1738e2c8c2b0a342d185b5228609c41228e331c5e0b6c27d8e2a885b168c2d085b50b3e104c2168f3d1d9a193c117828d0c2a3c8c21f80490fd21e3c3e7807d017e09123f4c5d50ef21f2c44b844708da11647954615851a193c21d84df0fee3bf431387e90f9e3cac41d861508b51fde146864f024e314413847e9851a08bc32784130c4e1f3c41d849308961f2c2eb86759da60d441bb8f0c8c4f091417782d91e363b7427dc3ad06a510b62d185a10b6a167c21686271d9e13ec761912d08c23b1227dc64f0826175421f890d08c2118c7628ec908b61164283846d112e207440d889510821f34249862509be19d460c86b70aae13ea313c28d05e609143e787790c4e1184796845908ea11b444b8f248c4f0a3417982450fa21df4313846120ea193c14682f3048a1f5444a88b90f9e20ec7898f1f0876137c249850708c63c9c3bdc58d0d7315a42b583ed06a5189e327828d05e609143e7883b0ef2116c22c850708da1264249800509be10ec66084fd0b1a118c79045f581fe3b92216c5a10b6a17d43e7842d051a332a216cebd08c23b1422d845908ea141c2368ec31a5e175421f8049107a206c21645f58b42167c209883b0bea3b3c75e864f046a049c69784970a0e137c22d843b1d8a3b0c04a80490eed17d641d85a10bea3bfc69784610a0e116c79645f585e616d414682450fa21df42d085f506be189c83a8ef48c4f44b42308ef68beb193c179828d048a1f5444a883b0cf619e437f87070d6e17d477c858d09f615a426f86158a0e124a2fac83b024e34bc24b84610a0e137c22d8edb1e4d16762d185a10826368c6c68da51ae2193c02591330f9e1f543f1883b112a22e46cc859d1b2a34bc283845b08c236722cec35307420eb47ce8d90809708bc2d185b506be0d946ca8d991b2e0d441a9837707420eb46c78d910bae18548d28f9c8013168c2d085b50b3e007c007800d0016048c3bd864f0012012c6dd8d7319de36c42ce884510761ea43f488930bea0d846d6835307420eb47ce8da88beb36ec32791230cf622ec0d786ff189e36da2cec4990a0e116c2308db48097193c0918413045e0da40258d890bea125c24c84df0a0e10ec22d8d7f1b02175430985090b3a361444a87a50cf6448c37f91408beb0da41178845108220ec3ec889310ca21c433d86790bea189c2ce404b86d208bc977932106d208bc32781230826125c24c84df0a0e10ec22d8e0b1c2217542848e1d089616742c687a51a2a15aa004c64f0246168c2d085b50b3e35640048e950c9e048c2da859f0826012c3fb823506c21ae43d38843224606bc0dc8905009202dc3c247f78b421fdc41e881b08c23ddc22c847508da3dd444bc5d5087e012421647f78932141c22d84611eed1ae644b864f0cf21adc35c87a310763f8235cc8970c9e19e435c86b7009619ec37f88bb19de048c2099123029a06bc0da817918f221043fb8c4f1ef51fde3fb8235068a1d7c79f85d70c4a167279fc3751da31fec40584088097193c091841319a23dfc1b08ed1068a0d1c79f88970cf619e43af86e50d6e1ae47f088450f52448c0a681b7036a06c40dc81790e2622c445987fd03f243cc02583749e7f193c09187a71086448c24b81b909be4c4c7d94ed18c9e1fdc3f98843112619e435b8fe0801316d42cf8ed1001209ec1438f3f1f163fdc7a64f3f8c9e048c2d185a10b6a167c677926d06a60a1c7a38f3e99df0d9c67781b7112e1e9c8914f3f9e7e1f9c42184970932137c283843b08b63e6a79fcf3f06ee37da7a3c43f009211847a3845b08b2141c23684990b9e220a7a3cf8506ee3d1a004c59f0b6a3b4432781230b461684004836706a20d4c80288451112125c24c84df0a0e10ec22d8f9b20eb175421f85fc9f373e7c2308f9aa00b0e841b787e90f123a5c79f83771f163e0c7ce83ad1ea53cfe1d08f4d1f3a3d141d68f3e9f3b185417082b2920b125c24c84df0a0e10ec9888f9c8013)) (q (ReplayFast.packedGroup 6 0xcc01f800f0f9e049c6d48dad09f636c20b4c45f0c29049e1798870816f007c09285a70c9e12bc019803f0016104c41d849709be10ec05b8777085236cc70383690a3e039e2668e08816f02546da8369016e1672028c01f0b7a33bc308864f095e104c11982e101ce01443e540e785c208cc3e7887101cd014604982330fc60acc02882b0824b00cc01f81251b76039e01f80330ce90146209883b0eee126424b816901ce097c2149155100a0142092c127067e002c007801f007a00fc0198045095e173c31086110c9e104c11785c10d761ae409181250f9e1f546228da31b221f8c3e5889505e622e444d82b30cf619e431986e50ebe1a5c43e88050751049e019803d0cee1aec09381231b291aee25785c10016003c00f803d007e00cc02285cf0c9e188435c87d5112a19e433d875f045e184420987cf0f9620ec2d38499092e15d426f86e308761aec231869f0d9313346e7469f8d3e08bc049889b0eee18cc0b480e704be10a43c387408d773744705809308521dda35cd13304920b646e84677807e00cc6dd867588c618562668db68b9f173c2fac5f506be0d846c645f59b2a0da46d645cf8c4216b42d3864f08260d4c1a883a107fa173c6c68dbb1b52048c11980931f3a36bc3f3837710861e146d38497009e137c21d8db28b9f188430e86190b4e184411783690b82311c6d18d911b2e0bcc7ce83770fc61f946c787cf10ea09142eb827b0cea3682216c045006600fc01e801f001e00340058da51b7a31bc63585f51c26389417985bf0b9e1f3c8998245085a0d7413d8e231bda37ec30a85a70c32187433a461584f631ac637845908b618ec89286c9238a372c13e8de48b9f00cc00f803d1b4a048c01f8dbd091e12bc71285bf082a38142fa8e13001e00343f1883b0c2a0d746f6867708b6141c24c864d0b9d19de2d6862106a6374c1d08f9c8c2b00cc00f803d1b4a048c01f8dbd091e12bc71286150b3917d6019848f08be17d233ac6c90c1d18560dc85f5899a387a2e7c35307420eb47ce8dd2882b0bbc20a459da23e44ca28fc4b50c9e048c0dc850922461264286c83b0f45142e21d8d9a8937173c2494491875a0b22247c045082d112e3778520885b16ec124824506ba09ec1408ded1bf6372c1bb8fcf0b5209da20ac363036e447c12443b9858e169c13a427186d208bc25a864f024606e489187a30f4a20ec3ea849910e2141c28482d91c223744036c62108b5011601c8033007e00f400f800f001a002c24585a10b9210542e28009008a12d40358e251c3231bc6c58c6b0b1a1184709845b08b21474138406b80160034007801f008a12cc25a842d024616842da859f00d63ae472d8eb3051a112c12287cf0fae1de441d87930a1a3a7421d84df00da0ee424d85070b1a15a42b583ef06110ee625a85b509663acc14682450fa21df42cc858d0be901b624584b50b6a12cc7598e5b051a168422582450f9e1de43eb87930a1a3a742cf84391032168c036859b091e195473f83b918ce3a221dcc46d0b4244b4752844f013a39b416483b9076e14a45a0406d9d660a3422582450f9e1de43eb87930a1a3a7421d84df0fa6222c41d81230936141c22d8ea50c2601b2225c123059a0b6c1788e6d1d260b241d083ad089639fa035c00b001a003c00f8045096612d4216806b1f7616842308fab08b211b4248828f1edd12462da912d1f42175421f88970ef222042fe406b80160034007801f008a12cc25a842d0b4216d42cf828d092201ac860845908da142c12287cf0ef2225c23a90ac8a17048c00f800d059a0bbc16c90a1200e0b241d083ad20d6112e32a835d1a620d1a035c4b500d60b94824406b812a12d425990d1051a08bc091801f0016104c12287cf0fae206441d87770f261e5c02490ad087210ec26f84eb0a1601ac04080ff209101ae2368049215a02546b58d6f00d6030c2c6847b035e15ac2b885070896166c227450b828601a4061449180160034007801f008a12cc25a842d051a16d417982450f9e1f5c3e9877910761e4c3cb87f1111612d425985a10b6a167c248845908da225c2d0845908b615f489684771a6a42a42c6851d00951246248846121751246286849101fe118481b44918b1a11848518439087611ec26f84eb08c2351c81b8d4b067a0c2c24881af0186024c7fc82cb058e0fa418444918ae215ac37f844b0b3618b2216d0cf21a63adc5f8858d1aca35a42d0800d08b6116428e84770a0a124484186d70eb501162d080451e723cec71e84b11e661184794845b08b2147471e84b11e6611847948cab195e1634138c4770097141424887710eb5011620980451b4636346d28d710c9e12c40258d9f22661f443be842d08c209c46ce442d8516364a138c5b5225a16346cd85d50be901162d185a10b6a167c216804504e2142c7678f2d051a0bcc22c824508da1f3c3bc889708ea3c92285c5a10b6a167c2858ec508b218542588ec90b3a147a30ac28f1d75167623688810ef2225c23a8ec28a3f16d4896858d1d8616742ff450b851a0bcc12287cf0fae1f4c3e8879311161df428584b11e4e1de42c6850d1e3e10e421d847d09da147a225c5070dde126c3ad80070895147e793848b0a3e185431686ff0ad215c4313c1a10a51147e793851f0c5a18562cb85f58b3a17ea28fcca1194a1bfc38485690ae2) (q (ReplayFast.packedGroup 6 0x2de1fe80b6824f08bc0934e2381d24a9270cc1972501384611192568b0f15cc2c34d6582e23592660c6b31981206e012881a9c170a1c74b4e0984324a3a5e7c22b179d381e10d921690e308bc43842a180620a82702c57d21f1374e071822322f648dc0814dcf87e6372e1fd819f078536ce00891c298f312d463c4dad8a2e116a6d0c5df0bc21d6a6c8c55d1b21366e34d83729b2b0fa415a825e864b028c04f83249b27480490684729b2312746c742a1854245c26c7c1a10a49363601980889aff1d4c3a78667238535be03084369ad7179c21c4d6980ba084a6b2c26b071d35660ad81de9a9708a4076821284c3175c1304d479a8e0d7c1ae8f249a8f3bd41b490549a6b34d483483691df534d61af835d1e7534c6150921c9a5f04b413f827d18a5349610582091a33197c1a94d15843e05fa660c4c5258932be10c8223043e244a655c0a3059132963a3874f0e4932860c7821b0385327610c929098f300ac1b4878e868b19441a24c7182463462637c83b092d31ae015911f048d319e016912698b34b04627c84d113931362e58d24988f207c3eb490d86ce2432364c4d30d912fc625a86788fcb00cc3f2490d83761c2c3c74905851a091a460d305048d22ce2e691fc91630a5c8d448ab81460b1a44dc377069d0c3e33c830f0bf5221611985b718b121f60bf8875a4361022421c0290b760b941458244907b175c023828704c1206e2dd9138900b16ec12247f78d3621da3fac2270ed246b420647e9859a0fea3f3d01508e11f9614b87e380ae02323dfc5cb0f5300c4880478f8c9e124489147878eae1d24325477b8b424c0a3a0c8410f011c4e2bd857f099a13f2364c57b0afe13f235dc2210eca480435cd1c10d81173e17f85ce8d3f076c3934677899a105a33ac3c307e918ce32e83528c2f00fc3fa4615913e1b022edc4270e1d173e2e591828a3f0eb41f9450b87220e6227dc03d09aa056a248d1e90cf510be11387690dc614bc1ec92ad085b109c3884415886e10d4005859f08350e861868260861f225444242b386d2091a158c6b70a0509c6272843f0d81097e37d81ab078109763b186e30f7d06d62a286bd238248020d8c239046e0a9a0b4c0632489039e2b985410cda161c8e086bc816f1db489f4051851e17f2026c033007e00f4007800d0916123c2168051009a313462480b70bea36bc2668169069a0d4c0738db508b211d423b918f0cbe1b5c2c8850282d336dc24592e708b6117c6da40b7807e00cc01e8d8d0246193c257801f001a039c6da845b0a0e126442287a9016d039e01f803302d102de89181b90c290136028842d0c9e123c257801f045e170412e80b706d21054073833f036a013416c88710f9e1f5c3ea87e310761e9c44a8499224619ec33c81b103721d7c3718713116622ac4048803085e144a0dac3690c9e12bc019801f001a44cc2ce87cf037220ec24c850708b613342308e0e809b007c12e842d0b82123c25780b7082a0da4117864f0826097c43888a10f9e1f5c3ea883b0f4e225424c8497224619ec33c857502ce06d40d881b90ebe1b8c34c8713116222cc427880909ca144c04a8785009a07e212fc0e7003e097421685c1091e12bc05b841506d2014401c8033007a0034166827104be1e9c89186c905920eb426691bc84bf17043eb86b90922380a073c01f04ba10b424780b70066003407382f304be09c6179827084bf133470e40e7803e1704257841506d208bc327803310e222843e787d70faa440c3f9883b0f4e225424c8497224619ec33c857502ce06d40d881b90dc61d7c34c80e7068e0d1488d81830f561fec401884d0f1a21dc96f88c109ca0c3c2ed8281024b013c13040e7899a37aa05bc25d085a1704028864f091e12bc019803f007a007c00680b70bea039c1728d92816f00cc01e80b71b2d039e0738248816f003401e803300a2049412e842d0b82193c24784af003e003c00580b7048a039e3e7883b0932141c22d8d9d0a12039a05bc27b04be3fdc05b425f8b520d441bb80b7816e363a12ec03d0066048c2478da3006600f426684631b3d049616682ef05b236642488d9080a310b42478033007a049402881231b3a117c073c4cd1b3d02de13e8d9280a3123c21681250b5a184432784af006600fc01e801f001e002c20980511b1a367411785c1012a039c3e780b70bea0d941a983511b32365c1d083ad06ee36446c782d90566091430b87e704ba1e12073c5a70c22104c41d87cb0eee125c26f84290a1502de8998da280a3123c2168125006600fc05b842d091e01441b082350c22193c257801f0826170420a80e7226616748c387cf0faa06d43f9883b0f9622541a383450932125c33d86e902d615d438281830d3e4b543d540e7885a1704247805106c208d4308864f095e007c20984fb10e222843e787d70faa20ec3e587a7112a125c891867b0cf2039c0da875f0baa446a028c51f056217041b4803f0066014412f85a70c22193c2578045003e104c42288990f92125c33c86b701ce17542148c71048e09ec3078e2081cf002c2d384df087604940198e0708be039a28fc2b1007e00cc028825f0fb221c427dc2e50066378a158c03f0066049405b425f845e36ea028c125006600fc028822f016f05a46da40518b7a1844327841300a202dc3e5405180a2007c2de8cef0b5a) (ReplayFast.packedGroup 6 0xccc10e863d0e9e1d1c9e393a9164e01d49c5933316614e2e3a787470ece21d4527856527161cac3d783c5101e10229e3d2af101e1ebc31e8333043a2c9c03a938a8eff1a243bf53c5897e211c3d64e35a782245a073c22101ce19b439c8e34a7870cb44c053c1865a24629dfc221277b1d842c5886b1092051c2a08673097d4eee1e290f8a4531da410f854524524aba9dcc14303894ede31e8c96a76b1d3c3a38b3127671a0c39287270a564ec61e290e0a75f157c92353ad86662ca29d5c07522754ea61998b32a74f0ccc4f653a586662cba9d1c83708ba4a8a9d0c5cb248931f663e86bca73f0eb4162539d8c7612229cdcba706822eaa9ccc76507c618ac33785450e2d498e9318180a72f1d942c55395817a295a9c9d1f923c11eee10e8141017a1eea9c8c63d191332249c88335066225629c8cc89127e0cb44a04c8986760ce4644432b92ee0cac4a451b18c76167c3239003087e3fd421a843909e646c29c7c17507214e364b281470ce6152c25f538b8302060c0a38167165613cc59653898a5213042b847bb87ca1eea9c3cd351a8e10fc2985085a70a421452853858282050c59e52c582ca1ebc44f8183051e41d27dcc06705513df6110858b10d21bac0a0912708d207c407f81be9eeb0a3c1448f749a6b34d47bacf751efa3ee2298c53125894e0e38787390d794e060a0817e9efb0d841b48f7ca6ff2d0c3378b92903f207c09250d5a1aa11ca8a5c1a322960efa457c5a50b461d643ab875309e204cc34888af09554df60b29354a277059c9b9913b030535662a483df21c1067600c819d1ab14dce0b39372a6f705946cd53798a4e14840d284a8a6ef1d944005375a43634529b9c4230d321392400c22110013dd669a8eca9a8f351c7ba53718aae149a9b7c2a904ca4db61cc82aca6d72cd41e38b48a6d32cd41eb8a52a6cf0f5c87c536583ea11ca9b1d17b084e48e29b0c14103894d7e32082128f231e4403d50a38092428c65e4129825205da9aec7590eae1d4c1c8935b876e084a9acc54b0e2d4d5e3b1927ea6ab1da49264875843e05041eb887503014d4e0a392af243606029a8c13504254d3e34d81652231445e88b8182a66f4cdc15452bda57a14129a6c3d721c14d2e1e28726a69317742185347899a443c2618f330246430a9a2c4cd214d39a61c982789153009440d843f009222a2733c175071d35de6bb8e67087e39a29a1c4c308314d0600a8088a67f00940148d889d373ad46c4843f1d354cf61f6872a99d333a43e9533b844a162c87f8102824b17740925339906e11ca99bc26507314cd610c83df22f54cce3419244a66313e45e9521f90b220322fac14102f914c611f85f51b4a0d746f641e9a43e14c20e2c1c503d2071a0f5c02b0489061636188a30f6206060c281eb03014cbe0f881c0a65b4554558532985c60b9c1728e90831306240c587848f77152470387bb038d4c9e21c80f506414c866dc80630c8a35aa989c4df0a054c462828503098213c27a9c2d51ea54c3e0d18690a60b1d9c93f52c980be09da169d2c905a549fe10f927e9f43133420c4f759f423b0c1b08f74a5df029406a525780aa13c27acce4f05da3e7a6dcc06304e9369e6d382851b713d5e02f92569b5336a48d682d51eb210fc7ab42d39eb60b4c72c47db8fb617f296ac8ab1b5336ec16a8da8a5930bb416a8e44a58b17d46de4ed18ece087c768509f843e18523bfc74f0e8e427a320c2070c820c820ccc1990efd13b603084ed08754a961d78352a533088434d81650eca162c43592918f5e1ff444f8d9b02fe0d8435e436d828e19c41b6528f8ebe19bc35e528d89f21062940c05700aa0e42936c76524d708842c5526582ca49328a3c00b23d1207e3ef881f228d495e1be8276a48b1634392521d899a495290bd0f913f9482e23d8063087147a605081cb01b146f627a91b1801610628d6cfb722ee36ea7f0c00d1fc13b4676892d2a34b140c28291a18986463a8c3caab230e2aa2320c3b3015619028ccc3b30591461e2118aaea2ef10fc7cf51718eca1ae230ac4090c2a203a8adc21f1059452e0988212a283089c35c513f89e6259a89cc16702ca2d4427b8b54a24f47e42c551258d42447e21184e4a237162c0a391f8a21b05fc0f881bea1f3089c41650f3841a046a870d1ff22b61fba416c7691059428e8d0807ca13f15843925089967a2e143378b828f7b050410a87bc8d731ae42c55085828e296a841c477025541e62678504a0eb1a6c360501581de0c82802cb2107b22cca7fcc66f20e13e767ce8b6787b20f1c5b34ff78146035276dc5a30b42167c3a78edb06ee0d4400a81a304f20c741e04d179a2e053a7f0c01301113f3e0fd820702353e765a383cd166d3e6e08a802d01a902b63a78477015a11627c2c22903b93dfe23b91669e8f059c9264f3f80b210e2791c65102420d1a174cf2305d60ba472c4f239c9a0bb47cb4f1f81de3bf6114811a868b04841a24ee5913a1af276ec013058d3b6e3a783bd077e0c74769c0ab058d3a5e18e82c48f1f12d43c7459d805216725fed2f317f911a61108468921b088c93244b389662432073c75f01cd33be2de8cee80a316dc028499580be265274ad2cf259138d63b0920a9c5708748704d25844649aa650c1351a4914c62988ca0920b16ec4824ccb8052332a638c4b318e1))))) (q (q (q (ReplayFast.packedGroup 6 0x121c31e870f09724f4c8e8874f0e8e4ecc31e870f09724f4c8e8874f0e8e1414344872727af0f148ad53d38c7a2c9c5508079090e1d3c3a38b2f0ed2456c23483c50e4e2c843448147165512e6056870f0c7618f424384b9065a18f49f144b98c5e2ccc5b98b7d1726087c3b4858b10d6219c424882f24f610842118b8927ae13d45a38b85028e14fc9e984b909754f5e5b993d70a094f8e5e493e1974a4f7e1ea915aa7bb4f74196833515914f765998331156d4f6e6138c190ce22f8245ace19116a388a9eccb3b1c462d029ebc74f0c5e1d4c5ca8b9316fa1d94110858b10d6219c427882f26e6388c93d92a317122e3c2108443093a4f56294820509e14f4e5c28b93168e2d649e8c53f028e08840b29392a78b03a47a7c16b1e9d02b6387848701594efe0b3927ea74319cc05c4b9f89e62e7a8e8c32d066a2b121f1c3e322b5449637283a6a1ab0f748bd4f59913e223c9ba40ad815a18ec31e86471eb244949cc90d5065a1d843a387531412282c50183dd044e18ac2a2920110d247444478a050e2e0e4c9d05399865a284a86ac0ad065a4494056863d21a944967ac8647015a18ec31e939927060cb43a38753176e2ef45d0876307ba18ac957880f101a213c44793b717821a1c27a86db17860e4c0b39125174d4ede2a586730e2d4e8633486daa73302b431e939927420cb45e353a1815a0cb43af9399015a18f41ee821f0c561024407880d113e223c9ba8ba0a7334e0c056538ba55e02e29c1c3dd22b54a0e2a28761142a4a0c9cc536181824d829bac66f27053d66056863d1eb249ce19a832d13b547463b0886b10d2213c44792730e2e283c33984f51419435650a85450ec21614434888f2732280a7acc0ad0c7a0cd47ac832d15893d6611087610b1621cc40a832d255e2ae27a7c4230d424352735c54b028e19cc9e2817e915f0cd41968abc90bf140c411ce6b0a0902b6387848701591ae69ba92ae88830f6487040ad8d721c3c31d863d0c8e110405693ce8973122c8c740ad8b3e1d1c3a98823015a1b6c2e586871db60a9c15684fd00ae044408c88af02ea09e2056c74f0c5e0e4c9d080ad165e2de45a18b5501d215e410f92af02ca203c409880b0f1a212441b81871c464a8c2398b8b0886108c2948527170e122c24e852b170219cc25c40ad8dfe16843a787610442162c4338873105e205487c92af078a0f7c8028f9d1676294471180ad033e217c5a04823972248a405c44418c7a46b431e92170c8e1ae44118dbd23a201e42cf87470ea6110436d85cb0d0e37dc27e924f1cce1d84110858b10e6205443587af030605949578b349b7b2acc9148aa290472ad41988b30888318f490b863b073e3d648e885cd0c7a1d84110858b10d6208c03c859f0da236f4220924f17a60a2c1428f4f099a3d343838f489b7b01e43b082210b1621ac4118441051636ec6de870921f1485e9c58aa89b8f0a2c13e8dc6a34b1d8492651878a7215145c54f598c5e46948c384f51eb1461e5508aab1566461c07487610442364a8d2c54515653d665598aa3277e2ab235cc70f090e1ae431e93b71eb21d7c35b863b0c5e4f448d2921707b21d7c9e7821f16862cd434d81b4a34b1d4c6b28d6b23494f4631d8f590c161adc2cf83990b9a3b6c8d253cf93fa27bc9e6c3d921f13b6e9058f3f05511ae631e863b1db64edc2cf86b70a0619bc37f862f0ea64dfc4f786b922b6151473381750e12482c988907ea797130c2784edb8c7a3b6c3875217a42e087c204915b101e204c5978b7916aa227c41b80e902ca41d4239843f26094f261ef8a5e9db719bc35b86ff0b421d3c1cc937f13de456c1e283df1f3a294476d819f04524aa41df82c7014e0de49ae53b793e64e865b7922916714e363a9920b04f2017c27846b98ebe1bfc337937f164227bc59d8b350442151407481370d36364c21f86b8a7170cc45934f598e1e121c31e8f58a6b304f445581dca66719bc3368b3c9eb346b47ac92d5956647461988b2ea35b276419889ec9eb3456c1ec8b2106622a8a7a5c75f0a8a08848e88739036939ae24e918e9c6b0a3c14182891e951c3e31e874f0e8e4e74735870f1eb238d419689852666260a71acf590e1e18f47358e35273a0cb44c184f912e225ec9578673028e152c4078849097d3d663878e6b273a18f49ac832d130a1dfc4bb938b27221c3c31e85a1235a0b9c7ac8bd325aa02427acc60b0c7a16842cf80670552482c6d488ab1d2a10fc7ac53598e1e18f47358e35273a18ec3af821f065a0f744bc8977081218ac407880d109e223c8d8d373121225f4279897aa35b4e44387939d0c7a16848d691b11fc20b1c7cd82d2a36302446dd88ab059e37428d6c0670c1618f42d0859f0552482c8d682cf05ca46c44558e9a92131d7c33693588e1f39ac9ce874f0e8e1c3c4b78909266625b2484d39d1cd61c3c4b7877f12b639ac9ce93910c161c3c4b7863d1c6a1d9c35b821f0b3e25940a3867118fe259c9c58bd312114e2e3a78747274124263a78747055a0aa41cc920b231e122c2c684bd0e56212c1e289088e1f39ac31e8e35273a256c3b1863d12b218ec4b192af07b2203c409880d1092227c41b888f0e1e25b427c938c8e1f19bc95186bd0e72464c22e870e9cd70ce49c542d39cd60b4a9c5d39d0c7a4e9c9c593b6a78f02f41ef8dd2a717) (ReplayFast.packedGroup 6 0x38148ad83c527f608845b09396a00b3b4c46c863b0eca088431e80ad0e9e1d1c8ad83c527f64774394852b24022d86433882f16c24f645904b61a7fa0f1c5b08e2316b922fe31c86370eca08843ac874f0eae1d4c47988eb0ce2051c63f91c3117e08f49c788f49a572c8c5a68e2316a523663b28ed3015a1d3c3a38d2b200a456c1e288d90d021c9a46cc6390c6e23ac8e691c302ca0e8c46c50058eca08843a78747210a456c1e2936902ca1a6c0bf8c7d0f5e19a443587290a564802695ced30c7a02b48ad88ff91fe295652a8d2a91ff0f1431b874f280e1d643a787570ea6470c45f823b047a23fa52ac3d7078e2952769c63d200a18dc7698b9316864abc406888f101e227c1ec937f0ece1d3c2828c9725821ce45c391931b22461a769c74f0ece087c5c98a5f07be102440987c1101e1fe45a183fb26fe05041b5833f23a63b4c5b151d38aa2474a802d4090c7a0e6480293dd026e2d62802c63d22b60f648028b35066204dc5515409a81202b4a058f9d22b5502e9eb93fa87170e341c5817104e95026a048b4726ce298aa04cd5924522942a03c34b1da70ef476983bea80b0f345a4540382b2421478754018a8e4804433882f1c464a8c4fd8443068f156c1a3532f8ec2050499753f19b72463a8e6c8ed238535563a78753069623fe9f88390903f23fc2d948018c7a02b46449089244e4e9c40f8801239a04dc4ae4c97a55e19bc6aa413784424e5c8e08136900318f491393a721120884644827b015a18bc31d93ad01c64e5c433882f08e6325c1998800992f18f464b93a7a74e245a40fc63d211202b440f8399239b256c9ff892b239a456a9ffc3d722b547361e283c727f6257a7bec3d72399207e7be8398900308849cb886b0f5e1d944748b23238620049da8e2b103d3df631e8c97992e18f48448f7d27f24f5c31e80ad27f60ccc9fe90f8a48b159c92253fd878e2c929fdc74f033e4aa41df823b0696470a7bec76507ae3df29fcc333149d04de3b28136a7ef09e415553f5879a43e29f9c18d079e45f23f0c0c50fc14fc610283c2a7df1d3c3a3856726671a0439244b9a66612e45a3532f8a924cba9d9c1650d364eca9f6c239047a0e2a9f5c61b11554e163a787470e4d4cbe10a920110d621a43d786eb23f34cbc0bf41e983d248028e6c221270a47e42a191bf03e247329d5c21d27554ce699c8812a7d3128c6c753e5878a1caa0b5c16b223d353e6a793728747087c1d153b5913e1b0c33492c091d723ac2d953b3828e19c463e53a5a10a4e9433f86c28fbb13d484244e3a6d243e21d1c14107ae21f21bac6a102ca1d3c3a987ab0f5e1fec426880f06e6138c957833f09162e4c33e8666868f128c290413f8d36059410f886b10ce21cc3d787fd113e21dc40a817f03060dd41b990750812051c09f8047074609843ee8346a7634ebc5c653a594ba4d9c59f4be5847a19942d94137900204dc5f29074a73723542d948f191e216ca96fc8f70b6523ce47985b29eeb3dd429846c38d4205ac3a78753109e1ff436152458d021ca28fcc221028647e48df4d4f8d3221346a75163893e14120c2c1470309405612c92de8e6708ec11c9014830b19c40c246c389c6458c245833f0ccd1afe36187330d7d231e46385b28d831a64360523d865a224291dc3311655489e4b68333166144e6593833312c142269d2896a96ff1d1c3a7924496eb1d8491e4a0d81f6084a448c33912ed1c3e11383d7247512e6338908883d321ac434889f111e1af40e1c739232502b631e874f0e8e070c25c80ad0e1e1dfc34487270e4a0f14295855b0ace4e6419689d314221da411380c103d11f9e22287e68e1f1c3c24384b9065a18f425c81c3273202b49f28a0c815b12e40e180ad0c7a0cb450b44b9838602b431d863d0e9e1d1c50089ed13ea12e43bf868913fa1c94295855b0ace27ec4e88e23088a086c418882f10b2219c91388908973070c38780ad140227dc24393e513f9070e5ba832d16ea1c3c25c84870c7618f43a7874716fe1a243938725078a14ac2ad8567043e456c5de8bc514d61114060818f03861ee43758857101a2244398840896ff2dd438784b92766182c243863d0e9e1d1c3a98b7f0e4e1c941e2852b043e44e45e085050db62e841c98147174e059468a87ab0f5a1ebc3fd86eb101e4d842048a6b0e660fb49cd8372a27312e43a787470e1e121c5bf87250a564ec25bfc6830a092dd638784b92766121c31d863d0e9e1d1c9da8b750d121c9c39283c50a56156c2b38b7f22b62de25bfc3c5043e456c5c58a5f1c46063c4188b430dd605040e04b758c76087c3a7874716fe2de45ba87690a7e162c435884922b60f143938b3b0cd2051c25f4b7f8c16087c3a787470ea615e40748b7f1702141434186db16861c941c981470a5644e468a87ab0f5a20bc3c688472546388c0c384bb08864f9e5c5848b0a512dfe10f87690b16219c41792a30886388c5bf93e58a7e4ec6282874f0e8e4ec25bfc74f16fe4ebc52d8547269a2cf29d8c68327621c9a9dac5a10eae2cbc5938b2904421da42c5886b109e4ed49b98b2122b62cb494c83c707ae2c8c5928a4f02ea1e6c11493e3a5564f4e05382c6a7674ecc196870f090e4ecc25c874f0e8e4f8c34493d2a7c712e49d9874f0e8e141434193d38e4e1c941e2852b0662438455953b38e1e)) (q (ReplayFast.packedGroup 6 0x5ac1a38375090e27f427e86390c7618dc3f0844086eb18e431b848725bd0d1e31d862f07260d1c4f689f513fa27c44f980e909ee3d3c4fc434787260d1c22084bb090e0dd2271c3d722c90dd695f8b4316aa2e1c10f814706ea05fa25dc4871701110631d84f716f22cbc5a18b8116aa15e4074821f028e05940bf87ab0f5a1ebc417878d108e203c0c392af172619f45c0863b16f203a4317847108861d3c6528e230a564f9c25d43479b6610720b5c2510c7a070445f860d0c761d1c3a993a710020d1c8448c9b028e44e427b896702d6059c36d867d0d721fda0b5c96707264afc10f844102fe1a843d5884d223e4eb40b54251815a18f40e088bf0c1a18e431b87470ea6160c5a982510db6138c9cd867d0b634f3c50044e38c6e18ec31c82510b06183427e87e10b62138c47547e18ea6359489581751ad62f9427845b18b061d4c3a384fd0db623cc32e912b13ed09461c9863713ee23ac3a787470b6227bc87c8251078a280433e87268b630e4c31b89f711d6160c27e84e38ed208842d885730c7618dc3ac8757105a162c1e2886b10ce1ebc2718d15027a051c3ee8b3b164208a4074878d030e077408780cb0fc1138e1e2874f0eae057c0b2936b09c608a49f192a891d718e431b939b239a4f4447549f793ee2d3c59e82210ed220b49b38165078a0f1c1ec8a5b224e2d7c5c282290f36067c9ac4b538c7a070445f860d0e8e1d4c9d3880104420d1c5a986db193619f49de87f696a722fc0e0863d07262d4c0b2844096a718f464d8147044214fc9c948bf917e4e4431e848725a922fe31e88bf235a18ec0e0863d0c5e088490b84f516a62e3403c816726a92e365508aab0ed22cb2477c8ef0b6522fe31e91ad0b0618e431b863d015a1d4c63e8d2b0c7a485c45f8b8d066208845518aa50ed2059488d4d2b87162f9427e93f11ccd31f631e88bf242e0704368863d171a0884198863d0e9e1d1c5518251105a4d2c9ee4b8d95422c8403c81470ed211a247ac8f5238523a647491c2970720dc4094b618bce482a596c4230b16483493d496792ce0ccc5964b53955e0cc459648ffa22241d20b5c96302d6259a463c21907ae10223d4c239046e0a92220cb2306662572128c5410881070631e82510382121c9d341c184a218f40e08487244d1a360a080b8838309440e0868d09e618f405686370c7618e42438c9b0f52231c4b3869927de1d9c64b87f68f534eb4199913927562cb2346c251090e18f46448251038218e4056874f0e8e23fc2b286470a021c94346865d0cb62cac1cc938d054e1ea41554b2b8ea605d48c7920b072123fe64d88010fee12e610f8767255a152c1ec8c97101a1ce44479192838309440e0848709711f0e0a083d70a6d12e631e84b90c7a1d9c64d84f3074621d489c816700ea259a138c1670d32087c3b383df22f649fc407884f113e09c229bc2150b0e10221a3c6390c6e18f405688c7068e0ccc47444b9a7f224aa1a3c0ad23850706128863d03824fe4243892a8383094424381c10732085484281590c7218dc31e80ad10021d9c25c8c9b0ce20f5c3e19403068e3c0429585370cb60fc49738b5289731a3447586712805070625c8251090e0854842863d015a20043b388ff0812203c40987af0f8205fc0f8854d038112e631c86370c7a02b43a784b891f714a409583c2917f48ec556480196560ccc4b247f7a75225ba25cc3fb02b2421434584b91e3a3c3c7ce8399280e23ac1ec881e8f87087c1eb83a3081207c440987c122f91ba60a1821f07be153c8bd8587901e204c3d787c123f114560e087c323250d1e0b2869b18f9094631e80ad0e9e1d1c317825113da23544ff89fd0c76470c11389f5068e14544e888010eca15cc50089f30b16219c417927b0842108c4fc849f1b22463c4fd89f10dc61fda28ac63b13ea089c3b288d523861d3c6ac940114010d1e31d89f513fa089c4ff89ed0e9e27dc1a38515140214fc2c38867105e4a8c7118443275e27ea28ac2270a82161c4398815255a27ba1a3c9f713fa1d944e891bf10e620544f783d70fdd094631e80ad0e9e1d1c12888fb1722470c1a38a610a2a1ba4400c5670d024eec39446e9817248a45ca4515868e298431d8b7b17221da41108b310e9e2e0c28a858b10ce20bc9518e2308864ec228ac76904422e542a0920110e620549c54347966218ec5bd8b910ed2088447d91c30e9e14545ca86e90a8e4804433882f2546388c221834717191ba65c88b830ed23df405c45159ab22e42128c8010c7a02b43a787471da622fc59788f70c761d9c10f91c316f2094452f85050ace1a0439483c507da10245b188131016202440181971716128c7024197888a065c374915516c21452128c8f723861d9c1288b4296c3122c19f8d7e84a318ec5bc821f07ae050420488130f8220dc12888d9030e063c5c5855b22b923660e081bf08be4a8a128c21f07ae102440987c102822e041d1887522ca07c40b38067171645f40df8b87094a14ac0598fcf04a122fe46c8ed3015a18dc31c88bf16c2456c802868111d64a648e64b618c761d94110863d015a2d8487c939710d6219c44f882f200a19a432d86bd1c0a1a6c6955005878a4e125b0c6390c6e1d9411088f311d64ecc8e648bf9da623643a78747117e159c9f2915a917f3b4c46c863b0c7a02b445f90050cb6) (ReplayFast.packedGroup 6 0x35ac31b86390fc20db25c0c3b3174d1f86477811902222e34073824d1a2a2e045cb87590eae084c1d98c4c86db140c3a9836d0fc12e0618480c7022604345c04d15822a0c125c6c8ef01ce020c196864707322e341534cdd8eb21d5c3a9839104264a9463ec7590eae04c49a840b1857602c2626c7590eae2cf45d391ce97cb069c9874bab871a0a5c1c84ba781562cf25ccd0790e552e5e0ba8502971b0934981450b852e142a5c0c303170208ec3484b858ece10225c0c7590e9e1d5c181914b167910f62f3843c96bf0bec5af83770551133e3a787470e4e1cac2678c4c8c2b1d9c30a4b6b81da01925afc74f05fa0efc59e4b538baa01425a8c767213d2d3e02f832c969b1d643ab8824967b186c165424b801a092c9284a818452033c08d49f78bce10d24bfc1fd21e525ee076817100c925e600b8013001609ac87d806492cf0cb415449038b4247f2478c3c707ae0f6454048ef81ce23bc8fd80c7019a121c281890312ce0aa411c88f092cf140c11b88f182de23c2481c6390c763b6c480c24d23f923d6182830907d20b2a479c167074523be24388ef023607f407386470c7218ec4788d6b1db6002c66e48f18a0a140c3a993ca91df141428186390c761d4c106805d279523ae11d82370609071e1eb88c7062a071a46ec689194922fe1ec8ff8837f08641eb88c7062a06fa448c21907ae1624463480987ae0f64537432d8eb21d3c3ab87470659200630c8458839307249fb470f8e9e1d1c8db84cf0e551ae63ac87570c9b028404f8212866f1d643ab831d063e4d7a197c7590eae1fdc9e9913080bb017421c432b866e0cbc19545df8d32108c9b284e48a6f186c16344a39b520b3c17390031fea10fc6e843478156084a196d1a704f107262ef85e9055504fe0e480d881cf04fc31e816b24e618f409f816b094614dc0739399065a02b41a391011b664fbc282432d82d61d941968a030e1e274a073c48701cd14de31e816b027e039c2439399065a280c9418a1689470cb450a446f93ae052450d43e384b20c621d5c39905550d1e32380e70c7a02b428183ab05520ab41cc837d068d0eae31b86390c761d4c0418f3f06da0a9c3f0827886db0e6414b918f02ea2f941c8413f82d60cb409f43478c8e18e431d80ad0ea63b6c154850304721ae48e141c1844207a20cbc75f0a8a480209fc0e70c7a05ac09f88eb21f20f5405c413f87c618ec073863d02d602b43a7874708de1d9c10f813f06da10240e088131016121c404880312062ef453591c30ace0d1c3408bc50e52065c1f68baa86db0f542438ba08383087c3b38409101e202c40184a3090e2f045d0889f0ff21ebc0b580ad028e0704338836d02fe2e9c35e82cf03e21ce41d58bab07da4fea251c48714d504fe237863702d602b409f915b078a0f541e485371122128c11485670f3622ac8ca45378e9e1d1c9228a64827f05ac19a846f015a456c1ea83c9027e2244251879b0476470a251c901238504fe8ad83c50c5e193453284a3173a15cc10f87670a7e04fc90044a3972e4fec5cc446f82d602b410a876707b6102440987c108de14dc243890323860f6c31b863b0e9e22fc295853b178a128c8f288008a6f121c3b38537178111be237816a912323748e143e381ce18f40b58891179623ac1f180b891d7121c5e3489181ce18f40b5889127c2121c5e44891815a2244073863d02d61d7c475821f07ba4354406888f11de121c3a78a6b120618ac8e18347178a14e491c48ef82d60f74073863d090e2f04315890891d74e0c0b548e98a8a4382448c0e70c7a2244243821502d62f241ed90d510261f042a888bfa6c22e82448c16b07b6456a073c63d02d6039c297c3392781039e31e88e902d60cb40b5863b117e02b43a788eb119626148e183dd01ce260410f898521aa2034447880f109e0f744bc862b23622242073cd5901ce4384496897b0a5e0d1c4bf48eb867205aa474c16b067223a40b5863d117e02b447593c327be25c2475c21f0ece232c8e1863912e20f54204880f10261f04475892d16fe4fbc0e0865d0cb61404595897291d705040609361037e14ac29d854d030e25fc8ae897a91d30cb40b548bf865a0ce44c1485d894a35fa19bc977066e2af2423c4f317651456371853d031e14520f4c66f0eca07a240fc5472441200622c85208fef186c162453787b6050c2a685368f5b214c40945558aaa128c97346c381aa0b4a35cd16309e11a860b3930489771a04282444185aa3d521bad2cd25950d1e2ae93e884a308843b281c107aa203c3f741c182ca1a6c948416b838222fc30686390c7618dc31e80ad0e8e18bc3a9816b09f209445bc8b2f25be2dbc074867f09ea1b6c5c383931e9e2d52128c0ad038222fc0b5860d0c7218ec31b863d0e8e18bc3a982510db613d433f868511ea4e6c47888e911de207c1108761165909460e088bf02d618f431d862f072613d412889ed13ea27c44f993c513f10946317863d0c7622fc0e0816b015a0e4c1a384f50cfe1da4113874f257e0dd42208251105a162c89383c510d64e942b3885c84a31da41138251167e4f345c44441969a2c8c5968b5086eb19fc3a78b4b16722dac361880f10d61fbc95791ff078a2dcc295885c868f18e431d86370c5e23c447488ef239a4f1427a88f484a31b0c963416b815a18f40e088bf04a2))) (q (q (ReplayFast.packedGroup 6 0x72402783eb072d0f8e073804f0e9e0fac8db81c9069623ac17dc6390c6e0aee25d85b28313465449d93ff0171013e0c4804f0392039c50a82bb07ea0c1c17d81f904c60abc45e880310163cfa1a5c24d06110c6668f86be85770aec31c863701ce072447585b306320d2c0278189142a0bec13183330ebe18e4501917d017a154450788911656063c2528a108633013c0c48a1506660bec5018a051e7e1a6c180cd1f251d0aee0e480e7049a0c2418282bb0766182c073824d03120ccc31d81c901ce0c1409583092262013c0c48a1505f61d7c131882d06da1d3c5018a0b017a154403388911a56063c2c785271421098e19989d283f30ccc503418986da013c489892707be32bc492875f105a246c956866f101e203444f888f251e4b0439c8921232613cc2a7891e809f013c1b6818914da18ec317821d06661d9c53788db11be29a45328a6701c619bc1ec92af00ea203c409880d192e4c143d7889f0f4220dc44786950d2e05840b181810d7e040c2389375028a17dc8a841898c7618bc49d892d127a24d44978f7d01d24abc406888f102620dc407889f0ece325c9ba873923261174238404f93720624027882d06661ba43af81f90ebe23cc1388b9a83f3211c03a8875173e2e720c4c9b9009e0ccc3b38ba51012231c40788130f5e1f0443a80ff1db5013e4dc882d03920db41f1804f1efa085431d874f22f6204c3e0883703120fd40fc823b047a234446588cd078605040c388d883f308548bd880f0ff21ba43af86390c6e07e42d9866f028223cc1b58515067e098c279868b10ba26d2131c9b30aaa26f20c4c0e7031208ec11b8300831318ec3af86e9031215e410a917b1016204c3e08263063219bc0a088f311f613cc8e9899a86331d7c317898f131213cc97b86991321098e10a917b101e1fe4374875f0e9e07e4337814111e623ec1b5851509e60cfc5a289bc83f318e431b85b3113e213c4c784f313224ed48d8834b130d06264c689ad11e613cc4d7404f93720f8c1b68f7d0c760724073827b0b4a0934305913106120c141fa82af075a0aec1b7875f042a18bc3a9917b1026202c41b87ed0ce215e44698473081e138c18c82590462013c2ee839104c6057c87d87df03f2007c0c444e38ebe138c4b848d383ea03a41d189708ce31d7c4c684e38aa21f0a1f1c36d1efa26e410a882d0c7618e431b88d3130a26c44cb8767170a03a40a088f3101e204c40589c30ff21f043f683e30b6613cc345867113760dac271833f10ba271a1f1c1c901ce18bc3a9824d0c1644c4184830502ea0fd415783ad07c60e424dcc9b906da18ec4e680b907ca02f45af49b986da27343b1882d017223cc4e084f3137127365e589cc91f705643458f1c91df43dc8c7482d8c760db43a788fb105a36cc1b6863b0e9e23ec4168bc7237e2efc10e91ad066636a45e192af14d62ef440986e9028220dc5e08515178a1274317847308e2108422188ee936f013c131482d86da18ec3a7882d11f526763b28dd1036e4b9247dce071392248c3b389cb132624e46578f7d170a19bc47981410dd2203c40989bf0a2a26dc3fc87c1138a0dac24e833f23a626740d588fa9c0f089c88b89131236249c956881310de381a88bcf7d22b52efe1998bc8942f01d40c0493182ce445c9604901889a4caa35cc3d7078e24c217dc333142d072607381c9239a452c115863b20f20db417d82ff039624047fc877f0d7124063ac8757177d0bee8e680e7039218dc1b690790456452c17d8c5712020c0a5dfc26b22c20aa25afc3331772461c5df42fb8eb21d3c3ab819f25520bec8e78b5ea3bb156492351cfa2c23fe28a5c0e720f224048984bc386662f248be8bc296bf0ab48a5820716bd47361b6939ca37f0ccc5d051b1a5ba4b0424586691afd46b607180e1177946565e389c8838f05040e3518780ea374a505c33313a6285c9e38a0a9867154429d854d186507261b681c90e9e1d1c8c392ed0e49461e31d92f08eff0ab41be82a88d731d643ab86b9141915862b0877f171b2e348e141c981ce240483c836d189a33e40e49187014200e406947bd82ce1ef28c3d07901ce1d3c15682a916be438c17e867496bf0ab418180a316bd07261cc81c8a2fb19bc3af8223255a347c96041c383864a3a898c399226145960518302a2c72274947515d844a4e5a416c225066620b44048a651ab22e928a5c0c92296067c0e58b3d0605452e154837d01921d643ab8b5f042607441815141833e0fa41df5131855a0a9c02b832c975b0ccc87c83c71759446e3ac8757169e47d413c4a6d866629b25e5c3331795444633786bea21b04e425550f38aae1c9284fc69b1fe941e630591fca00b1a6c30a5003809e4d227fcc02d011119c6337867113753fd63b391409efb3df41ec83df125d3df649e83d7132d26e6492893b139a1ba44dc4f3f8666088c5c289d307be285a76dc21502824432769c7670a561f0a6e8c76500ea49bc0fa933a908f211c5d84db38666284a5e3c333178d28561998a149b5336a41998809174136a64c983d7127134ae1548b8104d603ea68acbb70666269a626c00b263d2e363a7874726652e063ac8757060a0ab4154839906fa2e0410944d18b464de20f1c1e309a207723f3c0e90af21f9a477c74f0ea64f521b6c48706d91f86074831886db23bc5c680830c76) (ReplayFast.packedGroup 6 0x39c2119c23301261dda108c0ff14d9080e3c391fb0406318c97f87868407019c108857b0406160408d84889183170446088ca9eb31d8c8bd880f1eb22032343c123096a193c24c45ff8b760a3440d929f0bfd098e1a0869b0dca458c3fd880304c519fe343867f0b6506a62f18434834b06a40d24f41805a3d02213c711084e2e127f4c42708153f9e0a08be89fcb00442d2841a8e7f17e439f4fdd83561bec1df4fd78b46105a0d2c1a5003917662ec84088a53081c2944fcd835649a2379c6f30dee16ca7e4c5c109621c2c1b288ca8e7f01e439f81ef03ee1cdc88c46ab8bc21aac2d94fc380664a6a7e0c039014a034a7dfcf4919913dfe07e80889efb130c62e4f6389aa32a27a4c36912093d162ba85770c9e124a286c50d22453d06052801c9e7f15d42bb812309293b6e3bc8881197900fe01f85cd22013b4e38485bd0c593a5e916859f249d399e1ff86a90eb501b6057806c9ccb121407791151b9b018c6e64e5f8c1218142d946a78d4e1b6a6a0c00f1a81391686e82789c8702fc9ca4e35928601d44ee4e07943201cc4c54dcd8bde10e26e4c35f1ba9371e03c8077123537165b98b390cde2dc26e1c3b5250d34ae31e91151a560c8a6dfc5a70b42183a60bd3db1b522f643378c169b7317049834db7947e01cc4ea4db3802603c413b91149b5319b49d04da785fa035a6cdd041206a118473b46618d561d6c33084f09aeb0da46354d2b81e20b2232cc5e504ed195e32c86570eb5347e14b808e8d1f105c2e291f28787172c34741558de20f0a0a9c15302aa478a1d3d2a1074d33be07492088d471a9435185b2999710340fa880f0f5e301a63cc22318f1331e1118073067631e693c8108980f08749444bcb8ed61c92040ce2706c2392203fc33107be22da000c081000201fa5e3c5eb0eb52f0697a8bc0825f3814377812f0e4927de0b483270c8a27da5e2d2f3003a478c02b8326978709f47e44af195e22be25e0c3c7180d2ef65de8bbf96720f645b94bbd87aa0f745f041038446040c91b8408975b16a402e4af195e22b324cbd019132e3d7a578caf115ee45f44a44ba7807a10625cfc3d90ec610b49574b9d8ace1cb25c0cddf08ba376a5afc74f0e86192a5a2c74f0e86054432544bb844e12ea595c6090c0a094a0a8c6070c16094a0a5c1510006052a120d32b048129be1448a0294db01242db828f0baa10fc6634a69837206f47714a15984a0f7c5444a118b8231e2507c02719dd2656098899485b30b4c16c4a0b8dde4dc2503c63524f5281630d8e96920b00944824a038b7e332a4ebc6ef275d274e3598e66939b17bc6dc49c38c323dfa035c4af00d506d63af81b49383016492b49bd9f421c924dcc5e9264126d623d8d6a932f0a047de454f801e005404642df85be153a16cd0ef132e43c416c8e7a932300cc7d042df93220bd416f82f11c8926464c88e4d05b639924c8c2f3132126ce0088017011926c602c8d6a935f060c4d6d21b0809267602b88d2927740947b082811f7d2486077811a91f724ec490828d04fe3f5a139c5e904e5233647d88cc93371fd45b74997a1de0b6c878499185c20bd47aa498d9bc60a347b648df91be3f747db827f1c41237e46f8dbb0502372246fc28d11bd26261109392930f01e40c1493b9b8a36dc1408e1a926b395c13f8e5e924f35d41408d86850f395c1438e4292433ec41438f4891f738d46e38da68e53133439448df9e9a0a1c7db48db8b82412246cc5bb21a5234e2f4827491a3194433d48cd91a237844668daa91a323448d98f4091a30a3413f8fc2919b0a341408dbe9197193c33d48bd917a38046d882811b8522f645e8f95050e3d1245ec27f051a3f32448cde31b560b6c6e6485d8436497a219c4330a05211e18e8536905b01240238fc0903f199488647df8b7e091a338c6970ce11f0e7b58fe905b641123abc2d302d51ae67b182db1fcd1a5e86b8feb05ae3db2338cfe5204e0b6c7b0458f8a0a15569e585028a9f3a447f982d91f2d129e09984a68a2b01c40c144e187b6101225dd23122b111de34c84e087c7089c10f821913ad0f0628284a10a050ea615a819f07d20f020d1c74f034631f41e1436d86662eec8be8bb286970ccc5cd430186024ab217dc61908ee115215dc7590eae186c1658ba7014e084a131cd9b03e20ea2125c55b0e490726295934c831308940c4404fa39a039c02781c9045618dc131824b0a9e106a131d1cd01ce013c0e4822b033e0fa40ee834b229907e63378319255d062605e881e809f039c02781c909760624475856101ce18dc0e4824b083106260c482bb04c60f8c0fc82fb079e0ccc87c8a1285f70ccc50142bb87c60db4116854f05760f140c482fb066643e453542fb831214541b6822d07c6153c17d85548577039c0e4804f11d618e431b874f057515562aa833314c915568df8333173626748ad454f8392039c2a7834a8a2b06241b6919507c62eb405c42bb857646da0c4c18901ce013c31b81c90976092c47585610831138e3e0883711b106261b681891246244c9b3891a831312ec1b684e3031224e435c915a83130db402784bb09c6062411685150a9e0bee07381c9009e23ac3a787470ece1f0c29582fb0e49153e0e4836d01ce09343058305167a029c7f08b808a2b1d3c3a38ed30e55138e4c9892f13120f2c8ad44bb81ce)) (q (ReplayFast.packedGroup 6 0x248e11389229d2f0a4c74b457b8af64462905c0a3241506d611081b4838f087c0e3432f8c360cba64bc763192d446e1f2932e8bd317a488d52518ece41d2922c5452391398e73182d71c8d48ee199840ca4731dbc94a523799e6140a918c76300fd447e11c823b2241249e0c68188909b038c63c4287850e249c6b9473189f20e7a220c4411f2d05f610e807302f91c5e3b38c788e2b1c5c398871488e7108c417884d08e61cf488f50ffa1fe4b8a913c5e5053646a21ddc3bf0776488e30f88aa989f1b0462792e8a3bf3094544853d183910b63b1842d080d1be637a86f91cbd29a653491dea44305d43599310a43732bc20252178ee247ca906c7710c9512ee3b484baa4170bf46e1490b81c6242a904c7710c1a47ca903c7710c1a1b6a353c6a709f93ef613f8fbca1ff43fc40b47cd8b16219c4178e228dc31b8436f87cca4031bc41f591b6a3f31a6c35e46ad831e14ec1ed86aca3eb038c23251e38eda192a893c221224d474e027864a924308a406789209fc73f8c7af82db20351fbe1ec87ee832f08840cb4b2d8c6a2cb28e7c331239133be12c8ceea2931d8c63c4ef38846281a76dc44522911c4637187630e2122de19c80bb116d082e105875a936f08bc014809524e1265e11785bf0c264b6c12446c99db61b2249ac5dd136d0a16142899686af3bcc1ab47c782ca1f1c92d4287850e0a3449a45858eca16128e6cfb506ba419a8dfceb31c3e03fc82151b3840a07f40f0472f81f21cba8d8d2a122a945963b58b7f0c9516a62cf85a90c0a4372896d255174e077a832cf3520ca0d8486850638672254a830c77523e5417e5c88b951ab2298282dc033011532d63ba848891e30cec4b046c98d9223c465a43a78dca0e9a75ecf1b1f2e0da4850435b86b60d941ab435ba0b63b3c1ad8ebca0b70d641b38f80957b0ccc55e41a786662b12058c1a70161415e1f583e9076649d42b650538c3e0ed416550518a8a14fc585504f82ca4b0a7f6c0e90c6a364a506c64d14193e264a1833315713dee4ad833b15453de64aa833512d93dde1c1935a9e3b2acc51b8d59156d3be68b488011df13bee4178a069df304ac1914ef78cfa1a0c2d94ef5a2d204aa76dc3df0d912f0e5c19334850b2f0c7a182851f112f0e1458bc2809f18f40274e7ba2ca0c2221ec63b0879123e24784189c871db48f948a7878a229c17182e8914f229c7b682ef1cf537ae0b5864a9bcf379c6f5893f00f2245a6f5c07700ea27626f3caa912c201cc4f94cf38d664e3a65bd00d06ba3bba24dc49b2615310e72189608423008410844db815211e422b400988c6310c00484db174d0026231800918863bec8d68ef889b7453426d85c520c5310e004846108c6310c6f3910f099a3be2621c5b708c6002430b8c43087e443c77c8ebd05e60a344548edb01fa225c23692f09887002423084631886167477a931d20a5310e82c931d1ded167689684750836002c0068c43087100262318461001233cc006859d0836133465b459d8012133400484630b3a134c833459d88c633cc2309059015e3fb420780090b3a37ac2e685c51ef6418c09385d50f9e22143278f768b3b118c00484af0092185c7bd859d1eed33ce00484c319e600242318f1c99e73de467980490c2e0024257846309a61334833859d1ef533ce004846319e613348294cf399e6168420d800b08c6118400485a7087211d426690589faf11d421c4f7999e616840048463099a37ae9818dea99e70024266846319e600247bbc4c320bd33ce00484af0916048c7bb84d30c2e33ca7bbc4cd00113c76266905e996f416489690528b3b048c2098027045e0da4093859d196e1f3a679c46108c641647bd906720be116c32781270a0e33ca035c83b09310026004800f083100267eb8f1d00ce339409e846108c602cc035904f235a3ddc20b9315083200247bc9056a09f01ac7eb8f1d027a118423180b300ce33948278f770be2105c98a84190012417a035cfd71e3a019c672813d08c2118c0598f7720a2417c82785f100d5414678e813d08c202cc8d6905b082e3de62d08ce5225a1064006804508b24184828846d087e3de282dc06719ca415c035c417262a01ac20c4f7799ca12a42738f77209e37a482d91ad8b8a19da827d20320c53dde7bb843f20a637a48274f778b6e12a426f8f771bd246c47bd4f778b6e3ddc8d6904ea363414c8d6c28d1db64c2a7bcc5b71ef241441468edb112d46563bc8896a09b11b444b4f1d88c2118c6f34de98a2e12aa6f3c41717a610642d08deb1bce00340228dad1bd13bce1af836506d23bca1abc35706ba0d8c82643579e3a0d5c77f519384ca0c9a477c8ef2255335e006802d00624942454c28d1151107e0f0841f03b91b264788cd68caf1b2432b457f8afe4a9a8c3c5c50c1d0d5632f83548d5b030445b43a5831a0e920f6c6ad0b65042e0ba86b322560e44132839e820b04140f6810a8f6f05943db4c49825a31241418cb8a2c71d8c0c7853d116d34c61b08f6e87a334c4182426387a2098a1a3c2c3014e0d1a13fc27f1bad45462d385ad06a60e2a8a5c39f071d04a60948212a263167c21d511988021dd431e875aa22f0f64337836aa21b1aa41c650f18b8a481a877d17903b943768e1864aa1af175c2fe4feb8d9a488a491c21f0446248a631c635278929a65348e2d0376) (q (ReplayFast.packedGroup 6 0x13be2778502a6c7084c2778176a6c30e6436bc6cb0dae1c4a9afd2b5058d32d68f991d919694ca68958502806b0b3401f8034a2af05443955071814e03ea7cfc9d30a053e161028be5068d12463a587590c95053e248814e9eab05bc6b74ebda3ee140a698c0c1017e24ca536cfcf1f090b0e0cf82c288832f1c33143358eda192c05680e7238619f45e342eb814a116406c85a722d60ba612c812d042643ec72242d18ed61c9a01ac2cd05d2110401a82d4827f0cd47aa403585d20b4416680ef1d7a0ba416880ef0882028c09f84011fca0b3401a8a6d05d641c2536d1fb22ad00d616682d108020ba40778441006a34c4732811501fa04fc7cf8db11f2e3e3c0118a6d23f63e527cfc2cd05a2100417480ef088200d46988e65022a03f409f82eb1b763e7c01191fb26514d6e13b917921f6084a994cfb7051e428c2da91fca0e347ec08a8db1022e3f947ca843f1f1e00e48385157822a36ec08b8fb7087e00e47cf907181b205a403191f6978b00545e24ff3840e07fc0f04f5b82164db413b41d387ba0f6c54641cd83a607341094441827e4d6c2204035822e00d2698c13f1d9a0bac76042e9827e0ba2171c43f214504fe69882e705c60b9474882d1059a04fc7ad80ef1d7b0c9c05691fc827f3d6c17382e3059e3fcc168831b213a16ec14582e51d22028c2008fe5059a00e408b80d9035e47f492a92ed0b4212bc655819f0cca455c00e8f1b1d7a04746354035806a455c09f86649eb70b9c17182cf1fe60b9474882cd05a935d60918d749e0341c41b48f009eab0ce44a44e0185160a2470042d580723fda168d329059a0ba416a82d105d6240c7ad42d5a6520ba41668f9705aa240c7aa535b85a20bac7ad5359804612ca9a8c59f04f134c617282e705c634c2994d32905ce0b3c17182cd12063fca9a7c37906a14d2e7ab82752693469c958533b86ee4c92481c903115534c68fd8e90996f454c13c4937a34e0362497c6d30c9501961ff82290196031408a810f21f601948bc8212923732dc6984913926e24bc48d8149122524be0a18147125d24de48f898f028224da129c2530e494cce4f889ed13e627d463189f8a1d33dbc8749048a573395495c8f68a65f082410081de98df1bcc29047898f1224d23d1cc6f0f454cae1988980a6430c141d98308996f0da465b46b98d7240c2966c37525990ace2e0802b05654b36966901aa63f1c1c460530f8666268a983c9770662252293cc65f06a1005e00a80170026181493c4b8997122dcc5be8b3318c62d62972c60f1b7e36841fe82caa5c70ff437c8712a5bf0d8c1b28eeea09f02dc1fd504ba09604847844dcb82da04ea1decdcb07793dce827843f20e92cfe59d8b3f084618f45908a07105e219c41546f78452469a294c3571ee63b02228c4510dee14a423f40618e2601844da466580be016c1094139827219947ef52db804e06e489152d5876e084a1a2c361068917d610c85f4a5973dbc823828d1bc94aae22c84570c3a14928abc11722ad080e18e8b3c80c3080c03045e78406179a017c203005d241e1018906941b080c5064f7784063dda094c20302511b4e10186d2868f080c1a3435584060d52253c203094d198610186609a33080c68c464d84061932722c2031c89486610192189ccf080c7334d4b8406352a6d0c2031b4102de10180b68097080c025465f8406197a8d3c2032555455e10191568267080c099516184064582456c2031159454e10191a68dab080c36a48258406454a3adc20310491c4e101875a8427080c109457d8406018421c429b80ae0a6c92542038afa1c4c10152c7a1c22d0a442c64f11094a7e566833b131544de266848e9a8b006416441578016055a642c0291b7123462e0835f11a121f63838a108f0f087c43e45af844e1a6418045818db20e7a2bec5810afa16bc22a878723f6321267dd29f17f5323e58e866f1635215e0058cfa8e932edc2a28bba8b5f1d2442b8c850b4216bc2d691fb21b932166428c8f08be3512642c46308ba321242bc5a10afa16048948456904f1d4c331473b8832105c00591368a27063c2228467104e20bc42b84710e76144a7dcc5450fe9386610f8ed1200a059412c85f11f724c125bace1910ae219c5ba52c3879a4382043c00d010d071e3b18551017a071a95bc21f0ece4d3a953c33306762b12952c4c324054a862a2853917e54a7e53b853d17e53bc61b48ef090fb059c43e529b99e60e6294cc165135d4a562318f6ca52713e498a4d699dde3b7c1af8eba80c301846b4529181760ce4486402f805e077a7ccd17903bd18860578621058d1cd60838735256e1e627b9cf9906c23dca944c0f700394a0e3b1862b07ba4d8a93dc1230931346e2d585e50bc6346a93cc6090df21bcc0d647b99df61ee2938c6ef0e4d1f8631a87e0827f028409f526f978e192a934c8ef1b9a274a5e3c7530e8e1b6a483c8ad0b65090611782408c070fbc0f2403d807a241a300c61f0b65165630185950c01179e2f38bc6a1d749a487540818102396a934c2e505ce3ae2698cd311eb9497e11b8239119a09ec4d949af843e26ba105c2090415495e2d285ab0c1d48ee111923a9db714e476d516387d64a4a1adc3c506b534be1ef916284ff09f413f424b8dde092a479c76711e50cde19b832e989334bc62451938c7a464a88cc4d32629) (ReplayFast.packedGroup 6 0xba056c02f23f602b2172c3fd0e2620942bf42a18c461aaa12bc74d0a5d02b601780ad23b20a5414c8374815b185c01780ad0c920b3430680e71dba00d4169856f0e26121c28186b307320dd2056c02f059a0a841518374805f0b3401780ad1912095c08a82e484af0b3417280ad256a00bc12b82d30ef60b1a12bc2e5015a0b3489740ad859a02b41728257067300b47f080d484af02b4172802f059a095c169849f0c961dd401780ad07560ce2252c2a72256214224fcfe10a6d095e17280ad053a00c416682570882039c325802f0eea0ce401783aa815b0b9408a82cd005e185c169823b05ca124408c8f85006a15bc05684870a060444109817501ce4d841ba40ad85ca045436286c30d961b441c98f530ee20b94041802f006a0b34169823b0ade1244331913d22ca046408888ad015a0cbc3fb8537238630149cf8019093e15ac6bf84a502ed1b1636186cb0da20e4c3b882e5010600bc01a82cd07e60fec1148c05022a1b12602c82507fa08ec2b782c7075a4f4c3898019234e02b460246c59ea60b4a361c2cd03620cd416681b1005e0b9404187711ea60a9c36186c5006a0fcc1fd8be5104a08a408a82d3090e0964096856f27a61abc8a991a702ea3e2e33f84fc9ea70b9404282cd053a095c2204b618336077a361d1e70db61aa413c45ed859a00fc966456f8c3e17b2297c62303d9128e5f2816f04250b9e0ba8212859f0b9c7f882cf1f150b9e1738f52877b07449b542bf857e399a172c2cd007e0b921d5c52f27ae00d2195c3f3231a0ef42d1934e85cb0eac0178fcd0ee2192c31b856f06560b9425186c313690b961d5802f06560b349f5853705ca004c4da456f8ee2192c31b874f07563f942d4802f059a0aa42b78b61002648f416384a29f9b0eac0178035078a0b34073864b0eea3e6e87c83388adf0aa4156856f04f11b0e166800b00260b1c3614c0582ee13a46bf48af80264d923abc21307030e04389471d8c2e106c154800b196d17b61da82c486730ce49e143ab859a00fc2f683ab1dfa25fc2438229090a00bc01a82cd05a64f4c19785a70c9601743a28771098f3f3c4bf84c6875712442f68229005e00d416680c50196072c048871d046e46348c290fb0b3e02b4722866307551c7601785ed045203140658035039612440488757090a0b347f288af1eaa1c723abc2a9055a1dfc2f48cda8e4730145ff90a317b9131e28193110a0a13c426387228bdb00bc01a82cd0bda3d6c056863722fe3e6c3ab9129058d3e6e16680351eb602b48bf802f27d64ac44da84a3115d3dc63b8926e9dbb0804107811a8bdb00d41668f7107e200fc16680351eb618dc01782d31dba17b27b8c2cd006a4ac47ad80ad231a17b41f84f5b8c961db41fd45ed805e00d416682a9055a17b41bf839307f6039c05b45ed84f20cb42f6904e978b482c1d986ae94f3024432681ac9207002c0098a7922011c8e11481de8e3b240c25146b18b42106a357d1531c8915be12c812d06fe0e4c073871285db13342b7413f8e3a1c8a048c117021e084a045cc931f9e3bf411493d30b4e3912017c02f027e0244890922b235e18f413b808b005a0b4a09fc091005e48ac09f80912242024401782cd23764da215fc74d07620e3213bc013057d09467c68f7106c23afa048c09104a247cc3b887450c7a00bc1768277005e0244047831b005e02448f9877104a20bb43b68775080200d416681190a0605d4358821285db18f42008035059a0e741ba91d70062190419391d903fe4862048c2ed23e61dc43a2863d005e024413bc327041a452a048c02f059a46ec048426f8ae215b42608fcc81230bb4137802f23e61db413b863d252e09443ba8771006a3a54048828f027e2f143578169075a3d6a5e2c02f059a46ec17242ed84a247cc3b8802f05d91ac61d983f285cb3a54172809084ef09448f9876d006a0b340778efd07f50946166803523e61db435880a30eea00bc7cd825104ee48146d381d120c623345e25063a3e61dd43b8840106362e5e5cb821284ef3f9420080ef022e084c01c90fa84a300bc8f98771073a0b3401a876d0d621dd413b92051bee09448314277805e10048ec81170cca09dc978c59f23f9497687c8af4a2ef458490a4e9b80ae4852172c2e5087e3a6c1738e4e85db0b341ce91bb06e90b9616682e505da46ec74a9177012147c68c784fc996b1acc2814251859a0ce44a189151ef209444a246af8d5e00d41e290630672248c8f88946978b00d41e290630672456c48a4b75949a497458e46f5a2a609da357c33912ad00be8f9802f0eea48ac5fa84888a2714ec289457f8dea16ca017ce43005d0afe0058bc4852715fc35785b2805f2dd4017829304d345a465a402f806a0b341f983b3057e0fec9ba8b751fca10041349169222a07fc07a8ff90112003c978802e84d34dd45ba826904ca099c4588ff906e94dd65ba80ef23b2464c13488b1022a0dd2353c6a70a092dd67438b749d7b3f942008efd04523af2851c263184514c62988d352146351a5bac2a9055a099490483988ccf15145ba449f8cce04cc24f8176a6e34aec8704e87859a00fa741cef7178d3a067438e8108ba3a0a391c7230e251ac61d981cb07ed07b635881eca6db156c290536b9a8203540bb864c8c3b1874389536997ea37342515365803205da0c0c1470301)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b68fd84e88b9f403c7af82f12035169e4da91470af915fe36387710476339c97186d30c3e32aa274c037059a46ec16c84e90afe0432197c5c90835043611d810b0ee20b3414a897f23e6192c31b832f0a6e08a4006810d07f515fe01b810b0ee208ec2d482cd052a169c24f857e8b4f370c6d9856e8aff191c36945018d620b1a274c49f052a042c3b8823b0b5200dc16691a923b215bc95a8537125d127e0178c7b1a1e0bcc65c4387873e3e7a1c0c9cf22b6292217ac2ef07fe15bc1d9875685df0ffc16283470c3e0e02175c3ff02ea4b54895410b806e0b348dd810a85c739bc80d82f5201d042e08582ef090e121401b849e8217042c1778387006e0e7c16682eb005e03f417144c7a5d61db405b91f30a6d0b8e7af901b1bae404480c8df70b7e0b8a085c2ef090e121401b810b093f127c263802f0ce2140c1cf8175225649a41d78090821700dc6df810f022e121c1668ce7115632ac8ec84e91eee042a274c5e50cb24b249a44439805e2242175c0a30476043c08b84851cca0bac163800b0b4e10e2195cf61204a3764146832a898f00bc6768d0f05b632e2252c5e10d69127e1ce82d287ef0fc478f82c4870f00dc166912f022a0bbe01b839f25990bae0518c951eaa24da01bc617006d0b7e7329324806f0bbc01b40d99dc60da4814403785d60aa416f80371fca00bc1668671021e045c05188470c9647f401c85a101b222ac6558267234e2e8c86f432b9ec240946ec901f0b760b8e01282e285df182c8fe82df806e0a5216ec02f05be0cac17782dd1ea10cae0178e6285d700dc08a8295805e229c7b08e7105e6409a01bc617006d056e3df8440818b287c5178a1318c628ca01bc2cd006e056c3b8860d022a2d7c8f982ad0552045c1c980c481173c7c045415b806e1dc430682cd05b2198c8f986390a6e004c0ad82ad1cd20aa20adc0370c1a198c16c823b090e186c166877123e64e7c29b800d021a1214009801902562d7c08c8337052a0e4c1fd817709ea056c5b0856909d2189a14ac6630c721dc430691f3088212947c5410d8c722d7c77b8fa12279031612c812d196e451c357403785d60b34086829507ee00dc8f484910122127c5af80c5073205b419540c587ee127c1668295070e121c15583fb018a140a24fc29505d600dc166810d070e0fdc8f484910122173c3b6864b194a076c24f839907e205561bc8154893f48ac15583f1132a05521fbc29505d600dc166860b22010bae1c382eb055212146e68295022e121c086922b059a140c28283f70fd2031612c812d047203140e580cb02de02421fcd2bb23bd0fde3b6864b07560cb48a385e8875733049108ca485d70bac14a82cd090e140c08b810f07560e641fd83f302ea469a1d5c6490c8e0a641cc83ff02ea1acc6798091016e3282175c387054a1ea4303860b052a043491582cd090a121c08781170c8e192428182eb07ee03140e580cb05d10bae12c812d0e261aac3598623196e002c1754387822a0a52169c02f1fc50a5608681138c2e0b62086c10d022603bc8c98398822704348ec8113022a028c13380ef090e0b3414a82ad006e3af406c42958c1647f4089c10d01de464c1cc810d01de464c31e91d9059a4b3414a91d71dfa3d6a086c2cd021a044c24882d31156325408a8117021e16841d9821323060dd63bf839885a7044c24392eb0922043416684850ade140c282839902ea0dd41d68cf31756373498884c719820b4a1bac2c5115a0fca089c10d059a0a640898c95090e0eb4167d29b0a050b0e2df88da8227043415182cd0ade3b7432384870c9215fc389410d84760b3408685ed014622ac64a8115022e043c2d383b3055a0aac01b82e8821b3a1c9668e87059a0434303860b054a1924161410d810a08ec67380a3192a044c08684870946140a161cc9304764fac64a83b305ca045c0488387178903c636c910c815b02ac8cc4035859234ac2f28db2805f02b42008fe5005e00d4166863d01e2182430287710d8e1b5424f40f1858603c41cf42c387560dd20f6c92900ea28fa056c2cd01e202b464440f1805e4bfc1618401059a00bc30680e707f21dd401a82cf0532448488a80f11b861c4c0ff86410c163f941d5877b0d6607b416083f107e615940ef81530a011dee01782cf0c1a0e62167c2cf06e91b0e0078d18859f0b0c16680ad07f21dd4017860d01ce0c9406a8037054a099406b80350016072c0e88d41059e1004905831b26c61c4a1fcc2c3005e02b41fc829922d212221fcc3f906eb3a1c1ba457f8a061acc1cc43f9a0f200ba169d13d07f50b0e1d582cd005e182c1fc861705a615fc115858d19d6106c0ef800d058515fe01a80ad078a3e6a1fcc3f9005e18341d5861705a60dd414c82cd0b1a00d42b783fb0afe44f4269850087f300bc30685030756185c01a82cd05a60fe414c857f87e20e641d68cf287f30eac1ba43f78c16181c3a6815107f102b63618771005e15fc8ec85e50c7a48ac0568035059a0fdc8d492b51b86399a1fbc57f0d860b34056802f0ee2182431e91d90e6603bc20083ab006a3bf41fb86a90d971964362c00b0835042e08585028d8715fc01791d90bca02b48c3457f890e02b401a83c524e6456c8e8456b8452072c0658d4b26b50fde30292e30daa0fda297c0a508fd0fe617283f8893f0b941f943aba3f6) (ReplayFast.packedGroup 6 0x203c4c49355132a102221cc48723b2019c01b8771108e1d3c31b863902d610e40a283c50f363bdc392852b0da910e601b80670872121c08a84851fca2f4c27a9333099a443c95f8b610e55211e33184388f3723b446a937d11ed1d5e4238b428e572e2499991a5132a4d5a37cc1bb18d515fe5c88b55132a386221cc067006a00dc4ec8aa502ca121c9aa8ab284ff09fc7af8daf05063d0a173c76d0e5509fe7de827f0512370212dcb2b0da50556332827481cf4bfc8f1403584b647ec12d80e7090e055401a897f04f643c43f4425b82aa09ec8dd80e704f610e20aac27b1d3609ec0738487070e00d2073c0e70c0a182401a86a90ee2191c733825b04720b940aa922b0c3e44a41644155806a039c323825b0ee209ec30286a90c1208e417283ff249600540aa425b84b600d407386090d521b641c791fd12fd096e01a877101ce191c73386050c121aa413d92b513660b9412d829b250e48aa12dc03501ce1dc413d86050d52182432389b305ca153c1ff91d902ab1b6468c838a81cf00d4354877107fe09ec01b825b115a47cc3258deb16be121c31c80e7028a2f1c89e83c50a561e443ab92c702aa37948dd88cd1b560ddc6e44155823204444ce935f05ce0fc46aa8cdd040a0552173c3ff0ace073c17384fc823708a47f280cb021e4392065c11b0426032c8bc425b806a1dc413d803701fa1214243825b23e6192c6f58b5f0c6e18e47f2857f119a37dc6e6827506ee0df4005801301da1c9c20c8459098e13d426684c309aa0cac290835b14c61bde59f8b428aff09ec8dd44c787f61bdc1f9425b890e00d43b880370232044490b8deb0ee209ec12d899d0c95096e13d92b50ee2192c5af8537225e0a1412d89371275096e1fd83f31b9e0de48d340e7a4be3bda01ac27b006e039c37c8487098e17c46df879b066215fc91591d9006a471437885c3236e0f1487c825a8f3712ec5178b5517222dbc03c92b68df3039c01b848718ea131c32386f906623f942bf8b2b08021b4a37ccd0109761b4c47b8b2a898f31d407384c71fca0cd2263cc75090e039c01b827b145e12ec5aa8b6f02ca01e44d78dd7256a265c5b184c70f3515fe5198769165d039e01b80e70df2262424383e3133615fc2c590f910d624bc5d192c51427294c6ac8b5893371be40738037132a096a37cc0e7006e09ec3b884870afe05ac37c91d90c96182436546f9866209ec9ee8763146515fe517899b14e212ec03c86f888072244423899481cf121c01b8403131209ec1ce8bc5078a08a450980e7066228cc91580ef23b214142bf91c51cca03bc915827b25d62c8c77e916f1bed2c8e114811504ee467c0f181e5040a4c422bfc59f0b4236cc96491a70591100e2438771178a3f9401b827b142605ac2018331146648ac07791d90b5247cc8d4857f1df928ce5978b2313da2c9c03c92649427284c25d8a33043e2d545c9807902ca2f7a5e2c487006e2f1212dc03713fa2e445aa8ed104b2096c8ec8b2e93f327e48704bc5a1f227f45aa8b9302ca1d8c93f807916dd2d8e5a183c716c52eae32b8cde974729841ef8b94812f0f2c04b4b8d87be29425b6c669236d29ee59586cd236d266e5b78a570a8e266a538c4bb132927ee25d8b908f9b27b44fe89f513f61da411387cc94c72dbc5b6852d13351eae3d589fc94672dbc7dc8b72945f12ec4fe4a1f82be05948d3940516b1284e4fe87f513f31514500499796860f5c52f4937897624da4cad3c9172524de49b8b9293131d9c3b18b94926f0f645a1492f94020f7c4e8447382ce11ca3d5c2270ed227e44f687ab13e5236e5b983df14ad1eae59689f488e7060c23987aa91230f641eb8a62910f176c2054851a1f22e42203c767080d0a863a682a0908f2d1c6ac8a50905b1d8c43a47e98a061acc2c747db9d12118c84047c799d2092228ec51d0ad11f0e46e8b8c8f7f04b48a94791a1f22dba36ac7f50daa27f40b28b548ef710444cb47578fea27f403c8ab28e4f19fc98a46f9a5322d5236ac7f5135e27f22a4caf915ea152451f42b189be0ac235cc1a50a451ac67c98dff051a425a351c3d507ba29ea34bc52d0a8e291a1fbc54507ed19061e483db14e1188e1ff90fb003a084c09a83908bdb22bc10945a781d21f1a02ec05d0afa072c08d42c5858a40fa2b5c5470a7e290a274cb150a76292221cc39f1bed0fde2a88a48858b377c21f902e849f1a8c97141459fca3bdc393410d804a1e42085c5d70fb6382a06dd2210a0501f630f82c4806f00dc1668485090e042c3b8807d01b6043491581450c9618e48c2810f022e04541ff802f059a10e433886970f86169c35c843f049e233496b82392696234c7ab83f1002615aa127d23515e908ee5ee91cf173505160868037059a46ec16c410d81b6042c3b882cd028a043405191f30a6e192a0a2c0db021600dc166877123e6093a086c0db02161dc401b82cd23e6192c29b800d0026023408640db821600dc30480db23f60b348bf82d881b701f408587710c8e399c3048037059a08ec30f86f919560b1469582c904da003406d808d07ee0a5203ec10b0ee21adc2438485006e00bc16680fd09d2045408b91850bda12448f9864b0c724fac4e1827308721f0c33888cd0b4e1ae4416843f159a2bd42ca8881110e1de43c9930b000201f40b38025028a26247b6845d1ec9)) (q (ReplayFast.packedGroup 6 0x22c19291f68197087c4c48067023204540428183019645e45c88b5503c60f1476840ed890e00dc2d8409b93b22ad45599377154901c655489f3098e2dba02ec05f0ee2121c31e922b0e6600d401b80710c1a182455b805d079a2a9c160824e80e3485c02f406f9b9a178c4e9843480bf121c24280370b62056c28a80370b62087c0ad811b00de017c30585e50472192432385f121f208dc395405f823600d401b8ab715663c7492588e9079a08a4076805f234e2a9a037c06f02b600ec7cf406f82b6046c2f8803b006a00dc07e80eb090a191c32480710c0e182c14987a9131201bc5c88b550c2e334c889406f898e01bc09b8ff516b21a4c2a282e501350a4e03381190222262410f818301962e4495b8b548197032c87c40eb81d627f208dc2ab006e056c242848708d60a4c6e68439023610e428ac6291721046e01b8035090a121c28a826b1b9a096409690f909760f146f58f9d0806437c06d8383023514566de8ab6855700dc0ad8485090e0a4c6e6846b04b204b408a811902223a6c155843888d71214243803b006a00dc07e807108d6136e30b82ac80df2cc45ca8d5900dd131e5b88137169511ae149805704f211262cf930288731f3441187aa852700ec242829306fb185c15342ab8e56131c314415b806a00dc3b8815b04720aac30685e52336182455b86a9090a2aac24386471566399c17286f3154e199c55842ab82b6096409682390ee200ec2358485090e373497586630b52110431b867f09fa0aac8958175231e49a432e881f03560f0c15682ef8232044410942ab969e0cb427880570cb60f0c156415b82b618342428293806a00dc555803b156e1d8c4ec821f15422aa407e848715662cb455789d300e1056e01d846b054e056c15540cb943e493201dc0cb007612146e6848706fa0e62097c2930e25032e097876d0076032c14c91f3006e121c01d80cb053204bc3b68393090a096409682ef165e2dbc5bc8b5518c62e1c5af91bd196d0bbe01b803b01960a6446a812f819604bc077919307324824065412f807612146e68487025e0bbc1bec37d0fd10bbe097839885234bac3258b4f0b1d04be01d80cb05320a4414b84851b9a121c12c812d047200dc3b88393025e2d7c2d48663196e18dc005801508321c9c38e84f50b4613547ef93870ded04be0978b6e819710e401b8035090e2acc17780cb19e110e601b8035090e2acc25d816b23c60bbe01a8037007609642428aab090e2acc4ec915b1056219c3f6882f05de2a840778239156e35641e68a37154e08a48d3837d1eae0e7418cc7710b510bbe1e287e12546388c15784431562097c55383cd07962adc4eb8a3684433f942f8815116da1afa097cb73177e23a208fc66f06321fba02ec037006a2acc4748ab68077121c01d811f0c1a08843b6805d1fca0544032cb99236d017601d811f044218341cc864707fe1db42f88037078a214421c81510e261a4c02e83e30c29017601d8647090a0ffc110876d023e181c15191d904520fb402e82ef00ca3f3c0978efc887343e447b412f8c8e0ffc3b6860b02a21c4c359825709b6157c09781de8443121c1104349971a2d1a110c11f0076183430586070be2476401b84850c92191c39585b10c52088487c8fe5046f45c434982e51f39066e110926d22e221ac34d889f16b2444459a4199827a246a08fc581007501be4158867105e21ac3d78989044215cc47c88fd16ae2dec5ca816524ca03a49518e230a8a4b0c893878d0a2a01bc224811f033103ae4f8909f13fd00ee0cd8439007603ac01f82a881d700d401b84871566032e551839f21f212ec35483c702d602dc553403b8872476401b803b01960e4c24284870daa1cac3ab8629112243e2065c03b006a00dc4ec8ab7146e2a8c243911b156500ee21c819b23b200dc242846b07260aa424385b10e5618a487c83c516be08dc11483ff006e12ec6f58f9d033e4aa486f890306f20d2404880cb14da00ec0754629965e2e4c5bc8b430cde087c3cd8c97255e1ce440993a3173d11ae01a803713b22adc551848724522aca21cc19b072a109630b82a8813708848f0886b10ce1ebc44f882f01362ccc5b98b59172a2df450389891ee5026e11091e10ec24b0c433882f10d6227c3d78b6516922c945ad8b5d1ee6281a038caa111c223944ec8aa5156e2acc5558aa902ca1d842b9822124d603a431a8c630a8a4694893886710d22abc7f6806f00e220bc3c68829084a388c9518187023e2ac4221809b088e1e143bb87810f2a10e40d7818d24ea1bec55344398f16030c97b846b0d3a18a43e2419b8232019c8ec803708720ffc2428487022a04443ee88ed072624bc49b88f717222dbc5bc8b43043e1d9c89d8875170e297c0ba819b042524de3b680371bd612ea497c76d1bd628ba476c487006a00dc55988d5a3c605ac25d47dd87fe019c01a80370fba0e4c2d8872b0ece131c47b8b43172621d41ec8a5f260a066c0af8212898f1cac3b385b1010a020c03392b308d2057c09e8213098e3f948778be5034a1d5c5b393708fbb0ffc55089d9156e2aac559876101d218d48d2926b04421514234815f02ce219c6c98213155e20bc2108e231562217c0d087dc908f087c3cdc3d91eb11cae05c8b9507b2214221cc4390731060e0c1816514262d5236ac9fd125e27e20c1c1830f5e) (ReplayFast.packedGroup 6 0x185c20d8309060a00348294173806a0ae491540c5a5fe02c630b80c5090a068c0b980b1022a00d406680c7019e00dc6fb931b02564c6c08781171fca0ff43ad85050a0609bc257816f247e02440f183b720fe41b47c38f09209616fc0ad836318d6356456d41e3a57613a20d1cfe5016200dc3b892eb0b521b6c412872682e702c40628115006a033406380cf24220f1417f848525d605cc1278fe50a0605bc2c74173818a02c408a810f006a0bf408b87710c96068c90882730c724bac01b88250db60bfc24283c5019e093c0b98137a1f204da0b9c67f24ee2dac0b984fc818b00d40f180c484074bac3b885a90db619fc32e83c283c7185c058803507d2080c0f14255947e0f7c57c42038c2e080a11bd2eb25f61dc436d4203806a02c41fe9321023245da058c037006a02c410180cf046e462c6fb82910d9243e2127d0f9049d08de08a8203a31608dc0588037006a0c246fb83c5040508de01b80b1006a462c18483c504060a1422491a8840743e414841e39f9e2d7c2428037006a0c241828df7078a04ac02f8e8116ea0fdc83f846120ed04ce95a854f011a140c8b089c1257a06b2058c037006a1dc4975864b23e61b6c31b80b1019e033462b83f525f20c0a058c7710c9618e431b92eb0db647cc5af8485006a23ac33f80b10b9609548b983c3245a003432d8fcf00e21164313856921f902c601a8309060a0fd459e8229256a017201bcce1006a00dc05880cd07321db45af86d1137902c61ca8035006e1db4670864b01620fac9008309099e197414e8fcf234502c601a8037072a1db432591f30162185c09940b1806e00d43b691f30c96046414e8399060a0b0415d4037890e338430b8237072a02c40878117022a121401a80cd018e033c01b830307320aa46e683e316be12443b886d10cc647cc3578b4d0c5e080c0c381ab076e078c9c38a1b179a2e845f98be302ca1f9a11bc485016204541ca803505fe0aa46e682fd2456043c08b8b5f09220334067803707321dc4368866307ea1abc5a681ab075e495427a8187046e4e1c0f1426784ce2c72148cadf163a2b5c58d826315cd099e1489335043215442c4424f88424c944668b1d15fa2b145248bc3140d01fe6128bb715ea2a243b1855100fd02c624380b0846f08dc5ee40b1806a02c4062c617061102c60588485072a00dc01a80fd018a0e641fa860d0da2198c908861707ea09ec18282a9075a3734196800b02ae093c27a8418849f436420d85b503364e1c11b419b8a622f72062c03501620e5411483e912420e64331861700b902c61ca82a3090a00d414e83050256044408c849111d60a5c8ec8067006e0e64331862f0c6e093c109815f05820fa405882ab018a099c11b83a30ec6066a160cb3d115e13d45e942ab984a28a4544882d17b9099e53e8a8f04ce3d3c54c42938ec61762062c0c514510a4653583311491071618a81c483c70f8c5448a1503c5099e53580e9151d093e5f280ea846f2f8c5e68ba118c62fba0f1ca2917fe30345db8bdd07f215e42d3419b980630b45e48c63186d060e3b185db22f505fe3918c2482b72b5c58e83e5149104de11c88cd11cd00de01b83950732198c368874f277646da099c3050552046e59e8013065900ee8fd8490806f0e540998115006a031c06793bb044e121408b83990cc6270c30b860d0ee247cc33186b70b0600d401b830305520abc59e825905be17a413781ab2576478401d88670fda20bc08d4133872a4eec1cb803481df219c3f6882f01dd02c604283fd0162128a08dc0ef07b220241eb87e1152103be0778d5917ce2fdc7118ba481df29943f08a74807700ec6ff40ed810a1a440b7813309e103ae05582ca80e30fd459e830680df29cc1ef8be080bf4e242b6405d806a25fc15d83048077425c7c985ff210d00d6038805f00ba1db401d803500de0ffc2438647196a4fb404dc1510e25022e13291d880df017c03880350be2017401b848701d63f940a8821f00ca0f1442890f9200a2d52032c76d00c900d603885f100be017401d8035006e276455a876701162a94242848715562aa40378ab31a9e43e455783c513a648842f28feb0e59022e01b803513b2017c55a821f00e217c40b29251200a228c44e87b10ff605fc9bd8359154501c602f805d0eda00ec038808b090e4bac3258d65136a140c1d58504811723b402e407180ba1db48f9805f00ba121c3b68071264a0a42038c08b00be00ec01a803713b22ad4552821f02ca1a6c242848700e2026c5558ab326aa09648b8926d087e47644338efb1541032e30681b10eda1244065405f890e017401a803700be18344718ab321f20f1453d405f80ba1db401d805f0362022c12c812d01974bac2d48441115a3bda045c03b06f9017e01b805d007600d44718ab3066a12ea02ec05d00be47640778487245600ec01a8037019617c4045826513b22adc55a8ab31e3a151411492c30d762a9c34c80ec8117017c06585f100ba476412c84870c7a48ac01a8037244e4754075809b04ce140c045857f0336417a065c05d00be47640778487245600ec01a8037019609944ec8ab7156a2aa45598f1d032e23a4114886b079a12144278aa715564dcc076c2eb155d032e02e805f23b2096407784870e6600d401b85050136099c08d80cb01d9046e01d84da811703bc39984010452))) (q (q (ReplayFast.packedGroup 6 0x190a077c02f05ed033e017833c819b18fc22840c78a2e13242d0845b0032168c255408d84b21efa042c411136d020e1ed88b680ff00bc0b54065867612ea02fcaad0676259202ec36306ca3c3a01bc02f1d763bb41798e2c806b0cec9834017890e020c3b8803500ba121401b86a907fe22b400b8065019e2d7c8f9864b0c7205141c583eb07de017c06680c7021e045c03f82391eae373413a8ef705d200543928a790496146c8f8407f87223f9487d405f806a00dc032801701061aa402e83ff115a1dc406791f316be192c31c814507d6017c475897f1dee0e44392827500163e82038c18d24b5017e9408cd70119017606780370106005c3b88065006a12145af91f30c9618e431b805d02e205b490a897f1fca49da02ec6a907160ffc07e839104b237344ce88d30016004c02d8a8102ae017404883e30da2185c0c380b300e20c0c15780eb035601fc1ad80ef010a056c02f8a7681df4aec07791e080ff02cc09a832b26e2099a038c18701660f141fa81ab26e201fc9c38a7715ae2fec02fccfb24622e8202ec80101fa01c47e783bf02660f148c0805f0a4e106c2da841909ea4dc4078938715ae33ec02e40f1a1b20fe40cd811104760aac6cd8d351a8e084483240cf810600dc3548017006a03c406680c70db2033a078c0f125fe25fa078c083006e005c0784135865638046d8828f1f29046632386490415044660d8a89145204443de8bdc819f0e349f690fa8107005c0328037073e4ca202ecba10662366a018c30926420fd200bc05d00621dc401b83ff0d5200d4067810f018e08f406690fb022e084c09a9277002e192c4e191f316be0454059848500ca462c041813521ee06b459e86330a420c0c5e3852b078a0ddc466897b21f20e045628afd08422b9c3dc8c9c802f1dc432380170e250176032918b00b9044654485511849017601887710232192c31b803523e62d7c0888309016201740d88229001a00641fa86331f422f2a08cc03700621aa43b8823d00ca0ffc01a86470e26197c9718e5f0c3e0c143619188822300c43b8823d0b5200dc354806507fe00d4088811902e647cc325924f0c6e31f495a81b1245a08dc2d1837906a633749ae830683630c1405882ca82e71dc411e85a9006a191c30487130cbe16cc30f83d0811722343164083875e0edc1814031890a020c8fd8030810701948c5803700ca020c97580350062031c11e80cd21f60ffc048838f026a49dc136817301160c0a0b9c135076e4544075408b8062020c01a80cd006e031c11e90fb07fe02441d7808a8063019401b8035010600c41c391c50b8e02c40454031810600c401b92eb12fe05cc1c740ed802609d2058c305075a0c22018c08300ca00dc01a83ff070e0e0c3f182ef00624c8404540ab82560c12042ca9f07ae2fea041c39f00cb121401b8065072602140418299246d020e01b8065072602140418035019a031c7f290fb25d60e441358dcd01da49da042c08323f600dc03283930106438c08a8424810700dc032839307fe00d447580b125d606c414b829d0106021408c8111060a188c0558b96836302c401b8065072606c48718424836325fc058848525d600dc0328393072205ce6e687e8826f1d7c21340ed8a060f048c740b1806a23ac01b806507260ffc303860b05320a7c32383050c9248dc1bd865f0c021c4a045d2690a050196045811500ca022e01b808b006a23ac0588083010a04dc30687710cc616a422086370cfe03b427e41378162021404180370116140c076c03511d644ac4e98e97060a121450e9268816300d4475803712fe02c4306910d0196198c1568637040502c601b84850a0614144e98dcd12fe1acc2aa4065a3f6136a01bc0ed23f6185c058806501da140c09b8649090a25fc76e8647006e1ea43058607054a373433085b302e61b1413c4137a5fe03b6032803701da136a099c2f90ce903b6975849100ca00dc0d880b1006a0464088813324560adc73280ec8267019404180370c2e4c0c9a882a681db03b428140b180ca00dc30681b1104e481c33186370ee216a43934065826601941398dbf24ae02c409b8285233600d406680c7019e17c401b83e3021e093c3078feb0b8e480413f8c5726360f1487c81e2850b00d4067876d080248ac90891d905fa045c32c85e52592471400a85c324e229e2139c065016204dc363876d1fca2cac01d86470e2504de0328133026e36fc4bf803511d6140c2e290f10d56163a12dc3eb059504de09980650c8e3b7401a80b111d6096a099d2ff00cb00d4058876d006e192c24892eb16be18dc31c8133022a04dc7f289c3022e00d406680c7019e0194282850307d605bc13989b509ce00549b68a78826f051474183c505fe04da099c0b10eda00d48f9864b0c7218dc5af92eb006e23ac741813312fe01941f58273136a004c59e918b060909ce2818505262213c4262913c826700dc058876d006a192c31b863911d63a0c5af92eb092247cc08c827307d60fbc66b813284e746dc97d830884df3e0c80782891bdd093e2f085e30a0a140c0b784f10942346a0f1cadf200a2c6a062c135042502c606291fb0161068e2a490e115e903160588035018a3b7432481a30c2e171420d8309060a4714307800d23b2414c6d041a3816218240d186cb23b1068e05880c50c8e3b743698609006a) (ReplayFast.packedGroup 6 0x1e2c4ab876d0c9647cc31d89411056252c433882f2546110c222895113ae24a42a3934d12851e2e00b878712aa254c2d789428f0f005c3c589570ee247cc4a0864b0c76252c4a48423140e20e440a87868f171dc4325863706322d7c00b8fe5028a3bdc1e28b7f05f11e1e4a192af1229177e00b89570f0e005c4aa863b129618bc2ef478792aa1a64451928f1285177e42988370bbe25223c2c01727391e062f18fd68ecb00a412247618b1a0e0a1b0c3611e451d6e5dd833313551d5e9878bb28eab1c74546475394120ccc48e4745a01637541468f5c8e6738540268d848e57391c6bc828d1cf11c8e2c682c48e3b154429c8a868df713540ac46f788c2408236ac53918662a4a365d131083515c62668570866f15bc19b8712882b1cec27984148d8b40b421f903a8d8713e492a4279a5e209e231fc5470c7d16c62d8856987ae15a21fcc72507f21cb21a4c0f50b9d056e0ad83488d470f541eb8a5686931a8c1a446bd8b9a4c0a35dd07d1bea10fc83946b58b7616e42db8fba85870b0c7b685b71ed518fe31f8b8a8d5b168c20d42eb848e1f7c17542bd857a0c0a32ed1c915ad196e32e865a868f127c1a346ab84ca45a2351c3db0d450d3e1f9834e85270f7414946238c4649e234ecb3b16422d0445a8b368cc300bc64d443d8fea2d0a1c8c7f5132505c63a98cf3072205c421e40e981c203a44b145178cc2145a348c9390a8a24f233fc4d319c919d61e38aea8ce33e0c837828b201d1986950852d17ed11262248ad687ef0fdc3308a4c8ccf187c95d8a9f0a722a6a2f6c33112f903ae16580eb014e17b232cc659138a14e44e546618a8e2c7232ec33b1f11196e4a1833112e119662a2852d138d14fe29f8be90a962fea29fc53f0a8a2fb218dc31b20e119166cc8f19051a3b0221bcc4d086d187e2a3861e848716ec12145ab87aa2d9a18cc5ab06310c7e30d831e861f16e418743b5876a415a150c7530541190e7f28a7a828b1dac0a2464189762cba201c4030d460f6c201463f8a76297a31ac0bd12c90c7e18f93d2865713340f0405d865601747c683671d7d04be3a2812e818b03141a6461f8aa2187a319cf171f260da484d462d9ae635c41b48d8a8c53473479b462780ae416a272c69902ce316427245ffa07e377c7b485ff205d0ec6007934086f70dec1d887128c470ff41a644379fca33dc7a040f985520e7a078cbf501e103d64fb80f501f210da078c0f11b9a167c993461f8a7630ea30ecef518a91866036847e8c0323341bb8f75033117862f08ee88bd702f451c45e98eca1af22f3ca4b017a25522f0cd9f01fe38ea2edc36f0731176611581e08b9f2fd4036872e8b970324068801c8b8f0ddc62f45b197a20f2c53945a9878e28f2190c0ff1cb503c65fa8dcd01e22eb419045a784ca0aa22c4c5670c0515fe9b389328afb0964096456d85520e4c72240f381e64a222b4c3c714fd13a634b84e88aab0f34216434f869e0ba22a7c7ad25d115262a6854b149914c62a5854d0a662a72297c54b0a9a2a32294c7fd2029146e5128aef00e6268228bd2a117f514560d085228a2302f4082412f8e9a1d4c3aa812e89fb3e4c76081b91c990b7e16f857089b72b2c1e58a3a89b348d456b44cf866628e212acb69134230644858c0a834709540d144c788fa15f2160c2c11fd5128e017913889431db424244898bc202da0e9c1d311b5121e6988c42890b3f948ab447982a244f2235c0750759115600b8451a73a192a224c3d916390ef606b80d500260ef2220c4bb172510e63b18886886b12ec55942e1805e0b82213c09f0a5d0b867768ed505c238b2105c0af04150be687c895280df0be40374425897625aa0ffc55d00d9054e0ff815303bd0fe637883f087cb48d455943e393522ee41e8c0bf1c210f0e97383f48783193406943ad8756245201ac03507590efe5798a3f15f20eb469743b79bf60da46cb43af88f203ea1d6cabd12910eae19989da87470ccc56341178c7a045a1cbc00b08750e366748244871735e40268ddc870302fc1c043799b9a0de2171c02f05c50e0e00b8488870335ec742828d1c950df66d085b286f3274c21a8d6f0bd60e3a060c0c1017e24a2194c64501f20ca21adc7130bce1ad21acc33f22550d4e2e484d8867b37d43838df886573c047c14315805e173a183caf9079a2b8217cc3d907ae2a3217bd2f517822f82121c28104850bae2e090d285d30d6c29442e5831e14420d6c20503590b7e0ea81cf04250b0638d8da084e707440e5821284af1d4c12b413184e63aea062c131018900c601883f507fa458215cc1470f0d09b6182826d06110ade1488454855736b42d68de885473d7c770836920390a7e16c83ad05290a765128bd902822a12148c6190c39080e16682028037200400d428588323e8422d84c30a4909ce1b38f6e849f093c7b5426d856a0fd206cc0d91ec109ae058835284cf399c1ca424f9dd60da48234199833235a211ec547151908ee42f839c84173be4105401b80361c4a11bc19f01d5082e0368fdd18a9036e2c680da8407188416c41e3802e023a0eec763109906b60fe81dc83571834220419ba1d643a20b9c3db252105ae29c928282af055c52a415b87aa22420abc3d50c8104d63b391f8826700bc3564117a5e6465a088c02f1bd5043e88f8b4481fb00bc33840f19fca)) (q (ReplayFast.packedGroup 6 0x1d4a09bc3cd0dca1bfc8c8822306660d2c33781370a962ec4279836c8f3700d43318223066600d43cd8bbb255a204c41b886f0ec618bc3a7863b175e038c9708d15038e299c2388443088a47745da479b8c1a032c3318b5f063218dc368814522ca1c941e28bb70a5643823cacd911349143e287878b8eda11523c3cb5f1fca1db4392868121b903060608065017a24fa144cd870e560a2472b46e791fe4dea2fac21f07ae26b42fa405f805e017a142c7670ed2308a12dc30904b60c120e6c1cd1b4a3cf477782851c821e1c79d82110dce3c923c3c2851c823cf48d684631e6d0a1614288b31d9d1c6623a8382850b1c6479691fb1dde00bc0e682851b491c6601c8718850b3cec256859d1e4907360198f3d039a39042318fa11e6d073698185a11e7a00cc97f80171966319c009805300aa31340e68f3708ba3cb48738b5f05091c7e13d81e28e333cf47d0845d1e6d1b9e2ce84611e591b5e31d804a8d9b139c753465b8eea474a11ec23d0aa21514544423d847a309231fcb3321fe25ba301c63f00c914b60f28064846b08d464142efa5fe14b4177457d805e4ae473b82f3208114b62be84bc868713545e941918dce0d0c0c844cb802e196a260c01713250f267fc805709790c7e2609106861b16ac1868b4707922f52186c6ff07ba3e7217ec03925dd09fe053831e84c314b429c8b1c841708cc26541b58c9e2fc20c3c48d0bca09fa0a6c0391975014632781230f4a2254465814d0cf21d7c627402380460da4004c28d1181000680680011f8a185c7c0802f04fa41ac2df80090f9e07ac8878efe8013014482e80090c2e3e040008fc504fa440c09286d680a3002430b8f8100023f1413e871f1cfe47ec01c906900a21f3c3e991030fe2098441e80cf00823dfc6f64051a0d6117483386171f0216fc0008fc504fa00bc0f5931d1dfd0026835860300023f141868fef0616002482e820b05fa1882004d06b007211740c34001a0d6185c7c086cd20d24034017800920aa12b46f6803300ae3dfc00040098b3a014482e4001a0d600046f680570012319c73f40018d9a41a4000871920ba41ac028c46108ba39fc90e906680031b3430b80171f0241a4806802f115241546e6881b0fa21df43eb8793004a0a2c000906b00a2165c2e98595071a06d424089a68d9b47ec366471f88c241aa38cc43f0daf167482a44ad8b760a34256881a8d9b41ac301c0091cfd131e0e884c704e504c600b8c8881b3036496f813089bb274c4e688ee81a31b3426e85c909a603422c4c36318d5137626e83ef0b12180a26ec4dd0d9b0fbc5ce8ce506120fbc5ce92548d074e148f1467d80fa14121bec71f0e32195c1be40d181a21072301cce50611143e90185670a1d177e2b392028a1f0fbc39685c3229a4bb4301407d8ede3f9403e850f0d9a1596341867d21b9143e2b2876f0e4a01f47f280ad96562d7a03ec07d073e159488c876f0e4a3f945a2407d8aca44643b7872516be01f42b2801722321dbc3928fe502a2023a03ec565002e143c88c872d07de1dbc39280ad00fa3f945af815102ba0b4c64485619bce375a056d11901590e362df838c8a1f1dbc2b2810f8de24cf2056c5650e5a0fb420091b9115a02b43b78725021e18f419192250c950e5e20b84190b3e0e5a056d10f0b2615941f78cab015912fe1cc8979073d02b605681de897b0a9c0f1431f9b860c7c389448d84f6078c6fb440392b62ce403b8aa285f302fc4c54221882622120c2c07f0cc5019603289d082af09641894065830a297c032840321f1053e3288121029d01960c28a5f002e24ac0328a37002e061452f882b10e620543b4892b05f2088453081572476293a0abc40101961b5c87c86f102ad08860c28a5f105621cc40a886b113e45648ad83c50eda0884088447782ce301a239c21f0d323482233c8351de5061652b80171256061452e8075043e120452c80e308e5112e0b38986830b061427b8a60830b295c279844b0eea04443b38017125601d452d85f1030a2942225c01712560d3610e80750ece332c63c42f980fe295c17c8a61002e18ec4958a5913a20d3403a821d226a1e743d7884f26e629742799085142d0be617c8a5f14ae01fc00b863b0c7a24ac52c8a4f13a201d410e91350f3220bc77984f714b90d3652f82f980fe12ea14fc2d9053e35141a642e5a03639bc2309012830f3e84833406180c2005c0c3864b0eda255c17c83d91285061e00b939d00c3005c225894f00c213dc4aa40618eea192c317801725d62d7c2bd89410902252c225894f09220b944ab806108ce2542030c75f0af2111429c8e230dc620c441b887b10b21a6c9208edb0a1e25140c389290916463c115806088cf13cc4a684671252068411585592259119e2a5866d08ce12fc0a1891488cf212c40a933485cb005c2bd894112963f942b0894d05ca4a8c711844312a2282c8ee923908ee24540c38929078a212c10a81430a9a472a172c0171fca15844a6857b1282252c4198831109220a442c847712a214cc22288b508ce251c0598d611252123c1724477802e3f942b0894d0aae44f43348943122a051c25f84bd0a9a122c702892888974bac5af80171fca1e1c4aa878b0eea12042bd864b1292252c4a085df08461584503894d1066213c23b848b091a25442c691e51002112a3c5c01712a6) (q (ReplayFast.packedGroup 6 0x48742308e32829b0b3416d82d51db104c60968d990c2e3b0400b8f1b0b3a3c4425682cd05e60bf4719412d80663c6c7d08f17025a118c719412d9e364c0c0198fa11e2e117478985a10be20b2a092c6a316720f6c5394121835e05040e2921a81f300ec01c83c081cb46fc22e84631d4902162df85bb2089014613d83b9119900ee30b812d04b200ec02882a525fe0a9a028c03b0eb20ffc66d403b80a2100401d861702621d643a5864b061233ac072875107fa1d2c26684d3010903969018490810b4cbc39283f480a3014467280510b9a02148c68d0f18f613342318d0a810b02143a883fd0e96340c07287290d910396100820909aa0caa042c67f00a304b465c805105021464686405180a234440f3808501ca1adc680812d04b203e2072c5f100a234440a686bf114a205407283c5080d039624f8c7b00a2344488782010412107c184844c810b443c64c8cb91a0201446888cd919fe0d7404286cf017102160968d0d0bae32e42dd910f193201446888cd919fe0d7401588650fa21df42fd40519972443c64c802b025a17041b480511a1a175c14088650faa22540428d09261a33fc32880e50cf212dc685921d1a1e127c3bd80c71a0d03968878c9901ca12dc68586b7010a0c7c68440e58d6e443c64c812d19720144686828106d200ac43287cf0fe60214684930d19fe0d141b081210faa22542e08d0107fe2344635911d07a638641ce4085825a32e40288d0d0502443c64c8369005621943eb87a70f9e20ec32784b5118249ec89186ff0a0e14f40d782ed1a15014665c910f19320da42e0802b025a17c428c82b30f9e1f54881883b112a021467f930d1a12193c09184b5118206d424b911d0ebe01443738934810b32e48878c990a320acc3ea88950fae1e9c3e7883b0fe6440c0968d0119ea314c02385f106d217040158c3d024219441a280851a1212d4460823524f6471c89181b5223a1d7c0ca8051042a133c0728124810b04b46808cf518a6011c65c910f1932146415987cf0b8a0da42e0802b07fa100426192fd083a31ec24f800b010a4c246838d0518aa103c1198cec8a334bfc624444d80ca113464c41bd80ca146478d8e3f037a3cd21d0c0ff01850a0e02485dd05060e8228cc519037606dc75845199d2206e484c44e38ca245d2267c7b7114a41d2251c33b099d121610c8d1c88cf36dc499444d836e340a215c70b1e6910467908f3304223ba2045c5bd011619ea1dac46726e50db61ff86b311590c7601788f115510b2e8af8bd3098604547e08b5f1b1d0b1e44a88b885570a24231809d0556167485380c721490aae231809d091e16749a24289821a185c72b40c7818e132420e800d001e0aaa11fc5bf108a20ec3ec889308220922086c10d058d000e0018248821b02742ce8e99047e04345e98d87009244642478419082e3adc754800d001e16842d180c706d211642548eaf08da137c165828905650b2e3e787d50ef2225421885991175043608684d31d6e21c416584c31d510b2e3ea889506d2193c45d84cd1d5d043611f92ce813b0db411f837d1d2a0c74230837d021a0db4309809d058f443c71e409d847e13342c6867717a60d4c7d0848f0ec216842d18d871d6e00340078ea908da12ac25488710a0e137c27387cf1d321cbc3bc88190092113c215809d1aee0b2c16383b5061110a60698e7b01ad104631588ca86fb4874086c36d0b7e08bc18e846108ba184c2088eaf0072043492a910f095e130c26993471e66430c867802b10e209fc32787cf089a1f2c41d8777092e010426f84290d96429a086c02f207d001688e800502190db618e845d06da185c7d8436d863a118490e91050ced0c7618e8ea308c642dc69e9137216213242c686770ec23e842d1800f0956146436b431d863a443c794434b81a200fa18ec31d0c2e3e9a18ed25500724bb485f8fa1098642dc858870704fe14ec508427f86d216f432784b526461a1a11ac4130469083e107827e809f1dbc027431b8726078a08dc31d0235016e02d831a858315b415642bd8e420b0215ccef7179504de3428bca809f1bbc8794035802e00d4027836d1a2a04dc15c875a826f183406586d122c9013e027836d1a29013e0278137126601f415c89aa826f013c1998a6700fa0ae45dd404f806a013c3ba848109463f9415c834b066604dc05e8baf176a2eec29d84450cb6185c15e8ba9193a48cc929434b843200d4027877509020ae44d58fe50946196c30b82bd133206341e5899f12ee46443b3834b118e1d4c409814109c50af630583fd07d6480424282bd06f90ae61a5836d1a2a15fc1ec87630a6a26843cd84f70ea60ae43ab479ba32212e43a94535866604dc5d88bb50a6a19cc3718b9f0ea515fe1b68d1509f215fc8c8413786662e6c1998775026e1e6c5dc413784460ccc2518767026e2eec03e92390f3a120453383c517522ebc05e88c7031a15e4071810310161e340df81790ea504de01a86b7009e088c1998775026e4ab45d4880f229e227c349928e8f3b0fac91c457f86960db468a84f30eae1a64180821f0ea50db61a5879d23221e942bf836d135515fe3d285830946143c2bf47a58b06128c19987a51776143c9b38a668f4b1fbc409886f22b91e6e3cd87528f3b00d42c187850cc50d2e1a5898a86db1e741b6898a8f3b0d2c1b6c3d922b6) (ReplayFast.packedGroup 6 0x130c90e800702de354c0978d4c82df0da401584cf035e33e2097d255098647f42d0921d23f6001c22e8127059634e2093c57504fd046600385751efa31a413f8c4a819b12bc92a40418072132420c403d808215fc2868007019a00f408c846319510466003850d0afe185c02080cd0916146424a83690986143a066c617091615e4295931d018e132424a8ca32406105c5e98419024e34fc2d18c5b001e1f3c2548779112e139c26340418afe0b6c2868007008234e47a288450fb2118c69d931d0c2e328c0938cc2808315fc16d850d000e15d42ce861703ee07bc29a85cd0706114c0208463019a3534664827f1ec503362bb85730aba1662020c383019a14d430b80411e8a21143ec8463099a1354664812719510106694852d19c608e40208d510b8a179409786f3099a046429240418a5a338c11c85790aee1754985843118ba010401987e5034a36340b782ee8b9b13cc2e645358aee480c5e9848f1aa214d462e45cd809e185c28680b30af215dc240812b185618ac1828b7683df15e42ba85770ae607bc61a8481185107be2ce81ef0b9e118c2e645cf89e6123a2e6c58d1a9907de30b8821103a1f644208f4508c612546a68127263a329a0f7d18f0c2e15d42b98c31183a300423184f5187228d439f81f703de208440e87d91082280c7a28cc483ef133469641ef83de07dc39b85770a5a444c969930b0ffd166654c80bd002e26fa2bfc4610a1914b62bc85772005143e2bc8cc90a5a44ca16dc4af19ca1464003850d0af2443c16d850f199232a4093852d88c21f3c69d87790b3a480c5e98d2d1ab6225c630450f8916339488786772406031c7d089910b46003c25484e70afe14b4287457f88c21252296c579024e11843e78d3f1a4e465462d42db8a1a001c28c84af19ca443c2bb852d096a35346629203024e3e844c88d5108c21f3c16d8d390adb1de42ce8535a61634a2296c48f194d1466231850c8a1f1184651450d800e1434257850f1aba12dc8878cb08a1f339466880070af219dc98e92031f42264424785a31962358c0078c691aa612a47a484e70f9e4654699450d8aee15cc2868d330b3a350c22f8d5d0b1a1334617848f09ce354a286c50d1ac6001c2bc850f1aba443c30b8cb119a2009c0dc8369099e354c2618bd318d2225c62389048a1f15cc2c684cd1322305421f8c688a1b33ac2e28cb10cee009c6ae81b919d632c40038617254a33446a98369099f14347a244c79a4e031c6964495998633240638cc4886f0bcc40d42db809a3172016c4c3190d001e6b680070c2e3352003c02d004a16fc16d8c9123f6359c14680070f9e133c1224007a3f6359c2bc85750aee1de440c883b112e34dc2ce8d4924aa184c22784af08ba001c6af84950992355a16dc2db1ace480c67584af039a10dc3e7883b1e7e130c6ab4437805a29bc68942db85e600b42bc881b0f9e1de444b84611a6e16746a4402d98da00b464884631322357a016c02d022a0b6c5e9910f039a143c69184371a92487422e8d5e886f045401692ef098e10da287c02b095e16fc2ba857306c609243e787d71076218c79f8d570992357c38681bb0aa50b6e16682db1fee33f2267c02f1a25131e8fd8d670b3a34dc16682ff03b633542568c6d23fa168416544a79c1a385c2308d82893f1d3c4e191dc8923152c6d490d121761184759444d84464a721fec7750c950f3e5188fe715290ade12f86ef056d0d761ed83fc80e30f3c03842eb90ca0baa128c251089a07341ae8000889b0d7c778441f9bae406421f9010883b0864032414f829e1d120d3c1a700c10a067148e27050238f201dc03b0dad103e01d84c6866f00ec19b40c5807603121bdc03b06f5055601d8154877b00ec1de40eb807603aa1e0c03b07810b7e01d82de858300ec160440180762eaa15ec03b05790d6e01d835a84e700ec139401b8076006a148c03b05210ade01d82b6827f00ec09f4091807602421ffc03b0d5d0ff601d86f487b700ec33243d38076241a1dcc03b141904a601d812886ab00ec1aa43618076129a1a2c03b1a310cae01d864c863f00ec32b42fb80763912176c03b1b41012e01d804a85ab00ec32f42a7807622b212fc03b0e25084e01d8212849f187c43e4235843a4a12104c33b0403005c4b741c5843e2faa04bc25f24722f3c04b8064832b00ec369414d8b9e0e0a09ec6ab070504e62c0864a81374bac01d876d0136192a086c29514d214b2082c13d1bc6005c3ba89a1029a04146bc80bd08c22a146ed855924060bec3254105829a04f40868481002e268460c80b3027204142ac879f150a2044704414d9bc6377c23192551af104f60868c15183249141ec8bd8821b043492a8d79002e268405f80bd16d2143c542410d821a499a09ccc13181645b42228dda821b49546bc84631bc50216042809d20890216042910f1dd50216042903f018e44dc81d4085827a3dac098827b0c4e37840128df7010a4114231810d1f82495497681af095e4b2c12787070f1e053c81d8139201504c613d81e304f6462c466412d825a3c648fd8e33025a3c642e281310cee3c5a098c4631e3504b678d812d1c6611840988f12825b065478b86171d8204b46cc80250be2191478d814d100a1f3c3bc91fd0b421174789859d22ce4134788414d8c2e3b0400b814d1e35065678d81311e26))))) (q (q (q (ReplayFast.packedGroup 6 0xb268df85e1057a0acc3e7883b0586048c3279313092d0b0e81c80ff1d4d0af672a80ff1ed1094e8fd8617235a15f43238649002e3f9488c84792216003c675860d0be20af412991fb27760c2215ec57d002e27244e5896b098219bc31482d504d50a9632c8d8f0d220a7e2a38551139509d61e28709061225ba129c95b12da25ac08f896e849f014c13940b181620d52107c2d50b6507de8c7839883b727047fc41d99572076456b8017128614e4566858510da1e7c4ee8ab901c2132c11a41d9959a1adc28386ff03b22b44345841724aa10642d0800d08b6163424841d989e62b4c4ee83b509022b3a0d4c33b0745067626d83d70b5106460a083d7025905ce2c9822c82df117c23190b282db3bb471684631dd10236046827481a3038422640cb801a067201fc34b0196034401f807d230205b41e283ed02de05cc0f18df71c86478c3fb82d307c905ce01f80cb057a05b20b7cfe5057a0cd20b6c03f019646040688fe502da01fc3b683350c86134c200416d807e032c8c081e30696034400b83150ac1001e0038bf882bb001c43c4151800e1ed209cc0070f19049e003887e821f001c43b40e78e421c6c12f40cb807e054434286810d12032c09c801700fa248c0688fe523c612842f88607078a0f4c34980e7005e185442840e7802e00fc0a886850272478c06584a1078a034403e80e7145e10943c8834d13f5039e1a581390eda00fc8f186071fca049c0a8868500fa039c0ae839881cf039c7f2803f02a21a1409c91e30d021a2430383d30eda032c08784a101a201f415292cd05a6072c0e890ed09de084a073c13901cd05761b6850282a304e401f876d0cc610048f141398c8e032c01f81390d121e1a09cd315007d032e1a9803e815b159c56c403f815a00fc06581390ace19f209cc03f1fca1db423c824e815b02b48dc85df25d502b60b983ed07de02b430b910f007e3f9409c807f194a18ec31e852b0abe159c3fb82d90d3a06642e38bd324060aa209cc13f08f2478a056c76d007e3f94056847902a21a7a056c76d03b5021e04383db0551021e9b7877f042602a41d7403f807e02b40ec8ca5010e1db409c414f802e379a056c087073e3f9405682d0810f1db401f807d09aa33ac353403f81a206a401f808702ba47ec96640878b0200fe3b680d1007e05b40ed81e321b20644043820f06de06a4017817301a23294392819b006e07dc129814e82db078c0c881db041e06a4017817307da0f14068801700fa14ac0ea8e43068e1fdc106816d05ea0d140b7419183b60b640d4414f835200bc0b983ed078a01f437f81af15ae2b2c917880b10060a7c0c884e3096e1972043c1db035205cc1f680d10262021c50282d8810f083c098808706fe1232043c0d102e60fb40d4820f03b604c4165802f04a6005c37f81af027e097c16c82c30afa066c01b86ed059212dc04390d9029d0b2e1c2834504be0b6400c88c283b705cc0ed824e8323000476f8f5d2012170425b82b318d61f540c88782853f0fb456583c5067e43dc8aa8e0515a9094e0cc83770545093e652864a841f192c3a781a902e60f14068807d194a14ac0ea81db039e0d74098802f0cba00fc017819905b2186c14f41f78e9a15bc1078326835303440d4801702e60f1403e81f6847302b40ca41f7a1f207be4b5833b156506a606881a9049e01f400b80d102e60f141f6833f21ee381412981f70352088c202880b100608e40f786d9072a1c7c01f860084a725ac4af8969236248ba127c03f033108e69968aa683ef03440d4839f03df00fc15141a982e60f14068807d168648bc409886f00fa20ac5a14173973a01f434186430a09041628d810482df09441c8843d07021972041cc25134e2a245b7876302e607cc041412f884e0e0a01ec03d25fe17148fe8ceb0c2e4464885920321b2002c257930109be11742308e3b0d9a395475983690246193c11f8496807b00f42f186470c923f948fd85c519d6185c88c93032216480c87892a504a6436400584af04f631bc8ce93010902137c097802f02de3e942318e5082df005c7f28c6f04a616fc12287cf107605bc0d286590e0e03920d2d0bb215e30fc793416f8b7e09143ea8895002e3f946378253071a18442d982d502de42ec468905882df187c32c846301ca3a7c5088e36825f40d47739033206e093c7b241278b860c7c2d941198396103a066cb7312de01d4500403d8c921e0423a8013035213ac1488458804300bc01083a0805b15640d0822b03bd001e88c85790aea001c01e80cd221e31cc0168ce524062f4c63b8c8b18823d243e787791076225c6408419082e002c2cf843b0d0e139c643402d807a0334016803d019a443c6398007191a15d430b827f18ed033606691fb000e15dc90e92550c2e130c08c812f024e35446a98d4d198a11747a48d390ada1f3a093c0071e8a21143ec816f024e3efc6ad416f800e33447a48d62824f001c32785750aee049c22e8ccd1986126c2ce8cbe825f046492a84c3243a443c8fd80070aea15dc6588cad194e32a4327845d0936328c2ce8c9e82334954261921d221e001c2ba8573023231146588ca7195204547a2870708ba20fc0b78ca28233495430b8119022a04bc92a84c30c2e487400385750ae633146688cc91e8a1c1c22e883f198605be4308fc1035e154a097c11524aa) (ReplayFast.packedGroup 6 0x18943e4427f8b3a3f4211fc41321b2361471d8eb31caa39742ce8f49024608bc13f804712023a820d2c42105561174231823f050e06942ce8e50834b069400d42878b3a3a9211fc59d1c6d0696143828d1b9a11d46c0403da232185c21082510556135426684af047e118401e82b1057a06942ce8e0e834b193c25782f3190a1adc23084cd09aa130c21b87cf10764c4c0d242bd85620da42ce8f26856316747d241a58b3a069211fd0d91b0a38ec7598e550246008c32783690c5608fc044c0891b7108a61148f98854b4c0c2cf931684a317142f1910b0412002c27a93008443385c6d18e2500363872104c0050c1d07be01c842883173e5c00d909482c704b4384842a82c3094405c8acd15a6277456793ab1285054e1038152816b0384084921325450226158849680af00cc97f8617097a015c00b80888083045402083530399010608a91ad1e1a045478581611c62010405a4161822a118478280c7226e3c1a08ac1151c623c242318f0c822b47ec785925525da073426180b58cd217c478680b51b2e045435e83c8816b3c1c0e680b51e0616740b040b5887e175402480b50ef208844418ed708da04ac0b0d21d1e0a117478440b5887e22045a98ee080bf005c0b080b500be322403f8dbf244a171469584890c1d058602f876d022102d602f876d1fca01fc11c864a80bf058402f80b500fe00bc0f18de72376134c26a818b04ea3dea0b0c0b50ee23224257868e816b02d40178209156e058c0b089d882c700bc6f34161a6a63dea05ac05f016a00bc20e806502c224fc4b789171ab24cd40f7880f0f5e0c74225913e82c300bc032833b156e3c741ef84810182379c6e98aaa816b00bc02f831d1bce082449f88e511c22ad455b89d9131202d40f7848109e62aac9d58aae816b06bc87c935508d237441ec816102c602d2104c31d054a0af410440b5804e02d468b42bd8bf200bc19d891703f23dea104c02f04110a9619d8f7884eb0edc6d7414984ea05244ea429f85b209cc07e4215842a4e0214cc00523c623743c34283a54e4cac4a941498286052450c42758286051c539400386ca17043278fc90a12224c44c883b0fb2000c24c4271800a0aa2129c5451629093e2ff80d90a7d083e90480050cc60bfc4b3420b989a015412741bd9fca172c0bb822d0781066e3b3844c83171dc436c864a82df49543b884f90f0a47ec32540df9ad6467432540d1976e03444d3407b819a18fa035c02f061207940de403d8e3242ea01bc2711141006e015801a805b396471f8eb921b2006c755400599d64bfc305860704f6005c7f28617221647ec90192a5235a446486c84af08f2001406f806b006e00b401e816f002e00b401e807b08be118c072cfa900363caa016c30505b225bc2a285510a7225ac032802d12d101ee20981cd0336048c0dc846308be43042ce90ad009200f48038093041500f600b8fe5025601b424086f3054900de13d92ff19d6185c88591fb254a446490184af000a037c03586470c923f948d68479001e4364305860d0c0e01a401b8eb9007a039201bc03700f63962034ce391ca601a475640e59fca11e490184af2216003c8fd86170c161834303827b00f607340cd8e5b1d3a16fc0f587db0f9e0a648818e610bb624d203dc0170e0e16f422e80371c4e391c72884b3005e39344b78253060a1e3c0958481053d00de00d803700f5037e86c80df0c5a36246c18d8b263e35ca06fc04d08c6385a035c0050c8e192490184af23f633ac97f861721b24464305860704f601ac0e6803701be3aec07f8e2681bf01ec07f84631dd901ee2e082450faa22547f28e3f0e0e0e344688611041e38ba035c0050c8e192488c91ad240612bc885800f23f633ac97f861721b24a94306827b00d6066c03d80df1d7239f401e85bf1d3a07ac07287db0f9e0a648818e61050639b403692e70c39037e07f8463209101ee1908f6e80d709ec03d80df0246193c0c58e590e0e16f42598e4d04a61e3c45d853b00d6224a129c0811c96188c1bd8344831703fc94a40df9ece03fc729407b803601a407f8463207901a615987d5112a0da473a8eab0e0e22ec2cd802f0719006e15987d70f4e1f3c41d836911821a1c29e9122800b480c25791fb19d64bfc30b90d9223246b4952910b04f617c42be8733000a46fc2f082bd058617041b482b30826048c32788a1118231ac6dc87cf043a01a40bc875f1076090424b818b01be1b0444f8150800b480c12984810c2e4a948d691192216002c25782cb23f64bfc399857d0c92005c7f28479001a33ac86c860b0c1a181c13d85f1000a07347648f351e4238ec5018275009211843eb8f270f26006c095807b0d260c145a8896c800b120430b857d25fe436413d80051fa63acc8638fb52152118420981230b7e07ac02490bb0f9e04ac1199000800b185c1648fe508f24bfc86c80051caa3ecc7d68461141e3e947c992ab08ae45ac1e140058afa09ec00b85c106d20acc00287d30fe2033c185803504e24314753846112b602ac857427185661f5444a87d70f4e1f3c41d83690b82048c32788c1092e448c13881b48593410c774903920823da46cd827f0a0e115a129c617254a46b488c910b240612bc8fd92ff0e6633ac306827b0592094a165cceb0c1a09ec980803d09be3ecc86290d11e6a0acc091864f18a1)) (q (ReplayFast.packedGroup 6 0x163a012c09d2199008e8288b1d0a962c1a010cadb03b22b52004c0090a761d52004c71d1841000688c86170002011c010910f007a333c01c91fd0b3e13b490e9255095e16d42d280230066167402e8009008608fa004c00921a2073485081bb00b10026016800900c6009476681bb1f65018e6d181bb1c39009601683650012193c396802500c60bac46087cf02c60f9c41d81230111018e46f828d00c6433435c866680bb06bc08c8059001200b67cb909d1c060a34016400980120d941b38ecc8013017479c8ecd1b46058c012800880bb01747d993591b750176091802b18d612cc866828d1c3901667128fbb21a60734850828d02461622019c02123fa167c27685a124aa185c2798415087603dc2418593189a215c8d38119060603d462b402da132062c0964023804200f40009255004613cc0b48fd5008e43241528e170c2e3ebc88c90cb221e3cc446f82b30f9e440c705836f082a47f42cf843b01ee13e427685a3243a167423d85910906164c1ad8c4d02322e7428a91a70df9008e010921d0002185c01e8faf008e432492a80171f86385c146823f2232432c8878f3106d243148fe85a50b6a167c25780390b3a11f40b7802d0026028405186b900463fec84a872d05ae1c2c33380c9019900b606981af18d60474219801c8043011c887803d0002185c88c802d1f4213344c8800b082e123c39d859f1d56432c7d78f312192385c276843b1e9213ac3eb87970c76167423e808b2166425404a81b7004240f2016c03d000201740168032808f094490140339d56167422f90b2805b017401e80010c2e446424784af09aa09440198169054a237c86c802d01223b346dd8fbb1e9a193c118804700b2048c20980950e8231c2048c48f09aa185c25780012232017401982a5007a09440b488df005a4364110848f04a2135425780010c2e44640724033891e094426a84af00ba00f40008617223200cc04881391d6a3624146802c8273446430b800100ba123c25784d504a2137c019809121b204e4072c59d08be42f4860828d01c904e66d18e2506d2048c32787a325b5024672c845f00b316747d44033891e13cc26f825109aa12bc02e80010c2e4464981803300b2078c7e185a504f608a409c80911cb23b34013845f0b3a039209cceb908be1674860409184f6006c3278f391c7e00a404887cf1076125c249811d0a0e142400e80e5015e0b8418286028123210c776405d807a000430b91191d623ecc86890c5091e193c25784d504a23cd486683690246017426f8497108a1f6448282b30e3e387202ec1230826185c7d98029045e05a41528fd911f6387402382b30f9e20ec11987770d0e3ffc04a850700da42e201ec4e709860e5a000c001002e3f0a000c6172232000492a84170832123c5d3920321b2167c005843b09ce0174048803d052a04e47458ea91b061c242ce828d071a184c74f41398c2e2e9c92a848f007a017414384610b3a0c2414a9033094e03fc04cc01712b502460009255091e1cec20b859f0832002c21d84e709d613b423e847b034a022e2c6813f05bd0176756859d08c242d201ece530b3a11847d140018c2e44642668001007a3ed42ce845d1f5500f630b84cd00020244158861309aa3b2426180990c9e12bc7b4802f007a3e4c1b38709011500f611f847d007a47f42cf84ed00b902462ce809081f3005c7e04091807a47f42cf84ed012203e2021c47d0086008a07cc4c3099a00f4000809923fa16d426a861708ba36d476293591f21026630b8fad0b3a11747d14001807a47f42cf84ed0002024611f847d00bb008c08c804383f6005c07c402389da0464001c09102e6084a000d119095e130c26a84cd04a200f48fe859d045e16d430b842100ba0aac00183570086008c0e68e1f2176433c0008123120a184c32a815d0f9d01762669119095e130c26a8251007a47f42ce85b500ba09fc83d405d8b3a47f42da861708420174011908080bb185c02e80438b3a47f42da80990c9e1c1c33d889908ba0df43ec89051b3a37f401584b28007446425784c309aa1334128803d23fa08fc23d859d0b6a00e430b82ab0086026409c812d05e23f2400188991b3a1f648a24139805612cc00d827b21ea22f204cc59d23fa16d40e6812308ba42fc709908f051a0d8c37c404388260cfc11784af0842008c0e68e1f2176433c84d81230056184c14682f106c64474635824902f605e40d781b30f9e440c0ae8653008604e40a888670ffa47841b98e0b1fb6018c0b48377267613cc00b8b5519ee2ff2021c043013209020aec83b08261f2c24b85d709be05a47ed4023882608bc32782bd025a37fc84686b1212e048c7a4861300461f3c3ea87cb0e0a1c0441d88950ba2174c24b815d109e18cc88e92e903690af617888b911321f648a288711b3d0aae257827f21863cbc8638e15215e4244146802b0c260bc4384838c84ff09fc22e90b484ff09fc22e8e0c84ff09fc22e90b084ff0a1c48287d3111609fa143c36906ca3c5213fc28d004a1c1c12387d5112a19ec2cd827f08ba422a13fc2f11da508fe20a8382807b1334261803d034b069422e84630b3a3a7a0d2cea708c21674857403da232185c210825105561ad426a84cd095e069401e84f302d223ec11f84610562280c3ec827f0bae167411784131e4e383c85d80230c9e) (q (ReplayFast.packedGroup 6 0x12045204137817228fc49489cf0ede0d34251812f802247ca091c0a509f22922052c52b0a8e1a5c2b586ef139e04dc05c88d7227a0b9c3e1866901ce1a4c052926c823b13cc5224119a43e490a05bc2a70de202dc31c8144822f2634147828b1b7503168d380c4822b0f1495485aa821b0f5c1ea8064803712c400d40438d0a010a07bc21f170903d6017908881e70cec2f640c985123ad205dc18d037d02e605c8b1b0176292c03e8b1f01e62b1c00b89550352032400b895501c202e458d807d163e1d8c4f482230816204c3d0823515ed03ce05c8b1b0176292c03e8b1f13d2005c4aa82230eea03dc8bd880f0f5e2bdc23b8b1109e61a3a05dc1af017603d44f440bb835e005c4aa80b91636179c05d8aff01c603cc2ab8513162d03ce05d8aff002e25540d785e701722c6c3ba8af7002247cc5638e110f3220bc7798b1109e603cc1cf8159022902ee05c8481163502e605c801712a902e64f480bb163e043452587bb017102ee0868a4b002e25543b48117023202ec3b4801712aa043452586f107d60b9c05c855b07ae2c5c0c78188823304345258b090a8602ec00b8955043647fc43486eb01720f5c9f991db15d206a431e9162822f2ba41e58926817704345258ab5022e005c4aa8ab5021a292c2a380bb00be086c08c928b020d04660868a4b03e6217208bc3e10171043601f8b1f11d203de0648b1e81eb2c7c525801712aa071c05c40f393d21a34525402d805a381c56640ed8a621b5454b40e58c2e023206cc39f0db2485a040c26b0b5a06c2018c18500bd00ae3b8848108a1007e86c81e7003e3dc497f90d880530fe41fd402782b60fec01b401f803e4d0c01390d90636005c00f83b10d5a0d42013d0d90636036445892ff0d6e009c01580291c520a047178e3d0bae16ec2fd88890fb24bfc71e86d1039a38b41af802f0485009e86c80f50c7626c407280f321b203d401386370c7a005c3b892ff1d7636347f0811104b60c2447a81730061009e86c92ff01da175435b80271c921954368871f1cb6020425a830e81eb43643b892ff0c9503ce76380271ca503b676580271cad039672780271d85036697f86a50ee218e45af825e81ab18f431c863b01da2002069c05f014600bc4f98dc516e200bc5b78b73177a3d2a064c3d9017102c602f813d073102968e085e88147001432d406b8ec63fa4388406989e62c4a01bc0030c2e0a54051899103c6015c13d93030b9216d430b8bd3052e443c18484af025a07940868065098601ac27e802b006e3a34034801b1d2500de0f587d10efa00ac231909b1f96424401b90d68147264497f909d0006028684b84631d1d027e184807f021902462e18208811b0014156408b817a02fc032408982b20104031c1490539017601f8bbc809f446402740598d2a1b7c335875f021e3b92023c22301c61cd44864011a3f617148a693030836185c20b800d001e00440198017000a191c32491190cee4a94023805d00b2017c08682a30716370c16c840280b3191c324805d000a005c184830500b2018c18c84f90de60532031c05d0e9a08248e2818722d20c9c1c1820d09e60e3c058816080bb0654176820880b3414c0ca92e480871dac12540338db200141cf402d9b8e38d2010c0b9028228aa00ec08d0261000e00b801d19f2000a00ec0030d7a47ec00b83c923f6000c0b7801706724bac8fe85a117a6130c35e8991068600e468f8d8d0762076c10581170a060c0c11b85d880070074016803f000647ec30b8df7055a1b0c00b8039065e00043ba910f24aa47cc32584f300c2127c0108af0805b487400191fb003a185c6fb82ad0d86005c01c832f016600047e080d30142028c04f83fd16be01849078ca5221e149c1df80219bee0ab4010841f08d609d200ed21d002e47ec92a84c3003a2d7c2908d8f1f81007600091fb00720cbc00191fd0b42457c7b892eb0f0a0e0c23f820d0b1d006602f84348007005c30b925509aa130c01c801901aa034c02191fb005a0aa490e80031fca00048fe85a30066072c0e883e907b6226c00e8dcb041e140a019c3031fe62d7c3c283831b1e186200cc04323f600b4154921d000600e4197800100260064051809f006607f402c806301ae0ef401f8089221e017427f829f0d6e093a044c01300fe0c9413c4063807206f202ed21d014a0284261852309aa12bc02c804323f600b4001827b00720cbc06b83bd035e00fc06c85171dd2410c81f8f69207216e46ba4059a3f600b402180a1013e00cc0fe80a500320aa490e800300720cbc1c985a706ee08b427f84fb007e032413984c307760ba4291830d0cc2145c81140438002495426184f503ed000e01c86c31f42000a019c32b0efe22ba001c617005a00e48fd803319ee034c62680a1013e495427980030efe05da019c03324aa47ec0168617055207440e583db03ae3f9401c84c323fa167c021877f0b4e0ddc139813b01e60ee2021c1d103960aa49b782fa8067185c0f7822b1fca00e4000910f1fe6078425f9178805b4954398802c8043008405c402da4aa130c90e803923f60004016803301a611443a3812e806747f42d0859f006500f61308253163100ce0e881cb078a02cc5af84511b1e1d743a3838322be1cbc23f815501ba04c403090f9034e2432016d21d221e462c8fd800103de46cc97584510ee2) (ReplayFast.packedGroup 6 0x164c2c6931500c603ec0658205040e068447a8361018a09346bf4063806a0564031816c824713e498a81aa803f120400b816f09f2095400f848702460564031852f1c75007e00284f902de2ef435b827b045604a402285951112339498a8417174e00dc3ec801f03561ad42d191ed048e0e4c1a7412989f20fcc0cf80fb845605bc2409209002e13dc2c6931503be032c0d58c65072603ec094410f800a005c087877108a2043c10f8017059a1bfc24084f904aa482486a880d111e204c3d083dd0ec618ac9db8162821f087c86a88130f420f7400b8035021e26a405f92450326308c2408c0e821f087c86a827b025a18ac40987a1002e043c3ba80d9108e058a076c0ed08264b72087c21f21aa204c437819717fe1a6c0874161802e26844d184f3134d043e10f90d5102621bc0cb880d111e18ac1ee890902d61fac407889f0ffa213c3d7881510161d8c37f8017006a0e0c4878911134e305460e8bff01da02fc9698c1b01de09646c882af0dba0ca4087829306221d22096c62b043e04b400290d510261e841ee803502c210e40b9826902d105ce1328169802e058c33783e282c70be44c58e111735058637186dd0e72087c09690d5101a223c1ee86ff006a0584295870320921a2c01a84c51a42363c60f41618dfe00d438a8c172082158c2ae8bdb183a070460f412d806a0e4c315901a8177086469780bb07be118412e412383a647ac09640a18246141201bc0370006393201bc001002200dc6d880451f1e3e5c1088f60808b427400180a11f4219dc0229093018e02720aec00305c5009e1fc8026825b018c1fd812c829b12bc0a64155800a462a0a6d143029a1f542cd82c6827b02f40c940f19352262c4d389ab13420f64113854103d1036600291f281a70014721409b81c2038c5d7404f8b82013a01ac017013600d406c809b01e2004409889490446017c01a9121055e0ad40ae830715c204f488a820d22f6202c4019125067e0e2456e80d302a9057601a863d02b700448f140f1806a026c0ae815b01e204f20adc09b02ba056c2f88161067602e44ef81f9159905864d4891d03f2262a0adc6ff02b6058c04d803500be05a40b98d5912660ea40b0417382d2026c0ad803500be0cec0d1925d07520c1a0b4c0350e8647ca0b1c09b02c6269a0aec0350ee205748f9416386762bd20b0c9a727ea26620aec0350c7a06547f286090c0a1bcc0ad815d09ea0d241c1415d8ee21a3a0adc0350eea056c27c868e82b700d404d922520c104f604d813d15f1055604d929e827b0cec4d540f18c7a48948f140d386820f1c1d392ac813700d4002863d0136478c01a920901a5026e01a8005242e028c09e8035000a485c051828516be4bac7f2863d013605544d38bff02fe2f7461283d90446102415a80f1101e0c8c2948c1a82ab00d431e80051fca026c5af8155075201bc87c415585ee43e2078d261056a081c10680f124b105361788709029905460ac804102a20f3a0a9cf65051a376a08bc11725b101ae516806b144d05462378143028e29da0a6c5bf0f8d01360268df2824f191c7f2823881db03b492480490ec61b0497484730d3216e465e85d50cd622043be87790f961b844418631024d05265c1840480f700bc9e6807a827f48fc92383f0827712ec5db41399552252457c890b15d904de00181e48247140c00091a0823b05644898040823307d466340af8a3602bc03c8077123d02be4a6807513c1029e05380af08fd020e11e87f50105040e1508257094903b610f854f1a3902ee08c8e08814b3f0c2c74069802e3632027c5bf11b1010e61980ec807b1b942aa4023808600fc021852b007a008c02781a1045644b2027c03d009e2c2c2998b18809f152c29c8b04807b005c027854500d21d8c4a9822315ae112401e8739014a040a01ec069009e151422480170ec6029402780690a56010c00b8545007a02ec2248ad70ec6254c11180b9191e45ec0c1880b08c6043c69286930d361a645628adf161e18f494b849d02ea13c428a83870bde3f5a05dc73d00d2013c2a2844915ae005c4a982230176040e18080b8817715143b180a592a613d457a89e7161e01d49df4069809e005c279806909f22bc2034c48109e613e405c875f1fca01a448a894b129e087c9b9842310aa139440a870b081101a602184f309f202e429c806913c645f44ee40698a56120427984f901721d7c10e807500d22bec350870b126101a603a84f309f202e43af822b01c64eac58681a1069a017c1998ac11b2a2b8c1e6927f0206057c05981530425013e00b8957009e13e44f580b909e6120457c8b1327562c02027c017008600f44ab8b1d044a1da42c58873102a456487c923b00be2b246ca867515b5010e00b804f0086152452185511615013e02183f7009e273c27c811d125228fc0f68138809f010c1fb855115b627ac03488f30275010e29580a50246153402784e9160e005c4a980bd13ce1bbc09b804305ce02e41f58ad70ece2b9c0a080ba826f1bbc02182e715ae0fc497389e7093a2c3c0b380b9026e21543d98214826f122c24e92dd161d013e00b81230a56153429d804f160a2bcc4a889e500ea13e427980b9161a04dc350413b89f202e209bc3c50796216c5724123814a29240918a430a66013c5234123814a29240918017026d04e610e80b92276)))) (q (q (ReplayFast.packedGroup 6 0xb41cf8035024e262c1eb840510161fb401b402d8902267c48e89330eea002401a89ab1c121544409880b01761f043f689a5073e1aa44c580711332453c3238036803f0024014801f15ea005c4d38a2900e600d45ee803f184a45241ec81f5135d007e0108009073e018c35484f902de088c03e8481006a007c5168a19144a1d8c1ec86730a96017401e806b14420fa45e7401f89f2088c03e8481001200d400f876315f230445f08c1900e6051c9319134803f088c03e8481001200d400b840d101e1ebc047802d003e051c09c811902f900b601a8017005a21345eb408f806a005c057884d1815007e00b807d003e0f641118035081a203c3fc84810012152c0a3867306d600f4216833f0dba45042bd8ae10136331a031c01700fa26ac3b18035123a087c206880b0fda12044cf8775002200de0048949006a47cc0988cef12ed00860148009006a005c01b87670042015c031848100fa0de400f808f1292247410f8d1d101e227c01a9011203618ac30b80351bae1adc7af848d030e12b404886c1203a19b40b0408f802e1d9c2408009006a023c63c844d016602fc6f3901b08c2185c0559012811f002401a848101c6288c8f78aec80c7002401a801700c5022601a8511151100860048029006a005c047802100c72bd403189a6810700d409e8a2300e62bb2010c4810eea00dc0048035002e023c3b380211bae119c2c68009011e00d480d8fe5202e15442a6845d003e041480987c3056d00de0148017006e26a44d3808309f20472041c035007e13e44d580ad134100de0148009006a015c01b8af500c747bc514403780c6015c240807d006e13e40048035018a020c0118088818b00d45168a25015b152c044c58d202d020e01a91ee806f002401b4063801200d400b808f00c602e48f78a2a80c70084014806300222f743b892930db5018e004808909f200d457a815114522a2427a80730bea059c60d4021802e008400486a90d66140c24080370ece007c349858d00c6247464b898a80c7005c047803504463484180802d0679017651191f513e500de01a8017017226a461391b503ba303a010c6a90d66140c349803500fa32bc2c691b90cd2135c690804100422a2a014c0350975007e4d5800915f2088c01a8a2d00e6331c20681f524f9002630b801f002e00d400480d301b21dd4014806f010604a41368813016608f48e489a7042e2a22014c00901b21dd406980350196002406c8775003e00d40148fb9184500a600480d90eea1d0c3ae801f002e00d40148223081a203c3fe803701ba07d488a919304b24b447dc8bfe806f002406c875d003e00d4111840d10261e84002810900ce4dba014c9a713161bfc33785af01e210bc3ca89a28013002400b801f006e0f14094880f113e213c3d78815006a018c2c1807d015a034402e8bb9145600a40878b7080bb018c2408017003e00dc1e28129102a203c3d7884f113e00242c1807d015a026c01a876700ba2824014846513e501760688017003e00dc1e2812910261e8440a880f0f5e213c44f800900c6160c03e80ad0446120402e880d111e043c06280d681a3005c00f8037078a04a440a880f0f5e213c44f800900c6160c03e80ad006a2eec01480d081af005c00f8037078a04a440a880f0f5e213c44f800900c6160c03e80ad006a2e6c0148b38818b070c2318846815b007c13d8017006a233c4d4898b123a26ac10f84b901da0582031c017006a018c25d89a680c700d409d8017003e00dc03180ad078a04a440987a107a102b61e2879080c700d425d80628053202c3f688130f4200a47084063803e0a1400b8037078a04a440587ed10261e8401a80c5134e2edc014c0b301c2205c1828067055e055c1384009806e000c1e28029060a018c240812b015a14ac05e800907e902f60028b5f05324c5489e40ad806e000c0148305078a018c240812b006a1d846cd40098a5648fc0044063803e001400b8035050a11443b6823d239203144d380bd151100a600f8017006a0fec243876d00c60a1406287f50a564464014406387f60fc43788017090e007c1e28129102620dc24080fb024626a44bb8933133e1d9c09992a3134a110c2ab813e80bb00d404d8106806f00dc0018308806f017409280fd002e007c094880d0fd604940028045006e02cc1579223115604b407785b70202035c056806282030abc00b801f0252202c3f688130f42001402280b304f600d4111815d01c20404085831282bb22ac91180b3003e005c01a815d013612045db80d70fea02b43a4415d803e2ee43b38035089904b60ae8124825300d42038405044626a2092c0370166007c00b896116e22c9c3b38d2480bb2ef401f8124806f058c02e8017025a0b744b08223003e00d45b88d1d10161fb459380e1000a09ec02280370b7604a43b287d10efa17f486b85d1062d04b60968163824a04a400b8486815b0b9c05691b6825b00fc5de8621006a04a437b8035204d042e2ed810a825300d47384123806a088c04d844d020e1d9c3cf8a8b1022138207dc03512c22dc404d819a81a31dd406c8481003e005c01a807d13562dcc613809b0ece02fc22640cb89763092062c03501a1018e4b0862b1355007e00280170ee211447f28771000a007c2b2801f000a459200fc4f902460e4c00f86630c6e3f940b7920909ee) (ReplayFast.packedGroup 6 0x73c0ea8041008901266f091370d890116002807f0cc6021c1cc40418006001418283e921063154331936e80730014007809d0b3a185c00d800904f600e40d78041008a000c1448e9508c6386c1628fb1221203fc2df82450fae1f4c3cb87f10186033c049830b1ffa31541f4862080830f14887813680730014007809d0b3a185c5af801b001203e414484631c360b147d8910f2232442407f8411219e0da401c858321f21e140a6804a8073037402084c080370014975801b000a003c1fe848101b2200404e400f800a003c82280392662028a01cc00f000a4bac00dcb5f07061e14025802b0a06130c4e08068801f0014710800f000a44648878f39000a185c00180c91f6e434c004801b219a1334063848f2191006e13d82b30fae1e9c1b4801b037212dc864814b098601d4062400f800a42f4710827b000242ac30b80032232443c0248fb7019200948698f39009e0da401c8095099a3e843b086770f9e123c007846d0b461de440c90c9095612a428384df089e165c218406b80ae0392031c057011901366fc80031af6018c2308df108c637d41a980c70099018e6bd8fa108c637d2012c09d0192009422f90bc808313e4051403189f21dcc0d7815903220fec88c83f90a5600f40d7810d020203d4032854d01fa050c018876d007a161c202403d80be0014088403180ca153407e803d27721bac4068409080a00c44c4403d80ca022c3748200806f4464008802b22ca0e0a01ac3c5012d00b60168333002200b41988060805b0104003805f006e00f40318035011200b40358083007e478c3878106805b02240aa8309005a020c1ec826f1f060a6c13e8fc680d70f6445f810b25f619c201ac007007a018c01b8041006a17e4035807b00de020c044803307b20112037c4810022478c3b091aa80d700f4020806b010600fc00891e32356026c0e4808880d7001c01e8063006a00dc2fc811f011100f619d8037806e00f4562803f01724d9c55c403d817e01042408abf01c600dc01f9239017217ac2898ac2806f00d402080bf007a078c4ed8075006e0f6455c404189960104198805f01560f1402083e9007e001c1cf833b0106034c031806b0ece03dc3378263101e023c44f84dd258201ba055c0410676010400380ab01de018c05d80830cde1d7c463880f113e03cc09a808e81e7001c03180830cde08643af88c7101e040c3fc806b028231fc88b835901e502ee0208007078a017c1f580bb073e001c031821909ba01bc34c86150bf200d205dc0630ece231c4058803101e1ff41f580d3005a0f14047869b06820dc41d28259055e02ea077c331008102ee1828155026102ae020833101350106020805f017200fc1f480aa817328e419980ba815703bc01e80ab0dca001c05c866f00462e7a020c103035e03bc0a086fb0081040e003839e807b2b24199803c81572aec19980aa80e3000c1824007802201c4003806080e30044087803506760cc418c8771242e2d7c325806b020618dc03c87691e8e43e423484cb00de0f141ec814709ea0514038410f8ee2004490b801d00164a32003c771025e001a07dc72f0705001e1998ab901f60f6400340fb81f60ccc00883190ee2017c90b8b5f0c96040c5648637007e05141f5819d21f1001e3b180fb0446078c08792af101e204c40587af10de001c90b90f90205001e3b891190db21b1c01a92e100ea38ac23b8c07254e00dc6fc8dfb15be2c3c0fa815f03e218f43808673000e13d415f8c08821f03ec87c89e681f703ec1ec810e81f70c6419987710022485c5af864b159218dc2c680fa821f13dc01a84f90ee2043c09783aa821f1d8c03a92af24fe203c0b387af03022c0a085c037051e0112010cb811bc5005e00b80208213005c2014107802e0472052c017014900ae00b802a820b005c17e40cd802e0332081c0170505021e00b8086810b005c0424101802e0482060c017018103f600b8cae81f73f9415c40f5802e18d2074c01701d1016e00b805a81e7005c07940f1802e0ec2077c017075903b600b842481cf3f9439340dd802e244a06cc0171fc1035e00b822c81a7005c4ba40d1802e2322065c0171189031600b898e817f005c4a040bb802e24a205bc01712c902ce00b896a8163005c48b40af802e25b2056c01712b902ae00b89468137005c4964091802e2562047c01712e5022600b89708107005c4c2407b802e2602039c01712c501c600b89ba80df005c4be406b802e2462031c0171305017600b8924807b005c4ab4039a67e091a01bce03000635f46ec86170612017c03f866308c637fc2669106805b0044016401d96be0072016c78b005a12043b0402d805a4464396402d802e00fc6d380391f8200b489e91fb16bd00b63b68fe5100e172434287c30d02437408180e68053005c03f80b10cc203d48f1807a804327ec212834d145d007e0048035002e00a400f8caf00422bd44d38a29151201cc044879f102210141eb8bdc8043005c00f8caf001200d4240802d004200dc3cf881100de101201bc035002e01742339135150500860168481002e007c6578009006a00843548037007a101440987a100bb020c01a8510807b0f1405b85b0806f005c6578009006a119c5418a73226a1e7c4088405078a02dc2b4402180120e7c010402d89021dd400b801f195e00840048933133e)) (q (ReplayFast.packedGroup 5 0xe543b886a90522116400980a9241e005c019801d00c22aac0608028804f00141cf8771004d00a60868046804f099c1cf401793de2c8459d80990212087405a400f801e000c089400f82560b3403693190006001400791bb2599003e0198481000a00ac11d400d800a078a004c07900ee0172002c00300d6185c0049209001a001499b400d801218f413b80688013003c0138029001a378c0009031087e0022006c0170012003c0068029004e0004018843f08c240aa018c4611bb5005e0048029004e003c6bc843f000239ca006c0350052009c00680050c2e002422a82030ee200c400b4035804e0392018c309060a31541f483b30732035c0434029804e03940008617001a00a40138309060a00c40028375000a00a401892eb0b1d00c600282a916be1dc43318393023600d41f480d6804f00340188057005201a4029805501b21af40188067001a00149758b5f03ce26440528bcb0ee2198c0138537053e03b4220864101c24522018c057001a00c435e80f101b2020414b8663059d00c631d8383001b00149758b5f07fa1dd424086390c6e003430b8309060a018c018803700d2036407880550102142a01bc30506120aa402d8593006a1dfc1099321057500d608d83b307fd00c630b839309ee164c27c80eb17a60ecc160400d806e1dd401e80090902185c00682d901d200c401c820116fa0334500821d046a02d43cf844510222e3c01a84048073163405e4031800a120401b8617001a0b6407480630eea00f400483fd0c5e003c01c80730162032c068827b043e1d8c018840d015e203c409880b0be617dc02c87af106e1fb45038471062e10fc22381c50f121f2201cc6ff000a120401b8617001a0b640748775007a00241fe862f001e088c01d804100724524206843f267101060748040807727d403a803a806f1dd401e8009090200dc30b800d05b22ca404889ed01c6010603a9148806f1dd401e80090902185c00682d9165202444f68b3301c608d401f80370f3e019459888110909003600286170eea0ff497585370016003406c841905521354266832d0b26027c3bf83368017002c00985008063087c1c980ad01320594018806500fa13e41008e6b016d00ee8a4871716fa00dc5bd40398ec62802014c00500fe198c014402fa73e0a9c28f401b807e0e0c28e803a801f185c002801b001e002404e859d0072031c024804101f20a2401783052106056c1fe8570805f00bc03f808b00ca056c1fe82011ab202ca020c0050012006c007809d0b3a00e40638049263a185c154806b0082011486d830303fe4952022c0050b3a4bac03f81050cc60ff40d693108083) (q (ReplayFast.packedGroup 4 0x1154005858d003a008c2be4013a232443c001800523164bac14a88a705b20004003805f0e8e1dd400b8383005e002c053819900a21362004c08508c2054a003c005231600440018305000e006c01483fd0c6e0024009858d221e164c11b81de8013009c002839b0012007a009c3fd0c6e18e45af800f0006039c27b91650b1a13e46cd841709a2010a004c01100520ff424087750036001c0018027001e00141cd801301b600846cd8025004617e40044013800600144dc80df02e2004c00a8080805300440138005070600ac014401b80222d7c975801a800f00445af92eb004e001401680070af600a2013c00f0006004400292eb16be0b94016801b8af6005e007800101f5003e0088031002e00340018617001e00141848026802f00c400b800d00361204002803508ea008c1e286bb24b9006e00b84810066133400d40358c2e00c424640338062185c0068df7002e12041e280330c76478c2b84033800a005c2408031004611d492e800d0d7500c600b863b0066483400b8481000a00a6050839c802f005c006800f000a009c095861700e1009e0a7804c802f00cc5af8029007e0014095861700060c1402f800f0886009c317863d01aa005c098811500c22a84555822301d205242384029800a04ac30b8003060a017c0078443073e) (ReplayFast.packedGroup 1 0x6800f000a001c02f918b00020044005800300322aa401187228007000c08b80090e55002e00980052316000c16c800723e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33187 : (runProg 6 (evenMask 217) (s33187,get4 s33187 0) p33187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h38 h76 h88 h90 h96 h98 h100 h102 h104 h108 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3579,Z7485,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R Z4951 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5643,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u56 56),Z6836,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z167,Z3793,(R Z7684 u28 28),Z167⟩,⟨Z974,Z5137,Z974,Z974⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6067,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z2997,(R Z6974 u28 28),Z2997,Z2997⟩⟩,⟨⟨Z374,Z4322,Z374,Z374⟩,⟨(R Z1123 u88 88),Z5291,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6354 u28 28) u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3182,(R Z7107 u28 28),Z3182,Z3182⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4809,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1377,Z5399,Z1377,Z1377⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6723,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,Z7226,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7514 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R (R Z4992 u76 76) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5782 u100 100),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z6881 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7732 u118 118),(R u65 Z225 65)⟩,⟨Z1012,Z5193,Z1012,Z1012⟩,⟨Z2113,Z6138,Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z7012,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4745 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1176 u88 88),(R Z5313 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2342,Z6446,Z2342,Z2342⟩,⟨Z3216,Z7141,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z648 79),(R Z4861 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,(R Z5427 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6745,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z7264,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z7562 u88 88) u118 118),Z88⟩,⟨Z885,Z5065,Z885,Z885⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),Z5955,(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),Z6900,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3885,(R Z7817 u118 118),(R u38 Z267 38)⟩,⟨Z1064,Z5216,Z1064,Z1064⟩,⟨(R u108 Z2163 108),Z6202,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7042,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z471,Z4769,Z471,Z471⟩,⟨Z1236,(R Z5335 u90 90),Z1236,Z1236⟩,⟨Z2360,(R Z6622 u118 118),Z2360,Z2360⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7174 u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z694,Z4892,Z694,Z694⟩,⟨Z1497,Z5490,Z1497,Z1497⟩,⟨(R u49 Z2550 49),(R Z6767 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7311 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z7620,(R u65 Z129 65)⟩,⟨Z940,Z5086,Z940,Z940⟩,⟨(R u38 Z1934 38),Z6015,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2955 113),Z6931,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4189,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1086,(R Z5248 u100 100),Z1086,Z1086⟩,⟨(R Z2210 u44 44),Z6270,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3126 63),(R (R Z7083 u28 28) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4789 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1298,Z5358,Z1298,Z1298⟩,⟨Z2386,(R Z6702 u118 118),Z2386,Z2386⟩,⟨(R u63 Z3267 63),(R Z7204 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z720,(R Z4930 u76 76),Z720,Z720⟩,⟨Z1517,(R (R Z5550 u90 90) u100 100),Z1517,Z1517⟩,⟨(R u113 Z2622 113),(R Z6803 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,(R Z7397 u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7497 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R Z4956 u76 76) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z5689,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u120 Z2684 120),Z6852,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3800,Z7704,(R (R Z189 u76 76) u100 100)⟩,⟨Z982,(R Z5153 u100 100),Z982,Z982⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6090,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z3008,(R Z6981 u28 28),Z3008,Z3008⟩⟩,⟨⟨(R Z378 u40 40),(R Z4414 u90 90),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5296,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2300,(R Z6378 u88 88),Z2300,Z2300⟩,⟨Z3195,(R Z7114 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z619 15),(R Z4814 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1388,Z5407,Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R Z6729 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,(R Z7235 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7521 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R (R Z5017 u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1785,Z5823,Z1785,Z1785⟩,⟨(R u38 Z2770 38),Z6885,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,Z7793,(R u65 Z233 65)⟩,⟨(R Z1019 u88 88),(R Z5198 u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2133 u97 97),Z6155,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3051 127),Z7024,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4751,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1181,Z5319,Z1181,Z1181⟩,⟨Z2347,Z6579,Z2347,Z2347⟩,⟨Z3226,Z7149,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z659 79),(R Z4866 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1470 u31 31),(R Z5444 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2531 113),Z6749,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,(R Z7270 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R (R Z7566 u88 88) u118 118),(R u1 Z92 1)⟩,⟨Z889,Z5069,Z889,Z889⟩,⟨(R u38 Z1875 38),Z5962,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6904,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z281,Z3987,(R Z7840 u118 118),Z281⟩,⟨Z1074,Z5221,Z1074,Z1074⟩,⟨(R u98 Z2167 98),Z6219,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3106,Z7049,Z3106,Z3106⟩⟩,⟨⟨Z478,(R Z4774 u100 100),Z478,Z478⟩,⟨Z1273,Z5340,Z1273,Z1273⟩,⟨Z2364,Z6627,Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7184,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z702,Z4899,Z702,Z702⟩,⟨(R u32 Z1502 32),Z5505,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6777 u118 118),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3463,(R Z7340 u28 28),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3759,Z7631,Z146⟩,⟨Z950,Z5094,Z950,Z950⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6023 u118 118),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2965,Z6943,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),Z4254,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1090,Z5256,Z1090,Z1090⟩,⟨(R u108 Z2219 108),(R Z6286 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3140 63),(R Z7091 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4794,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1308,(R Z5375 u100 100),Z1308,Z1308⟩,⟨(R Z2395 u102 102),Z6708,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7211 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4935 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1534,(R Z5568 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2633 113),Z6812,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7408 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R (R Z7503 u28 28) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R Z4961 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5767 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6861 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3830,Z7719,(R (R Z193 u76 76) u100 100)⟩,⟨Z998,Z5171,Z998,Z998⟩,⟨Z2090,Z6099,Z2090,Z2090⟩,⟨(R Z3017 u90 90),(R Z6990 u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4575 u100 100),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1142,Z5301,Z1142,Z1142⟩,⟨Z2317,(R Z6398 u88 88),Z2317,Z2317⟩,⟨Z3200,Z7119,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z630 15),(R Z4820 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1393,Z5413,Z1393,Z1393⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6733,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3352,Z7240,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R (R Z7537 u88 88) u118 118),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1791,Z5843,Z1791,Z1791⟩,⟨(R u63 Z2820 63),(R Z6889 u28 28),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z244,Z3876,Z7805,Z244⟩,⟨Z1046,Z5203,Z1046,Z1046⟩,⟨Z2142,(R Z6163 u118 118),Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7032 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1187 32),Z5325,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2352,(R Z6594 u118 118),Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R Z7161 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z676,Z4882,Z676,Z676⟩,⟨Z1480,(R Z5466 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2538 113),Z6753,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7287,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z113,Z3721,Z7599,Z113⟩,⟨(R Z912 u90 90),(R Z5074 u90 90),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1911,Z5970,Z1911,Z1911⟩,⟨(R u49 Z2921 49),Z6909,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z290,Z4018,(R Z7851 u118 118),Z290⟩,⟨Z1078,(R Z5228 u90 90),Z1078,Z1078⟩,⟨(R u108 Z2175 108),(R Z6227 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3113 108),Z7065,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z485,Z4779,Z485,Z485⟩,⟨(R Z1285 u90 90),Z5346,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2368 38),Z6663,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z7188 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z711,(R Z4905 u76 76),Z711,Z711⟩,⟨Z1507,(R (R Z5522 u90 90) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2595 49),(R Z6791 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,Z7373,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z156,Z3763,(R Z7642 u28 28),Z156⟩,⟨Z964,(R Z5103 u90 90),Z964,Z964⟩,⟨(R Z2001 u40 40),Z6030,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2981,(R Z6948 u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),Z4282,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1094,(R Z5271 u100 100),Z1094,Z1094⟩,⟨Z2241,Z6314,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7095 u28 28),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4799 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5380 u100 100),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2400 u102 102),Z6713,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7215 u28 28),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4939 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5575 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2647,(R Z6821 u28 28),Z2647,Z2647⟩,⟨Z3547,(R (R Z7432 u28 28) u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R (R Z7509 u28 28) u88 88),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z5773 u100 100),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2738 113),Z6873,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3849,(R Z7728 u118 118),(R u1 Z207 1)⟩,⟨Z1005,Z5179,Z1005,Z1005⟩,⟨Z2108,(R Z6114 u88 88),Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7006,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4736 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1155 u31 31),Z5306,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2327,Z6426,Z2327,Z2327⟩,⟨Z3209,Z7125,Z3209,Z3209⟩⟩,⟨⟨Z643,(R Z4839 u100 100),Z643,Z643⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5419 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6737,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,Z7247,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3688,(R Z7553 u88 88),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5058,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5864,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6895,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u38 Z260 38),Z3881,(R Z7813 u118 118),(R u38 Z260 38)⟩,⟨Z1053,(R Z5208 u90 90),Z1053,Z1053⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z6178 u88 88),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3073,(R Z7036 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z452 65),Z4764,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1196 32),(R (R Z5330 u90 90) u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u38 Z2356 38),Z6607,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3237 63),(R Z7170 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4887,Z689,Z689⟩,⟨Z1491,(R Z5471 u100 100),Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6761,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,Z7291,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7608,(R u65 Z118 65)⟩,⟨Z917,Z5080,Z917,Z917⟩,⟨(R (R Z1920 u97 97) u102 102),Z5998,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u113 Z2943 113),(R Z6915 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4126,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1082,(R Z5233 u90 90),Z1082,Z1082⟩,⟨(R u98 Z2179 98),Z6242,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u108 Z3117 108),Z7071,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4784,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1294,Z5351,Z1294,Z1294⟩,⟨Z2378,Z6690,Z2378,Z2378⟩,⟨(R u127 Z3261 127),Z7199,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z716,(R Z4921 u76 76),Z716,Z716⟩,⟨(R u32 Z1513 32),(R (R Z5544 u90 90) u100 100),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2606 49),(R Z6795 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3496,(R Z7393 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3769,(R Z7666 u28 28),Z161⟩,⟨Z969,(R Z5113 u90 90),Z969,Z969⟩,⟨(R u104 Z2007 104),Z6042,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2989,(R Z6956 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4305,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1107,(R Z5276 u100 100),Z1107,Z1107⟩,⟨(R u108 Z2280 108),(R Z6342 u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3165 127),Z7103,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z567,Z4805,Z567,Z567⟩,⟨Z1370,Z5393,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z7221,Z3318,Z3318⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4946 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1551 u90 90),(R Z5582 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2667,(R (R Z6827 u28 28) u118 118),Z2667,Z2667⟩,⟨Z3566,Z7467,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7486 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z4952 u76 76) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 Z1621 32),Z5649,(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R Z2673 u56 56),(R Z6837 u118 118),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z173,Z3794,(R Z7686 u28 28),Z173⟩,⟨Z976,(R Z5149 u100 100),Z976,Z976⟩,⟨(R u104 Z2065 104),Z6070,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3002,(R Z6978 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R Z375 u40 40),Z4354,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5292,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6358 u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3183,(R Z7109 u28 28),Z3183,Z3183⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4811,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨Z2454,Z6725,Z2454,Z2454⟩,⟨Z3324,(R Z7227 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R Z7518 u88 88),(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R Z5013 u76 76) u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1770,(R Z5784 u100 100),Z1770,Z1770⟩,⟨(R Z2750 u118 118),Z6882,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,Z7775,(R u65 Z226 65)⟩,⟨Z1016,(R Z5194 u90 90),Z1016,Z1016⟩,⟨Z2115,Z6139,Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z7013,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4747 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1177 u88 88),Z5314,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2343,Z6531,Z2343,Z2343⟩,⟨Z3219,(R Z7143 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),(R Z4862 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1454,(R Z5429 u90 90),Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6746 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7266,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,(R Z7563 u88 88),(R u1 Z89 1)⟩,⟨Z886,Z5066,Z886,Z886⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6901,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z268,Z3886,Z7837,Z268⟩,⟨Z1070,Z5217,Z1070,Z1070⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6203,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7044,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z472,(R Z4770 u90 90),Z472,Z472⟩,⟨Z1254,(R Z5336 u90 90),Z1254,Z1254⟩,⟨Z2361,(R Z6623 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R Z7176 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4893,Z695,Z695⟩,⟨Z1499,Z5495,Z1499,Z1499⟩,⟨(R u113 Z2569 113),Z6768,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z7317 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,Z7627,(R u65 Z130 65)⟩,⟨Z941,Z5087,Z941,Z941⟩,⟨(R u38 Z1944 38),Z6016,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2956 113),(R Z6932 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4190,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1087,Z5252,Z1087,Z1087⟩,⟨(R Z2212 u44 44),Z6271,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7084 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4791,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1305,Z5359,Z1305,Z1305⟩,⟨Z2387,(R Z6703 u118 118),Z2387,Z2387⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7206 u88 88),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z721,(R Z4931 u76 76),Z721,Z721⟩,⟨Z1518,(R Z5562 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2623 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R Z7399 u28 28) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7498 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4958 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5761 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u120 Z2686 120),(R Z6854 u118 118),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R Z190 u100 100),Z3813,Z7706,(R Z190 u100 100)⟩,⟨Z983,(R Z5155 u100 100),Z983,Z983⟩,⟨Z2083,Z6091,Z2083,Z2083⟩,⟨(R Z3014 u90 90),Z6986,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4415 u90 90),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1129,Z5297,Z1129,Z1129⟩,⟨Z2312,(R Z6386 u88 88),Z2312,Z2312⟩,⟨Z3196,(R Z7115 u28 28),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4816 u90 90) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1389,Z5408,Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),Z6730,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3342,(R (R Z7236 u28 28) u118 118),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z7531 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R (R Z5019 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1787,Z5827,Z1787,Z1787⟩,⟨(R u38 Z2773 38),Z6886,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R Z7794 u118 118),(R u65 Z237 65)⟩,⟨(R Z1021 u88 88),Z5200,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2134 u97 97),Z6158,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3056 127),(R Z7025 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4752,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,Z5320,Z1183,Z1183⟩,⟨Z2348,Z6586,Z2348,Z2348⟩,⟨(R Z3227 u118 118),(R Z7150 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4867 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1471 u31 31),Z5450,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2533 113),(R Z6750 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,Z7271,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7574 u28 28),(R u1 Z100 1)⟩,⟨Z902,Z5071,Z902,Z902⟩,⟨(R u38 Z1879 38),Z5963,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u120 (R (R Z2907 u88 88) u118 118) 120),(R Z6905 u28 28),(R u120 (R (R Z2907 u88 88) u118 118) 120),(R u120 (R (R Z2907 u88 88) u118 118) 120)⟩⟩,⟨⟨Z284,Z3990,(R Z7842 u118 118),Z284⟩,⟨Z1075,(R Z5223 u90 90),Z1075,Z1075⟩,⟨Z2172,Z6222,Z2172,Z2172⟩,⟨(R u108 Z3107 108),Z7050,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z482,Z4776,Z482,Z482⟩,⟨Z1274,(R Z5342 u100 100),Z1274,Z1274⟩,⟨(R u38 Z2365 38),Z6628,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3252 127),Z7185,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,Z4900,Z705,Z705⟩,⟨(R u32 Z1503 32),Z5508,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2576 113),Z6778,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,Z7349,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z148,Z3760,(R Z7632 u118 118),Z148⟩,⟨Z951,Z5098,Z951,Z951⟩,⟨(R (R u38 (R Z1950 u34 34) 38) u40 40),Z6026,(R (R u38 (R Z1950 u34 34) 38) u40 40),(R (R u38 (R Z1950 u34 34) 38) u40 40)⟩,⟨Z2966,(R Z6944 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),(R Z4258 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1091,Z5257,Z1091,Z1091⟩,⟨(R u108 Z2223 108),Z6290,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),(R Z7092 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4795,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1311 u28 28),(R Z5376 u100 100),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2396 u102 102),(R Z6710 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7212 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4936 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1535,(R Z5570 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2634 113),Z6814,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R (R Z7409 u88 88) u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R (R Z7504 u28 28) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z4962 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5769 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6862,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3842,Z7720,(R u1 Z200 1)⟩,⟨Z999,Z5173,Z999,Z999⟩,⟨Z2104,Z6102,Z2104,Z2104⟩,⟨Z3018,Z6991,Z3018,Z3018⟩⟩,⟨⟨Z390,(R Z4733 u76 76),Z390,Z390⟩,⟨(R Z1150 u31 31),Z5302,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2319,(R Z6399 u88 88),Z2319,Z2319⟩,⟨Z3201,Z7120,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z631 15),(R Z4822 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1429,Z5414,Z1429,Z1429⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6734 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3683,(R Z7540 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5043 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5846,Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z6890,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3878,(R Z7806 u118 118),Z247⟩,⟨Z1048,Z5204,Z1048,Z1048⟩,⟨Z2143,Z6166,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7033,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4758 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1190 32),Z5326,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u38 Z2353 38),(R Z6595 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3233 63),Z7167,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z677,Z4883,Z677,Z677⟩,⟨Z1481,(R Z5467 u100 100),Z1481,Z1481⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6755,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3439,(R Z7288 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7601,(R u65 Z115 65)⟩,⟨Z913,Z5075,Z913,Z913⟩,⟨Z1912,(R Z5974 u88 88),Z1912,Z1912⟩,⟨(R u49 Z2926 49),Z6911,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4046,(R Z7852 u118 118),(R Z295 u102 102)⟩,⟨Z1079,(R Z5229 u90 90),Z1079,Z1079⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6230,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R u108 Z3114 108),(R Z7066 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z492,Z4780,Z492,Z492⟩,⟨(R Z1286 u90 90),Z5347,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2371,(R Z6667 u118 118),Z2371,Z2371⟩,⟨(R u127 Z3257 127),(R Z7190 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z712,(R Z4906 u76 76),Z712,Z712⟩,⟨Z1510,(R Z5530 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2596 49),Z6792,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,Z7376,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3764,(R Z7656 u28 28),Z158⟩,⟨Z965,(R (R Z5105 u90 90) u100 100),Z965,Z965⟩,⟨(R Z2002 u40 40),Z6031,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2984,(R Z6950 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),Z4286,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1095,(R Z5272 u100 100),Z1095,Z1095⟩,⟨(R u108 Z2269 108),Z6318,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3162 127),Z7096,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4800,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5381 u100 100),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6714,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7216,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4942 u76 76) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5577 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2655,(R Z6823 u28 28),Z2655,Z2655⟩,⟨Z3553,(R Z7442 u118 118),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R (R (R Z7510 u28 28) u88 88) u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R (R Z4975 u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z5775 u100 100),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2739 113),Z6878,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,Z7729,(R u1 Z212 1)⟩,⟨Z1006,Z5183,Z1006,Z1006⟩,⟨Z2109,Z6118,Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z7007 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4737 u76 76) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2328,Z6434,Z2328,Z2328⟩,⟨Z3210,(R Z7126 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),Z4843,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5421 u90 90) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),Z6739,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3393,Z7257,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R Z7554 u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5059 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5865,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6897,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z261,Z3882,Z7814,Z261⟩,⟨Z1057,Z5210,Z1057,Z1057⟩,⟨(R (R Z2158 u34 34) u44 44),Z6182,(R (R Z2158 u34 34) u44 44),(R (R Z2158 u34 34) u44 44)⟩,⟨Z3082,(R Z7039 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z455,Z4766,Z455,Z455⟩,⟨(R u32 Z1199 32),(R Z5332 u90 90),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u38 Z2357 38),Z6615,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3238 63),Z7171,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,Z4888,Z690,Z690⟩,⟨Z1494,(R Z5472 u100 100),Z1494,Z1494⟩,⟨(R u49 Z2545 49),(R Z6762 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z7292 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7609,(R u65 Z126 65)⟩,⟨Z922,Z5081,Z922,Z922⟩,⟨(R (R Z1922 u97 97) u102 102),Z5999,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u113 Z2946 113),Z6916,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4129,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1083,(R Z5234 u90 90),Z1083,Z1083⟩,⟨(R u98 Z2180 98),(R Z6246 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3119,Z7079,Z3119,Z3119⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4785 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1295,(R Z5353 u100 100),Z1295,Z1295⟩,⟨Z2380,Z6691,Z2380,Z2380⟩,⟨(R u127 Z3263 127),(R Z7200 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,(R Z4922 u76 76),Z717,Z717⟩,⟨(R u32 Z1514 32),(R (R Z5546 u90 90) u100 100),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2607 49),(R Z6798 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3498,Z7394,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z162,Z3771,(R Z7674 u28 28),Z162⟩,⟨Z970,(R Z5114 u90 90),Z970,Z970⟩,⟨(R u104 Z2009 104),(R Z6046 u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2990,(R (R Z6957 u88 88) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z349,Z4306,Z349,Z349⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6346,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3166 127),Z7104,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z576,Z4806,Z576,Z576⟩,⟨Z1371,Z5395,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6719 u28 28),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R Z4947 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5583 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2669 u56 56),(R Z6828 u28 28),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3572,(R Z7477 u118 118),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7487,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R Z4953 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z5668 u100 100),(R u32 (R (R Z1627 u28 28) u31 31) 32),(R u32 (R (R Z1627 u28 28) u31 31) 32)⟩,⟨(R u120 Z2678 120),Z6838,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z179,Z3797,(R (R Z7687 u28 28) u118 118),Z179⟩,⟨Z977,(R Z5150 u100 100),Z977,Z977⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6072,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z3003,(R Z6979 u28 28),Z3003,Z3003⟩⟩,⟨⟨(R Z376 u40 40),(R Z4393 u90 90),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5293,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6366 u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3188,(R Z7110 u28 28),Z3188,Z3188⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4812,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1382,Z5402,Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),Z6727,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3325,(R Z7230 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R Z7519 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R (R Z5014 u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1771,(R Z5785 u100 100),Z1771,Z1771⟩,⟨(R u38 Z2761 38),(R Z6883 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,Z7784,(R u65 Z227 65)⟩,⟨(R Z1017 u88 88),Z5195,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2121,Z6140,Z2121,Z2121⟩,⟨(R u127 Z3049 127),Z7015,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4749 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1179 u88 88),Z5315,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2344,Z6570,Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z7144,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4863 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1468 u31 31),(R Z5430 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2529 113),Z6747,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7268,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,(R (R Z7564 u88 88) u118 118),(R u1 Z90 1)⟩,⟨Z887,Z5067,Z887,Z887⟩,⟨(R u38 Z1873 38),Z5959,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2852 127),Z6902,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3985,(R Z7838 u118 118),Z275⟩,⟨Z1071,Z5218,Z1071,Z1071⟩,⟨(R u108 Z2165 108),Z6211,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3100 108),Z7045,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z473,Z4771,Z473,Z473⟩,⟨Z1259,(R Z5338 u90 90),Z1259,Z1259⟩,⟨(R u38 Z2362 38),(R Z6624 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),Z7177,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4894,Z696,Z696⟩,⟨Z1500,Z5499,Z1500,Z1500⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6775,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3460,Z7331,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7628 u118 118),Z139⟩,⟨Z948,(R Z5088 u90 90),Z948,Z948⟩,⟨(R (R u38 (R Z1945 u34 34) 38) u40 40),Z6018,(R (R u38 (R Z1945 u34 34) 38) u40 40),(R (R u38 (R Z1945 u34 34) 38) u40 40)⟩,⟨(R u113 Z2958 113),Z6935,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4191,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1088,Z5253,Z1088,Z1088⟩,⟨(R Z2214 u44 44),Z6278,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7086 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4792,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1306,Z5361,Z1306,Z1306⟩,⟨Z2390,Z6706,Z2390,Z2390⟩,⟨(R u63 Z3270 63),(R Z7207 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z722,(R Z4932 u76 76),Z722,Z722⟩,⟨Z1519,(R Z5564 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2624 113),(R Z6805 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R Z7400 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7500 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4959 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z5764 u100 100),(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u120 Z2691 120),Z6857,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3814,Z7708,(R (R Z191 u76 76) u100 100)⟩,⟨Z986,(R Z5156 u100 100),Z986,Z986⟩,⟨Z2084,(R Z6095 u118 118),Z2084,Z2084⟩,⟨(R Z3015 u90 90),Z6988,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z380,(R Z4561 u100 100),Z380,Z380⟩,⟨Z1130,Z5298,Z1130,Z1130⟩,⟨Z2313,(R Z6390 u88 88),Z2313,Z2313⟩,⟨Z3197,(R (R Z7116 u28 28) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),(R Z4818 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1390,Z5410,Z1390,Z1390⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6731,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3345,(R Z7237 u28 28),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R Z7533 u88 88),(R u65 Z62 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5020 u76 76) u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1788,Z5834,Z1788,Z1788⟩,⟨(R Z2775 u56 56),(R Z6887 u88 88),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R Z7796 u118 118),(R u65 Z238 65)⟩,⟨(R Z1022 u88 88),Z5201,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2135 u97 97),Z6159,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3057 127),Z7026,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4753,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1184 32),Z5321,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u38 Z2350 38),Z6587,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3228 u118 118),Z7151,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z669,Z4876,Z669,Z669⟩,⟨Z1478,Z5452,Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6751,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,Z7279,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,Z7587,(R u1 Z101 1)⟩,⟨Z903,Z5072,Z903,Z903⟩,⟨(R u38 Z1880 38),Z5964,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2912,Z6906,Z2912,Z2912⟩⟩,⟨⟨Z285,(R Z3994 u90 90),(R Z7849 u118 118),Z285⟩,⟨Z1076,(R (R Z5225 u90 90) u100 100),Z1076,Z1076⟩,⟨(R u108 (R u98 Z2173 98) 108),Z6223,(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨(R u108 Z3111 108),(R Z7051 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z483,Z4777,Z483,Z483⟩,⟨(R Z1282 u90 90),Z5344,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2366 38),Z6659,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3253 127),(R Z7186 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,Z4903,Z706,Z706⟩,⟨(R u32 Z1504 32),(R Z5517 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z6779 u88 88),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨Z3467,Z7350,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z149,Z3761,(R Z7639 u28 28),Z149⟩,⟨Z960,Z5100,Z960,Z960⟩,⟨Z1977,Z6027,Z1977,Z1977⟩,⟨Z2977,Z6945,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),Z4262,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1092,(R Z5269 u100 100),Z1092,Z1092⟩,⟨(R u108 Z2224 108),(R Z6294 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4797,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1314 u28 28),(R Z5377 u100 100),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2398 u102 102),(R Z6711 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7213 u88 88) u118 118),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4937 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1536,(R Z5571 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z6817,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7419,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7506 u28 28) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R Z4964 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u98 Z1758 98),(R Z5770 u100 100),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u49 Z2707 49),Z6870,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R Z7721 u118 118),(R u1 Z201 1)⟩,⟨Z1000,Z5174,Z1000,Z1000⟩,⟨Z2105,Z6106,Z2105,Z2105⟩,⟨(R u63 Z3019 63),Z7001,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4734 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1153 u31 31),Z5303,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2321,Z6414,Z2321,Z2321⟩,⟨Z3202,Z7122,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z633 15),(R Z4824 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5417,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6735,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,Z7245,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7542 u88 88),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5853,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u63 Z2826 63),Z6892,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3879,Z7807,(R u38 Z251 38)⟩,⟨Z1051,Z5206,Z1051,Z1051⟩,⟨Z2146,Z6170,Z2146,Z2146⟩,⟨Z3068,(R Z7034 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4760,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1193 32),(R Z5327 u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2354,Z6598,Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R Z7168 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z682,Z4884,Z682,Z682⟩,⟨Z1482,(R Z5468 u100 100),Z1482,Z1482⟩,⟨Z2541,Z6756,Z2541,Z2541⟩,⟨Z3445,Z7289,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7604,(R u65 Z116 65)⟩,⟨(R Z914 u90 90),Z5076,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5978,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2932 49),Z6913,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4058 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1080,(R Z5230 u90 90),Z1080,Z1080⟩,⟨(R u108 (R u98 Z2177 98) 108),Z6231,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨Z3115,(R Z7068 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z503,Z4782,Z503,Z503⟩,⟨Z1287,Z5348,Z1287,Z1287⟩,⟨Z2375,Z6670,Z2375,Z2375⟩,⟨(R u127 Z3259 127),Z7191,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z713,(R (R Z4911 u76 76) u100 100),Z713,Z713⟩,⟨(R u32 Z1511 32),(R Z5531 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2597 49),(R Z6793 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R Z7386 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3765,(R Z7659 u28 28),Z159⟩,⟨Z966,(R Z5107 u90 90),Z966,Z966⟩,⟨(R u104 Z2004 104),Z6034,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2986,(R Z6953 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4290,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1096,(R Z5273 u100 100),Z1096,Z1096⟩,⟨(R u108 Z2271 108),Z6334,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3163 127),Z7098,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4801,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5390,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6715,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7218,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4944 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5579 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2656,(R Z6825 u28 28),Z2656,Z2656⟩,⟨Z3555,(R Z7459 u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3647,(R (R Z7511 u28 28) u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z763 15),(R (R Z4977 u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5779 u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2743 113),(R Z6879 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R Z7730 u118 118),(R u1 Z213 1)⟩,⟨Z1010,Z5186,Z1010,Z1010⟩,⟨Z2110,Z6134,Z2110,Z2110⟩,⟨(R u63 Z3031 63),Z7008,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z406,(R (R Z4741 u76 76) u100 100),Z406,Z406⟩,⟨Z1168,Z5309,Z1168,Z1168⟩,⟨Z2329,Z6438,Z2329,Z2329⟩,⟨Z3213,Z7127,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),Z4845,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5424 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2524 49),Z6740,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,Z7261,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3699,(R (R Z7555 u88 88) u118 118),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5061,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1817 u97 97),(R Z5899 u88 88),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6898,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3883,(R Z7815 u118 118),(R u38 Z262 38)⟩,⟨Z1058,(R Z5212 u100 100),Z1058,Z1058⟩,⟨(R (R Z2160 u34 34) u44 44),Z6198,(R (R Z2160 u34 34) u44 44),(R (R Z2160 u34 34) u44 44)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7040,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z459,Z4767,Z459,Z459⟩,⟨(R Z1205 u56 56),(R Z5333 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2358,Z6618,Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R Z7172 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z4889,Z691,Z691⟩,⟨Z1495,Z5484,Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6763,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R (R Z7308 u28 28) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7611,(R u65 Z127 65)⟩,⟨Z927,Z5082,Z927,Z927⟩,⟨(R u38 Z1932 38),Z6007,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2947 113),Z6928,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,⟨Z1084,(R Z5237 u100 100),Z1084,Z1084⟩,⟨(R u98 Z2182 98),Z6250,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3124,(R Z7080 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4786,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1296,Z5355,Z1296,Z1296⟩,⟨Z2381,(R Z6695 u118 118),Z2381,Z2381⟩,⟨Z3264,(R Z7202 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z718,(R (R Z4923 u76 76) u90 90),Z718,Z718⟩,⟨(R u32 Z1515 32),(R (R Z5547 u90 90) u100 100),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2610 49),(R Z6800 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7395 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z164,Z3773,(R Z7682 u28 28),Z164⟩,⟨Z971,Z5123,Z971,Z971⟩,⟨(R u104 Z2010 104),Z6050,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,(R Z6958 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z353,Z4307,Z353,Z353⟩,⟨Z1110,Z5288,Z1110,Z1110⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6347,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3175,(R Z7105 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z586 u28 28),Z4807,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1375,Z5396,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6720,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4948 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5586 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u56 56),Z6831,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3575,Z7483,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7488 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4954 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z5671 u100 100),(R u32 (R (R Z1628 u28 28) u31 31) 32),(R u32 (R (R Z1628 u28 28) u31 31) 32)⟩,⟨(R u120 Z2680 120),Z6848,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3799,Z7701,(R Z188 u76 76)⟩,⟨Z980,(R Z5152 u100 100),Z980,Z980⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6079,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3005,(R (R Z6980 u28 28) u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z377 u40 40),(R Z4413 u90 90),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5294,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2295,(R Z6370 u88 88),Z2295,Z2295⟩,⟨Z3194,(R Z7112 u28 28),Z3194,Z3194⟩⟩,⟨⟨Z618,(R Z4813 u90 90),Z618,Z618⟩,⟨Z1387,Z5404,Z1387,Z1387⟩,⟨(R Z2477 u44 44),Z6728,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3327,(R Z7234 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R (R Z7520 u88 88) u118 118),(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z5016 u76 76) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1772,(R Z5788 u100 100),Z1772,Z1772⟩,⟨Z2762,Z6884,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),Z3866,Z7791,(R u65 Z232 65)⟩,⟨(R Z1018 u88 88),Z5196,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2131 u97 97),Z6147,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3050 127),Z7023,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4750 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1180 u88 88),(R Z5317 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2345,Z6571,Z2345,Z2345⟩,⟨(R Z3225 u118 118),Z7148,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4864 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1469 u31 31),Z5439,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2530 113),Z6748,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7269,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7565 u88 88),(R u1 Z91 1)⟩,⟨Z888,Z5068,Z888,Z888⟩,⟨(R u38 Z1874 38),Z5960,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6903 u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z276,Z3986,Z7839,Z276⟩,⟨Z1072,Z5220,Z1072,Z1072⟩,⟨(R u108 Z2166 108),Z6218,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3105 108),Z7047,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z475,Z4772,Z475,Z475⟩,⟨Z1260,(R Z5339 u90 90),Z1260,Z1260⟩,⟨(R u38 Z2363 38),Z6626,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),Z7180,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4897,Z697,Z697⟩,⟨(R u32 Z1501 32),Z5504,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u113 Z2571 113),Z6776,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3462,(R Z7332 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7629,Z141⟩,⟨Z949,(R Z5092 u100 100),Z949,Z949⟩,⟨(R (R u38 (R Z1946 u34 34) 38) u40 40),(R Z6022 u118 118),(R (R u38 (R Z1946 u34 34) 38) u40 40),(R (R u38 (R Z1946 u34 34) 38) u40 40)⟩,⟨Z2961,Z6937,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z317 15),Z4238,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1089,Z5254,Z1089,Z1089⟩,⟨(R u108 Z2217 108),Z6282,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3137 63),(R Z7087 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4793,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1307,Z5362,Z1307,Z1307⟩,⟨Z2393,Z6707,Z2393,Z2393⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7209 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z723,(R Z4933 u76 76),Z723,Z723⟩,⟨Z1520,(R Z5565 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2632 113),Z6810,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7402 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R (R Z7501 u28 28) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z4960 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5766 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),Z6859,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3823,Z7711,(R (R Z192 u76 76) u100 100)⟩,⟨Z989,Z5168,Z989,Z989⟩,⟨Z2089,(R Z6096 u118 118),Z2089,Z2089⟩,⟨(R Z3016 u90 90),Z6989,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4573 u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1141,Z5299,Z1141,Z1141⟩,⟨Z2316,(R (R Z6394 u88 88) u118 118),Z2316,Z2316⟩,⟨Z3199,(R Z7117 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z622 15),(R Z4819 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1392,Z5411,Z1392,Z1392⟩,⟨(R u104 Z2495 104),Z6732,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3351,Z7239,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z7535 u88 88),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z5839,Z1789,Z1789⟩,⟨Z2806,Z6888,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3875,Z7804,(R u65 Z239 65)⟩,⟨Z1023,Z5202,Z1023,Z1023⟩,⟨Z2136,Z6160,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z7031,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4754 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1185,Z5323,Z1185,Z1185⟩,⟨Z2351,Z6590,Z2351,Z2351⟩,⟨(R Z3229 u118 118),Z7159,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z671,Z4877,Z671,Z671⟩,⟨Z1479,(R Z5465 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2536 113),(R Z6752 u28 28),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z7281 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z7597,(R u1 Z104 1)⟩,⟨(R Z911 u90 90),Z5073,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1897,Z5966,Z1897,Z1897⟩,⟨(R u49 Z2920 49),Z6908,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z287,(R Z4009 u100 100),Z7850,Z287⟩,⟨Z1077,(R Z5227 u90 90),Z1077,Z1077⟩,⟨(R u108 Z2174 108),(R Z6226 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3112,Z7052,Z3112,Z3112⟩⟩,⟨⟨Z484,Z4778,Z484,Z484⟩,⟨(R Z1283 u90 90),Z5345,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2367,Z6662,Z2367,Z2367⟩,⟨(R u127 Z3254 127),Z7187,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,(R Z4904 u76 76),Z707,Z707⟩,⟨Z1506,(R Z5519 u90 90),Z1506,Z1506⟩,⟨Z2594,Z6789,Z2594,Z2594⟩,⟨Z3488,Z7369,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3762,(R Z7640 u28 28),Z150⟩,⟨Z961,Z5101,Z961,Z961⟩,⟨(R Z1999 u40 40),Z6028,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2978,(R (R Z6947 u28 28) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),(R Z4274 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1093,(R Z5270 u100 100),Z1093,Z1093⟩,⟨(R u108 Z2225 108),Z6298,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3153 127),(R Z7094 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4798,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1341,(R Z5378 u100 100),Z1341,Z1341⟩,⟨(R Z2399 u102 102),(R Z6712 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3293 127),(R Z7214 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4938 u76 76) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1546,(R Z5573 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2636 113),(R Z6818 u28 28),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z7422,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7508 u28 28) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R Z4965 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z5772 u100 100),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R Z6872 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3848,Z7727,(R u1 Z206 1)⟩,⟨Z1004,Z5177,Z1004,Z1004⟩,⟨Z2107,Z6110,Z2107,Z2107⟩,⟨(R u63 Z3023 63),Z7005,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4735 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1154 u31 31),Z5305,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2326,Z6418,Z2326,Z2326⟩,⟨Z3203,Z7124,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),(R Z4825 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5418 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R Z6736 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z7246 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3686,(R Z7545 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5057,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5859,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6893,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3880,Z7812,(R u38 Z256 38)⟩,⟨Z1052,Z5207,Z1052,Z1052⟩,⟨Z2155,Z6174,Z2155,Z2155⟩,⟨Z3071,Z7035,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4761,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1194,(R Z5328 u90 90),Z1194,Z1194⟩,⟨Z2355,Z6599,Z2355,Z2355⟩,⟨(R u63 Z3235 63),Z7169,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,Z4885,Z688,Z688⟩,⟨Z1490,(R Z5469 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6760,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3446,(R Z7290 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7606,(R u65 Z117 65)⟩,⟨(R Z915 u90 90),(R Z5078 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1919 u97 97) u102 102),Z5994,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u113 Z2940 113),Z6914,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4122,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1081,(R Z5231 u90 90),Z1081,Z1081⟩,⟨(R u108 Z2178 108),(R Z6238 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3116 108),(R Z7070 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4783,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1293,Z5350,Z1293,Z1293⟩,⟨Z2377,Z6671,Z2377,Z2377⟩,⟨(R u127 Z3260 127),Z7193,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,(R Z4917 u76 76),Z714,Z714⟩,⟨(R u32 Z1512 32),(R (R Z5543 u90 90) u100 100),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2598 49),(R (R Z6794 u28 28) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,Z7392,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3767,(R Z7663 u28 28),Z160⟩,⟨Z967,(R Z5111 u90 90),Z967,Z967⟩,⟨(R u104 Z2006 104),Z6035,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2987,(R Z6955 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z344 79),Z4298,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1100,(R Z5275 u100 100),Z1100,Z1100⟩,⟨(R u108 Z2274 108),Z6338,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3164 127),Z7099,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4803 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1369,Z5391,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6716,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z7219,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z737 15),(R Z4945 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1550 u96 96),(R Z5580 u90 90),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2661,(R Z6826 u28 28),Z2661,Z2661⟩,⟨Z3560,Z7460,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,(R Z7513 u88 88),Z35⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4987 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5781 u100 100),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2744 113),Z6880,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,Z7731,(R u65 Z221 65)⟩,⟨Z1011,Z5189,Z1011,Z1011⟩,⟨Z2112,Z6135,Z2112,Z2112⟩,⟨(R u63 Z3035 63),Z7010,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4744 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1171,Z5312,Z1171,Z1171⟩,⟨Z2331,(R Z6442 u118 118),Z2331,Z2331⟩,⟨Z3215,Z7137,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4860 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5425 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6744,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R Z7263 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3701,(R Z7561 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z864,(R Z5063 u100 100),Z864,Z864⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R Z6899 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3884,Z7816,(R u38 Z263 38)⟩,⟨Z1063,Z5214,Z1063,Z1063⟩,⟨(R (R Z2162 u34 34) u44 44),Z6199,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7041 u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z463,Z4768,Z463,Z463⟩,⟨Z1235,(R Z5334 u90 90),Z1235,Z1235⟩,⟨(R u38 Z2359 38),Z6619,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3242 63),Z7173,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z692,Z4890,Z692,Z692⟩,⟨Z1496,Z5486,Z1496,Z1496⟩,⟨(R u49 Z2548 49),(R Z6765 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,(R Z7309 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7619,(R u65 Z128 65)⟩,⟨Z936,Z5084,Z936,Z936⟩,⟨(R u38 Z1933 38),Z6014,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2953 113),Z6929,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4131,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1085,Z5243,Z1085,Z1085⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨(R u63 Z3125 63),(R Z7082 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4787,Z512,Z512⟩,⟨Z1297,Z5356,Z1297,Z1297⟩,⟨Z2384,Z6699,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z7203 u28 28) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,(R (R Z4927 u76 76) u100 100),Z719,Z719⟩,⟨(R u32 Z1516 32),(R (R Z5549 u90 90) u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2621 113),(R Z6802 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7396,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z166,Z3774,(R (R Z7683 u28 28) u118 118),Z166⟩,⟨Z973,(R Z5128 u100 100),Z973,Z973⟩,⟨Z2029,Z6066,Z2029,Z2029⟩,⟨Z2994,Z6970,Z2994,Z2994⟩⟩,⟨⟨Z365,Z4310,Z365,Z365⟩,⟨Z1119,Z5290,Z1119,Z1119⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6350 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3177,Z7106,Z3177,Z3177⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4808,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1376,Z5398,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6722,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7225 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z744 79),(R Z4950 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5613 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2671,Z6835,Z2671,Z2671⟩,⟨Z3578,(R Z7484 u118 118),Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33187 ok33187)
