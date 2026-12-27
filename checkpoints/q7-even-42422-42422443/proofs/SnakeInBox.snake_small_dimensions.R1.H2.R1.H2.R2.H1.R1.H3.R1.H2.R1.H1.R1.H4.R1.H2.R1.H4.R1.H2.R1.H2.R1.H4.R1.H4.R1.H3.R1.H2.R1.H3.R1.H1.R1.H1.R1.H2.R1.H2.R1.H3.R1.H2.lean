import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s19566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702640708586242064) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 76974940848136) (lf 127005875364007) (lf 127005875364007)) (lf 7852433429) (lf 9298289549712696230074)) (node (node (lf 109960827576452) (lf 138548935098396) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987412501) (lf 93467883945996) (lf 64324987412501) (lf 64324987412501)) (lf 942183) (lf 3293449)) (node (node (lf 3422724115) (lf 138552156323916) (lf 3422724115) (lf 3422724115)) (node (lf 12550758555) (lf 115459727441956) (lf 12550758555) (lf 12550758555)) (lf 62129722712141) (lf 3391821)) (node (node (lf 10478164982626875768844) (lf 14966390792) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4899528713) (lf 134152767569976) (lf 4899528713) (lf 4899528713)) (lf 9224480056519836713138) (lf 927831143100301328))) (node (node (node (lf 1335443) (lf 11677319192) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 7305649318299359805448) (lf 59926403964965) (lf 59926403964965)) (lf 712729) (lf 17249050861)) (node (node (lf 15944059559941) (lf 12080021548) (lf 15944059559941) (lf 15944059559941)) (node (lf 16443154597) (lf 129751768203276) (lf 16443154597) (lf 16443154597)) (lf 7315726437) (lf 3490077)) (node (node (lf 46731190542357) (lf 105558753935404) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135012671697354908) (lf 9002902911963730853926) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 139104127639757) (lf 3539297)) (node (node (lf 1319067) (lf 1004418176631062564) (lf 1319067) (lf 1319067)) (node (lf 1053962173398221003) (lf 15838576744) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136905641205941) (lf 1134996726765027356))) (node (node (node (lf 11074183301) (lf 5637505048) (lf 11074183301) (lf 11074183301)) (node (lf 16174669969) (lf 7305739390291907379208) (lf 16174669969) (lf 16174669969)) (lf 9224371956933029675162) (lf 2056415)) (node (node (lf 918820095555379338) (lf 109963242962996) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653869361651925142) (lf 115458653700116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274535) (lf 3359023)) (node (node (lf 5838675991) (lf 927843783457488954) (lf 5838675991) (lf 5838675991)) (node (lf 1581241) (lf 8707755008982864412714) (lf 1581241) (lf 1581241)) (lf 7449927727) (lf 3285391)) (node (node (lf 270365) (lf 1004411580500721714) (lf 270365) (lf 270365)) (lf 14832738445) (lf 16577880279) (lf 98966985670700))) (node (node (node (lf 13355901063) (lf 1117002666804314136) (lf 13355901063) (lf 13355901063)) (node (lf 133602945179827) (lf 6789068428839538032652) (lf 133602945179827) (lf 133602945179827)) (lf 121510733389981) (lf 17249050865)) (node (node (lf 13892968591) (lf 113262583201856) (lf 13892968591) (lf 13892968591)) (node (lf 136901614297269) (lf 7305712384087305895972) (lf 136901614297269) (lf 136901614297269)) (lf 7449976939) (lf 3375425)) (node (node (lf 6107389979) (lf 9150548940839411433544) (lf 6107389979) (lf 6107389979)) (node (lf 47833655336967) (lf 9002920932959310135346) (lf 47833655336967) (lf 47833655336967)) (lf 1657395039200723048) (lf 3506557)) (node (node (lf 1368227) (lf 14966997074) (lf 1368227) (lf 1368227)) (lf 102158438002440724053245970) (lf 1153058410315284664) (lf 1080966176089964602)))) (node (node (node (node (lf 155655) (lf 119856431841296) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 6051198663690790535176) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 7986667591) (lf 68727329366109)) (node (node (lf 5033517067) (lf 864776895999770652) (lf 5033517067) (lf 5033517067)) (node (lf 64324987297813) (lf 97865930522636) (lf 64324987297813) (lf 64324987297813)) (lf 106994141370981130044981282) (lf 3326221)) (node (node (lf 10403094675) (lf 14630469716) (lf 10403094675) (lf 10403094675)) (node (lf 12953542837) (lf 134151425392676) (lf 12953542837) (lf 12953542837)) (lf 68727060930605) (lf 3162451)) (node (node (lf 14832345243) (lf 14966423564) (lf 14832345243) (lf 14832345243)) (node (lf 13490503816) (lf 134153707094086) (lf 13490503816) (lf 13490503816)) (lf 68727329169461) (lf 1080953530431176720))) (node (node (node (lf 1409359877) (lf 12885426200) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 738665112659066888) (lf 61026049810471) (lf 61026049810471)) (lf 696345) (lf 16980484317)) (node (node (lf 42334217805837) (lf 13690830892) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 6567779561946705330196) (lf 31339772796967) (lf 31339772796967)) (lf 7315693605) (lf 3490079)) (node (node (lf 83418980732527781374738436) (lf 1117010363385823276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532543) (lf 11140923430) (lf 532543) (lf 532543)) (lf 139104127590605) (lf 3309923)) (node (node (lf 1826977) (lf 1004400584578973734) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212746) (lf 1099008059235991656) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1135043461982863540) (lf 12080930868))) (node (node (node (lf 1006706695) (lf 963869282075574296) (lf 1006706695) (lf 1006706695)) (node (lf 16107552912) (lf 8707754990291166740488) (lf 16107552912) (lf 16107552912)) (lf 6241869909) (lf 1958111)) (node (node (lf 3154255887) (lf 109963377180726) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558581) (lf 134150351650836) (lf 35737953558581) (lf 35737953558581)) (lf 16040911047) (lf 3522863)) (node (node (lf 14429642887) (lf 8043699256020504772672) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 115460130095146) (lf 614467) (lf 614467)) (lf 16175194319) (lf 3506545)) (node (node (lf 4362346513) (lf 1004411580903374904) (lf 4362346513) (lf 4362346513)) (lf 43435743043599) (lf 16577650871) (lf 119857706909740))) (node (node (node (lf 40133852209159) (lf 119852807913496) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816619585683) (lf 6567779557548658819084) (lf 102816619585683) (lf 102816619585683)) (lf 121510666272924) (lf 17248952513)) (node (node (lf 1224988445433233416) (lf 131954281152576) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1116998273120780468) (lf 8707664933691781955620) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7181262891) (lf 3522881)) (node (node (lf 14698127515) (lf 9298140910026889052236) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 129754318340146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1990771) (lf 3473791)) (node (node (lf 10773348927599370608674) (lf 1826920) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 119861130453138) (lf 140754200461496) (lf 1080969474624847936)))) (node (node (node (node (lf 1138821) (lf 9298077826646756917264) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 6789068426640514777096) (lf 102816082649227) (lf 102816082649227)) (lf 135804116164759) (lf 14020102025498824900700)) (node (node (lf 11476787339) (lf 927827290783072284) (lf 11476787339) (lf 11476787339)) (node (lf 12148170901) (lf 108861046964236) (lf 12148170901) (lf 12148170901)) (lf 1876131) (lf 3490065)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (node (lf 16980074677) (lf 9003074047650059616292) (lf 16980074677) (lf 16980074677)) (lf 110016824881924623630630988) (lf 3391835)) (node (node (lf 121506572181645) (lf 1004418175557320724) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 120959835799626) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 112434528969722038816768052) (lf 89620667007004))) (node (node (node (lf 2483200005) (lf 688152) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 6789167505832317108232) (lf 11745452199) (lf 11745452199)) (lf 1794139) (lf 14093889000144529899582)) (node (node (lf 86321394720907) (lf 14630469676) (lf 86321394720907) (lf 86321394720907)) (node (lf 101717107859607) (lf 91269397528596) (lf 101717107859607) (lf 101717107859607)) (lf 15906676901) (lf 3260709)) (node (node (lf 83418980840616371656237060) (lf 7896026217641687826484) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1581247) (lf 97867943788586) (lf 1581247) (lf 1581247)) (lf 1135039063399416012) (lf 3228009)) (node (node (lf 1826971) (lf 12819152934) (lf 1826971) (lf 1826971)) (lf 59928551710733) (lf 2023543) (lf 13691543628))) (node (node (node (lf 4765048839) (lf 1116994970222805016) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 120955406614536) (lf 32439284441139) (lf 32439284441139)) (lf 68725718605853) (lf 8658067569)) (node (node (lf 9731956875) (lf 136351656640566) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 91270471270436) (lf 66524816023607) (lf 66524816023607)) (lf 15503777959) (lf 3211577)) (node (node (lf 1677893641) (lf 981890277923520576) (lf 1677893641) (lf 1677893641)) (node (lf 15369576581) (lf 134151828045866) (lf 15369576581) (lf 15369576581)) (lf 16040911055) (lf 3309941)) (node (node (lf 12953329821) (lf 1004413780866187334) (lf 12953329821) (lf 12953329821)) (lf 999912930287337614) (lf 8658034805) (lf 927840490224205876))) (node (node (node (lf 9740205143287027277830) (lf 1117010363385823256) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8929043885775664726162) (lf 738667311682322444) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827035) (lf 3285391)) (node (node (lf 9731956877) (lf 131954818023496) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 7453376408669798318116) (lf 1531963) (lf 1531963)) (lf 15906726059) (lf 3227975)) (node (node (lf 14698111115) (lf 1117010363385823316) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 108863999754296) (lf 118210990497927) (lf 118210990497927)) (lf 16577896691) (lf 10939293740)) (node (node (lf 98967120789636) (lf 1099000918718709842) (lf 98967120789636) (lf 98967120789636)) (lf 6241820755) (lf 8255135803) (lf 112155823800355)))) (node (node (node (node (lf 1204359) (lf 10469212184) (lf 1204359) (lf 1204359)) (node (lf 1053937981793255562) (lf 8707529810309797806088) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1108007568553853078) (lf 16980599021)) (node (node (lf 7453250302387237781643) (lf 1116978477548601372) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622741) (lf 111060070252556) (lf 12416622741) (lf 12416622741)) (lf 1925283) (lf 3293461)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123805) (lf 7305739406784581795878) (lf 16980123805) (lf 16980123805)) (lf 110016824868412175078228012) (lf 3408225)) (node (node (lf 270363) (lf 1004403882979688484) (lf 270363) (lf 270363)) (node (lf 113813212455051) (lf 14093713490) (lf 113813212455051) (lf 113813212455051)) (lf 136905641320629) (lf 918823944650850332))) (node (node (node (lf 1122437) (lf 16643981336) (lf 1122437) (lf 1122437)) (node (lf 16040452263) (lf 7453286321284087955464) (lf 16040452263) (lf 16040452263)) (lf 12765696388745191309338) (lf 2105567)) (node (node (lf 112710479126669) (lf 109962840309806) (lf 112710479126669) (lf 112710479126669)) (node (lf 135801968418983) (lf 8707691946493453205524) (lf 135801968418983) (lf 135801968418983)) (lf 1892455) (lf 3211559)) (node (node (lf 98966046916740) (lf 927840484922605620) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581121) (lf 9002839863767970807850) (lf 1581121) (lf 1581121)) (lf 7584211051) (lf 3178861)) (node (node (lf 1826959) (lf 1099000915765919782) (lf 1826959) (lf 1826959)) (lf 15906480331) (lf 16712130803) (lf 14631067738))) (node (node (node (lf 13355786375) (lf 1080969471201902616) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 1062924286098735112) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 8389369933) (lf 1056881)) (node (node (lf 11745222795) (lf 12482936890) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 7453250307880231714852) (lf 66524279119897) (lf 66524279119897)) (lf 13282160193960349040712) (lf 3473723)) (node (node (lf 3959660571) (lf 9298140903429819285568) (lf 3959660571) (lf 3959660571)) (node (lf 125358017413252) (lf 108863597101106) (lf 125358017413252) (lf 125358017413252)) (lf 1974385) (lf 3219847)) (node (node (lf 319523) (lf 1099000917913403462) (lf 319523) (lf 319523)) (lf 1728595) (lf 8121032761) (lf 100066497560630))) (node (node (node (lf 79174032212100) (lf 109961632350236) (lf 79174032212100) (lf 79174032212100)) (node (lf 31339638579237) (lf 7305658327697637818380) (lf 31339638579237) (lf 31339638579237)) (lf 843877) (lf 3178761)) (node (node (lf 10805715081) (lf 117661435084876) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 8707755005684329529380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16846250155) (lf 3162443)) (node (node (lf 51129237020685) (lf 1135026961187029076) (lf 51129237020685) (lf 51129237020685)) (node (lf 1035945575462789254) (lf 9002920936257845018680) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577880275) (lf 810737552788455440)) (node (node (lf 1026919682161262724) (lf 6272523563778688778248) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 51132995624981) (lf 16980598971) (lf 1135020366734786638))))) (node (node (node (node (node (lf 155653) (lf 9663873040) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 8117197971152999383048) (lf 819750800901554310) (lf 819750800901554310)) (lf 64327672045589) (lf 2072701)) (node (node (lf 1138699) (lf 981870486713892892) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 765688909446594572) (lf 31339638464533) (lf 31339638464533)) (lf 843843) (lf 3326217)) (node (node (lf 5570207763) (lf 13825114190) (lf 5570207763) (lf 5570207763)) (node (lf 16845856939) (lf 120957285662756) (lf 16845856939) (lf 16845856939)) (lf 68726792478797) (lf 3359055)) (node (node (lf 86322065875085) (lf 1004392886252634124) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 1062950674377801784) (lf 57729259986953) (lf 57729259986953)) (lf 2007157) (lf 89619862028304))) (node (node (node (lf 729663413244969092) (lf 12080021528) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 59926403964941) (lf 7453223270889304653832) (lf 59926403964941) (lf 59926403964941)) (lf 8120885273) (lf 17249050845)) (node (node (lf 24740957921293) (lf 12214255660) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154581) (lf 134149814779916) (lf 16443154581) (lf 16443154581)) (lf 7852597349) (lf 3522845)) (node (node (lf 29139004465157) (lf 112155823800364) (lf 29139004465157) (lf 29139004465157)) (node (lf 138551351525532) (lf 9002920926362240368678) (lf 138551351525532) (lf 138551351525532)) (lf 139104396091621) (lf 3162467)) (node (node (lf 1319063) (lf 1062972118612672548) (lf 1319063) (lf 1319063)) (node (lf 981897982156300426) (lf 16375513192) (lf 981897982156300426) (lf 981897982156300426)) (lf 139104664461493) (lf 1335340))) (node (node (node (lf 1220741) (lf 136347495268376) (lf 1220741) (lf 1220741)) (node (lf 16174817425) (lf 101164197019656) (lf 16174817425) (lf 16174817425)) (lf 9224371956933029609626) (lf 2023663)) (node (node (lf 918820095354028164) (lf 12080283700) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651826838) (lf 120956211920916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7986798663) (lf 3408175)) (node (node (lf 12282159251) (lf 981886979388637242) (lf 12282159251) (lf 12282159251)) (node (lf 1581217) (lf 9002902914162754109482) (lf 1581217) (lf 1581217)) (lf 7449731119) (lf 3375473)) (node (node (lf 2214797329) (lf 14966734898) (lf 2214797329) (lf 2214797329)) (lf 15906480269) (lf 16577880247) (lf 102265520603180))) (node (node (node (lf 13356032135) (lf 112155823800344) (lf 13356032135) (lf 13356032135)) (node (lf 102816485367955) (lf 81373255860236) (lf 102816485367955) (lf 102816485367955)) (lf 139103053766813) (lf 17249050817)) (node (node (lf 1187857) (lf 12885590080) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 97867541135396) (lf 136902151184567) (lf 136902151184567)) (lf 8255283307) (lf 3408193)) (node (node (lf 10537361555) (lf 981896874993287244) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 115460666966066) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194349) (lf 3539325)) (node (node (lf 1400995) (lf 14967079004) (lf 1400995) (lf 1400995)) (lf 102158438020455122562727954) (lf 1153058410315284664) (lf 1135009371618508858)))) (node (node (node (node (lf 155659) (lf 810727103401459728) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 6124985639985762959368) (lf 32438747504683) (lf 32438747504683)) (lf 5839052823) (lf 14020102025499227619436)) (node (node (lf 10403029131) (lf 918820091528314908) (lf 10403029131) (lf 10403029131)) (node (lf 12416622771) (lf 101164465455116) (lf 12416622771) (lf 12416622771)) (lf 1892581) (lf 3375377)) (node (node (lf 12013707411) (lf 16107044948) (lf 12013707411) (lf 12013707411)) (node (lf 12953542813) (lf 8707809048879858073636) (lf 12953542813) (lf 12953542813)) (lf 62129722466349) (lf 3277139)) (node (node (lf 10805813397) (lf 1004392886789505044) (lf 10805813397) (lf 10805813397)) (node (lf 1663051) (lf 1062958370959196230) (lf 1663051) (lf 1663051)) (lf 112434676557187077582389332) (lf 1134996725959720976))) (node (node (node (lf 2483101701) (lf 13422362648) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 8707601867903835865096) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 991305) (lf 9445872513900345131228)) (node (node (lf 81000833945388945089052676) (lf 13825065004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424633159703) (lf 7305649324896429572116) (lf 65424633159703) (lf 65424633159703)) (lf 7852564517) (lf 3178789)) (node (node (lf 83418980840616371656237074) (lf 1117012562409111596) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516155) (lf 129753513033766) (lf 516155) (lf 516155)) (lf 9298240007368016167116) (lf 3342691)) (node (node (lf 1269911) (lf 1004403883113906214) (lf 1269911) (lf 1269911)) (lf 1679437) (lf 1117027414004498612) (lf 12215148598))) (node (node (node (lf 1543577607) (lf 864791188308672536) (lf 1543577607) (lf 1543577607)) (node (lf 131954281660560) (lf 111059801817096) (lf 131954281660560) (lf 131954281660560)) (lf 6241869901) (lf 1958079)) (node (node (lf 5301739535) (lf 113261912113206) (lf 5301739535) (lf 5301739535)) (node (lf 31339772813337) (lf 6272640672762163413028) (lf 31339772813337) (lf 31339772813337)) (lf 16040911015) (lf 3162419)) (node (node (lf 14429905047) (lf 9298077853035035983936) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 120957688315946) (lf 680003) (lf 680003)) (lf 16175194287) (lf 3539313)) (node (node (lf 270353) (lf 1004413779926663224) (lf 270353) (lf 270353)) (lf 1504262753983479822) (lf 2039929) (lf 131952334995500))) (node (node (node (lf 9739988966106397196292) (lf 131948912214040) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133603213631667) (lf 6789140486433576091660) (lf 133603213631667) (lf 133603213631667)) (lf 138553297944732) (lf 3162371)) (node (node (lf 1224996691971784716) (lf 136352327729216) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136351858475188) (lf 7305739405685070168100) (lf 136351858475188) (lf 136351858475188)) (lf 16040960235) (lf 3547567)) (node (node (lf 12550627475) (lf 981897974504915022) (lf 12550627475) (lf 12550627475)) (node (lf 118211393167559) (lf 134152364916786) (lf 118211393167559) (lf 118211393167559)) (lf 7852679251) (lf 3506559)) (node (node (lf 10773348923200854310916) (lf 15839518828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 133055269986450) (lf 2056315) (lf 1135012670153392192)))) (node (node (node (node (lf 1204357) (lf 981863889644453904) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 7453151213295266594824) (lf 129204361715851) (lf 129204361715851)) (lf 1108007568553951430) (lf 139105067245805)) (node (node (lf 11476885643) (lf 963856087936303132) (lf 11476885643) (lf 11476885643)) (node (lf 16443154611) (lf 891789699013197836) (lf 16443154611) (lf 16443154611)) (lf 1925351) (lf 3522833)) (node (node (lf 12013756563) (lf 138552827412566) (lf 12013756563) (lf 12013756563)) (node (lf 16980074653) (lf 6789167522324991524902) (lf 16980074653) (lf 16980074653)) (lf 110016824881924623630630956) (lf 3490139)) (node (node (lf 14832345237) (lf 1099000914557960212) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233316286277107722) (lf 13556842570) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 112434676543674628493180980) (lf 810737553593761820))) (node (node (node (lf 9463472261) (lf 14362001432) (lf 9463472261) (lf 9463472261)) (node (lf 11745452175) (lf 7305676339897124077576) (lf 11745452175) (lf 11745452175)) (lf 51133398278219) (lf 2105595)) (node (node (lf 112709673787531) (lf 16107044908) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669479) (lf 93468420816916) (lf 135802102669479) (lf 135802102669479)) (lf 2007269) (lf 3309861)) (node (node (lf 810733704834072708) (lf 7896071253637961613364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564859) (lf 101166478721066) (lf 1564859) (lf 1564859)) (lf 1135037413930598604) (lf 3260777)) (node (node (lf 1237135) (lf 14966636582) (lf 1237135) (lf 1237135)) (lf 59929625468941) (lf 8121147479) (lf 13825761358))) (node (node (node (lf 9597689991) (lf 927847081589604376) (lf 9597689991) (lf 9597689991)) (node (lf 30240126951443) (lf 9127657480) (lf 30240126951443) (lf 30240126951443)) (lf 6241820749) (lf 1056893)) (node (node (lf 9731956871) (lf 138550679928886) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136281) (lf 8707610890496253411364) (lf 66524279136281) (lf 66524279136281)) (lf 1108016365720617126) (lf 3277113)) (node (node (lf 3825410069) (lf 1080969471202066496) (lf 3825410069) (lf 3825410069)) (node (lf 15369609349) (lf 1062942977796407338) (lf 15369609349) (lf 15369609349)) (lf 16040911023) (lf 3342709)) (node (node (lf 12953329809) (lf 14966898758) (lf 12953329809) (lf 12953329809)) (lf 1071978770998050958) (lf 8121131113) (lf 98961684070435))) (node (node (node (lf 9740205143287027277828) (lf 1117024657037197336) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8929061900174174208146) (lf 8707601870102859120652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1827031) (lf 3293443)) (node (node (lf 9731956873) (lf 138551887888456) (lf 9731956873) (lf 9731956873)) (node (lf 11584834533905444192282) (lf 108862657576996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16040943819) (lf 3260743)) (node (node (lf 14698373275) (lf 1135024762163740756) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865450695) (lf 891813888269008952) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16846332147) (lf 734172510832263184)) (node (node (lf 125356406513826) (lf 1099008066416705644) (lf 125356406513826) (lf 125356406513826)) (lf 7852433491) (lf 16980599027) (lf 1080976071694614604)))) (node (node (node (node (lf 1335431) (lf 864776894657298456) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 9002677715489687502856) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 712789) (lf 16980599005)) (node (node (lf 1155085) (lf 1134992876326518812) (lf 1155085) (lf 1155085)) (node (lf 16443187381) (lf 115458116829196) (lf 16443187381) (lf 16443187381)) (lf 1990819) (lf 3326229)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (node (lf 16980025501) (lf 101166210285606) (lf 16980025501) (lf 16980025501)) (lf 110016824881924623227781164) (lf 3473761)) (node (node (lf 270351) (lf 1004411579561197604) (lf 270351) (lf 270351)) (node (lf 120410282221707) (lf 14764802140) (lf 120410282221707) (lf 120410282221707)) (lf 139104664576181) (lf 927831143905607708))) (node (node (node (lf 10000375941) (lf 16912449560) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 97865662087176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 121510733439179) (lf 2105535)) (node (node (lf 702640716170477700) (lf 11677630510) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968320663) (lf 108861583835156) (lf 135801968320663) (lf 135801968320663)) (lf 7449944167) (lf 3326247)) (node (node (lf 98966516703364) (lf 963869282075836468) (lf 98966516703364) (lf 98966516703364)) (node (lf 1441187619047669792) (lf 7453376411968333201450) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7584211047) (lf 3195245)) (node (node (lf 8191210140627507527822) (lf 14966669354) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 13758980237) (lf 16712130791) (lf 16107462768))) (node (node (node (lf 11208351879) (lf 1116998268757737496) (lf 11208351879) (lf 11208351879)) (node (lf 92487031319406406267060242) (lf 1098953083654569992) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 6241755165) (lf 8657969217)) (node (node (lf 13892706443) (lf 136351925076026) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 93469494558756) (lf 66524816023577) (lf 66524816023577)) (lf 13282196222757368004680) (lf 3506491)) (node (node (lf 6107144219) (lf 918844280784126024) (lf 6107144219) (lf 6107144219)) (node (lf 15302459524) (lf 8707755013380910923826) (lf 15302459524) (lf 15302459524)) (lf 70926084186217) (lf 3375485)) (node (node (lf 352291) (lf 14966931530) (lf 352291) (lf 352291)) (lf 50033618231379) (lf 136905775554745) (lf 864793393975787578))) (node (node (node (lf 900799099506311300) (lf 112160655638556) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 91268860657676) (lf 31339638579221) (lf 31339638579221)) (lf 876645) (lf 3211529)) (node (node (lf 720655664502898824) (lf 119860458373196) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824107) (lf 9002902910864219226148) (lf 12550824107) (lf 12550824107)) (lf 15772246187) (lf 3195211)) (node (node (lf 10478164982626875818004) (lf 1117024657037197396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575865442438) (lf 120958627840056) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16846315731) (lf 819744752043212816)) (node (node (lf 1368103) (lf 6789032397843495747592) (lf 1368103) (lf 1368103)) (lf 64327135158293) (lf 16846315707) (lf 131952334995540))))) (node (node (node (node (node (lf 286725) (lf 9664036880) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 630578721601978376) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1761367) (lf 68727732084845)) (node (node (lf 2885787659) (lf 819740899725983772) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864357) (lf 6789203536828359393292) (lf 64325255864357) (lf 64325255864357)) (lf 843811) (lf 3244301)) (node (node (lf 5570453523) (lf 119860592590926) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 11006705700) (lf 102816351084699) (lf 102816351084699)) (lf 68726792478765) (lf 3457359)) (node (node (lf 10537361557) (lf 1004393985764278284) (lf 10537361557) (lf 10537361557)) (node (lf 7047028745) (lf 13288407110) (lf 7047028745) (lf 7047028745)) (lf 68727329415221) (lf 963859940119330832))) (node (node (node (lf 1089541) (lf 12214255640) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 90169080578056) (lf 59926403915789) (lf 59926403915789)) (lf 696393) (lf 16980549869)) (node (node (lf 42333143965709) (lf 12885426220) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002839869819446395028) (lf 1062926485121990668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 7047258149) (lf 3408159)) (node (node (lf 46732801187861) (lf 136347495596076) (lf 46732801187861) (lf 46732801187861)) (node (lf 138550948823196) (lf 115459861659686) (lf 138550948823196) (lf 138550948823196)) (lf 132507057823949) (lf 3195235)) (node (node (lf 1319055) (lf 1099000915631702052) (lf 1319055) (lf 1319055)) (node (lf 1053955576194228362) (lf 134156257230956) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1135043461982863588) (lf 548908))) (node (node (node (lf 1351813) (lf 138546786959384) (lf 1351813) (lf 1351813)) (node (lf 12886327440) (lf 8707691939896383438856) (lf 12886327440) (lf 12886327440)) (lf 9224371956382669815962) (lf 2023647)) (node (node (lf 918820095555379332) (lf 136351522422836) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653868811560468630) (lf 9932963860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7986798631) (lf 3457327)) (node (node (lf 14429642899) (lf 1116994970223018042) (lf 14429642899) (lf 14429642899)) (node (lf 2105537) (lf 111062083518506) (lf 2105537) (lf 2105537)) (lf 16175194347) (lf 3457393)) (node (node (lf 4362346521) (lf 1004418177570586674) (lf 4362346521) (lf 4362346521)) (lf 1062970472097464460) (lf 16577781975) (lf 105564055535660))) (node (node (node (lf 1122313) (lf 963882476215304216) (lf 1122313) (lf 1122313)) (node (lf 133603213615283) (lf 6125057699778824273932) (lf 133603213615283) (lf 133603213615283)) (lf 139103053652125) (lf 17249018097)) (node (node (lf 9346855575561) (lf 117660629778496) (lf 9346855575561) (lf 9346855575561)) (node (lf 136902151184565) (lf 7748434241857140441124) (lf 136902151184565) (lf 136902151184565)) (lf 7315742795) (lf 3473729)) (node (node (lf 10537361547) (lf 1135019264605585484) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 120958225186866) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17248952557) (lf 3359103)) (node (node (lf 1466531) (lf 852031) (lf 1466531) (lf 1466531)) (lf 102158438020456222074355730) (lf 136905708437688) (lf 927847087293972544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837748701165731856) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 6272559592575707807752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 135804116164807) (lf 14020102025499227619420)) (node (node (lf 11476770955) (lf 8043699236229295472668) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 8707691942095406694412) (lf 134702591025331) (lf 134702591025331)) (lf 1925349) (lf 3408145)) (node (node (lf 14161191059) (lf 16643981396) (lf 14161191059) (lf 14161191059)) (node (lf 16980123835) (lf 1062939679261524004) (lf 16980123835) (lf 16980123835)) (lf 68726792429613) (lf 3293523)) (node (node (lf 10805813389) (lf 1004400583371014164) (lf 10805813389) (lf 10805813389)) (node (lf 50033081294923) (lf 1098987168515031110) (lf 50033081294923) (lf 50033081294923)) (lf 112434676557187077582389300) (lf 1335320))) (node (node (node (lf 1409392645) (lf 13690830872) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 9002749773083725561864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 598041) (lf 1056891)) (node (node (lf 81000834017446539126980612) (lf 688172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 90169885884436) (lf 101717107957927) (lf 101717107957927)) (lf 16443613413) (lf 3195173)) (node (node (lf 83418980840614172431630340) (lf 981880382318870574) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516151) (lf 134151559610406) (lf 516151) (lf 516151)) (lf 1135039063399416036) (lf 3178857)) (node (node (lf 1269903) (lf 1004411579695415334) (lf 1269903) (lf 1269903)) (lf 59929625469003) (lf 1135041812513980596) (lf 12483584058))) (node (node (node (lf 2617319431) (lf 100061195714584) (lf 2617319431) (lf 2617319431)) (node (lf 16107700368) (lf 909801898499457032) (lf 16107700368) (lf 16107700368)) (lf 8389369947) (lf 9445859000902036996286)) (node (node (lf 3154239495) (lf 12214501430) (lf 3154239495) (lf 3154239495)) (node (lf 66524279136309) (lf 6567788577942053109796) (lf 66524279136309) (lf 66524279136309)) (lf 16577781959) (lf 3309875)) (node (node (lf 963870385950048390) (lf 927847081992372288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369609417) (lf 11409358890) (lf 15369609417) (lf 15369609417)) (lf 16040943823) (lf 3178869)) (node (node (lf 532513) (lf 14966784056) (lf 532513) (lf 532513)) (lf 1504262753983447054) (lf 8121147509) (lf 138549404860460))) (node (node (node (lf 9740205138888510980100) (lf 136347495596056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6863008549520194945170) (lf 7305649320498383061004) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1135028616763637916) (lf 3187075)) (node (node (lf 1224996691971784712) (lf 138551351017536) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136352328261814) (lf 101166076067876) (lf 136352328261814) (lf 136352328261814)) (lf 16846266603) (lf 3162439)) (node (node (lf 14698111123) (lf 1135020364117213262) (lf 14698111123) (lf 14698111123)) (node (lf 127007486189767) (lf 945853785262669874) (lf 127007486189767) (lf 127007486189767)) (lf 7852679219) (lf 3539327)) (node (node (lf 10773348927598900822020) (lf 16376389748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 133055538421906) (lf 8389615707) (lf 109956800512035)))) (node (node (node (node (lf 1335429) (lf 1134986279256752144) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 81372987424776) (lf 837765199679471754) (lf 837765199679471754)) (lf 999917328870719638) (lf 16980599029)) (node (node (lf 13624369291) (lf 981870486714220572) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 8707754992490189996044) (lf 134702322573461) (lf 134702322573461)) (lf 1990887) (lf 3178773)) (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (node (lf 12953493661) (lf 7305676356389798494246) (lf 12953493661) (lf 12953493661)) (lf 110016382146554406048989228) (lf 3318163)) (node (node (lf 14832345229) (lf 1004393987374891044) (lf 14832345229) (lf 14832345229)) (node (lf 120410416455883) (lf 134153975529546) (lf 120410416455883) (lf 120410416455883)) (lf 112434676557187076642734132) (lf 837759151358033948))) (node (node (node (lf 10000343173) (lf 14630469656) (lf 10000343173) (lf 10000343173)) (node (lf 16040452267) (lf 93467615510536) (lf 16040452267) (lf 16040452267)) (lf 67626206978123) (lf 2105591)) (node (node (lf 86321394720901) (lf 16643981356) (lf 86321394720901) (lf 86321394720901)) (node (lf 135802102669463) (lf 97866467393556) (lf 135802102669463) (lf 135802102669463)) (lf 16443547813) (lf 3326245)) (node (node (lf 85771907383428) (lf 900818887158333492) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564855) (lf 828755796904312874) (lf 1564855) (lf 1564855)) (lf 1135039063399366860) (lf 3309929)) (node (node (lf 1826967) (lf 1004418176765280294) (lf 1826967) (lf 1826967)) (lf 1495254456089550860) (lf 7986798647) (lf 1335380))) (node (node (node (lf 10134560903) (lf 105558753935384) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319406406334308386) (lf 129751499767816) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 8389369941) (lf 8658067521)) (node (node (lf 11745239183) (lf 105565599039546) (lf 11745239183) (lf 11745239183)) (node (lf 35737953542169) (lf 6789167521225479897124) (lf 35737953542169) (lf 35737953542169)) (lf 62129454243913) (lf 3359035)) (node (node (lf 3825410057) (lf 1116998268757901376) (lf 3825410057) (lf 3825410057)) (node (lf 15302492360) (lf 1098971775352242218) (lf 15302492360) (lf 15302492360)) (lf 16040714415) (lf 3252619)) (node (node (lf 1335331) (lf 1004418178912763974) (lf 1335331) (lf 1335331)) (lf 1071978770998018190) (lf 66528306077753) (lf 1080962877555081268))) (node (node (node (lf 110510650499207) (lf 10469343260) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061901273685835922) (lf 6272640659568023879692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1827023) (lf 3326211)) (node (node (lf 9731940489) (lf 113263388508236) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 8117459195324550135844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16040943787) (lf 3293511)) (node (node (lf 8043618171440365453450) (lf 1080983764853276756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 963883583378350214) (lf 8707755016679445807160) (lf 963883583378350214) (lf 963883583378350214)) (lf 16443662547) (lf 10939924496)) (node (node (lf 125355399856260) (lf 5460866824533992112136) (lf 125355399856260) (lf 125355399856260)) (lf 5704933397) (lf 16980599019) (lf 113260637093966)))) (node (node (node (node (lf 1204363) (lf 1116978477548142616) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 6272631650169745866760) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 712777) (lf 17249050869)) (node (node (lf 42332338626571) (lf 9298140883638609985564) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025301) (lf 120955675049996) (lf 134702591025301) (lf 134702591025301)) (lf 1089999768121016482) (lf 3391773)) (node (node (lf 29139004465171) (lf 138555109113976) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565599989916) (lf 108862791794726) (lf 105565599989916) (lf 105565599989916)) (lf 139104396091627) (lf 3490145)) (node (node (lf 221199) (lf 1004413778584485924) (lf 221199) (lf 221199)) (node (lf 129206375243915) (lf 129757136912476) (lf 129206375243915) (lf 129206375243915)) (lf 139104933028069) (lf 981874339434151964))) (node (node (node (lf 11074117765) (lf 98959536521240) (lf 11074117765) (lf 11074117765)) (node (lf 12953444497) (lf 7748434226463977652232) (lf 12953444497) (lf 12953444497)) (lf 121510733439131) (lf 2056439)) (node (node (lf 7526974222789667537028) (lf 100067638165556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7010591510958326464662) (lf 111060607123476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7986815079) (lf 3162411)) (node (node (lf 1237015) (lf 1135006070466052148) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 108863060230186) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7584211023) (lf 3244397)) (node (node (lf 2214830097) (lf 1062972119015325738) (lf 2214830097) (lf 2214830097)) (lf 121509793849485) (lf 16712130775) (lf 16644333688))) (node (node (node (lf 13355835527) (lf 109956800512024) (lf 13355835527) (lf 13355835527)) (node (lf 102816619602099) (lf 6051198665889813790732) (lf 102816619602099) (lf 102816619602099)) (lf 8389369885) (lf 1056833)) (node (node (lf 11745222791) (lf 109964048269376) (lf 11745222791) (lf 11745222791)) (node (lf 11511308765289750364184) (lf 765702103586127908) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 13282196226605860044872) (lf 3522875)) (node (node (lf 3959644179) (lf 963880277192114248) (lf 3959644179) (lf 3959644179)) (node (lf 15302492292) (lf 9002902918560800620594) (lf 15302492292) (lf 15302492292)) (lf 13577380161132323242088) (lf 3391869)) (node (node (lf 417827) (lf 1004418179181199434) (lf 417827) (lf 417827)) (lf 102158438020456222141603906) (lf 141303956283577) (lf 927843788759089210))) (node (node (node (lf 109960357789828) (lf 10469670940) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 6789167508031340363788) (lf 29140480991253) (lf 29140480991253)) (lf 942181) (lf 3227913)) (node (node (lf 1204243) (lf 131955086458956) (lf 1204243) (lf 1204243)) (node (lf 12550824091) (lf 111061680865316) (lf 12550824091) (lf 12550824091)) (lf 9224444023324234301610) (lf 3244363)) (node (node (lf 10478164982626875817996) (lf 1004393985495842824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1646665) (lf 12348883000) (lf 1646665) (lf 1646665)) (lf 16846315699) (lf 837759150552727568)) (node (node (lf 10847144907794593103878) (lf 7305541231908302716936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7852499029) (lf 16846250171) (lf 1135026963804553306))))) (node (node (node (node (node (lf 90119) (lf 9664364560) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 8707493781512778776584) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5839151175) (lf 70926889558125)) (node (node (lf 5033271307) (lf 837755298235498524) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864341) (lf 7305712370893166362636) (lf 64325255864341) (lf 64325255864341)) (lf 942187) (lf 3293453)) (node (node (lf 10134659219) (lf 14362001492) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 129753378816036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 68727060930637) (lf 3490127)) (node (node (lf 10537361549) (lf 1004411577950584844) (lf 10537361549) (lf 10537361549)) (node (lf 13490512009) (lf 129755660517446) (lf 13490512009) (lf 13490512009)) (lf 68727329300533) (lf 981874338628845584))) (node (node (node (lf 872488965) (lf 12482723864) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 8117306057544056471560) (lf 1433647) (lf 1433647)) (lf 991317) (lf 16980549853)) (node (node (lf 42334217707533) (lf 13422362668) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 1098955282677825548) (lf 1499191) (lf 1499191)) (lf 7852630117) (lf 3473695)) (node (node (lf 83417800140907063963435012) (lf 138546787287084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138551351476380) (lf 120957419880486) (lf 138551351476380) (lf 138551351476380)) (lf 139104396091597) (lf 3260771)) (node (node (lf 1564833) (lf 1004396186532397094) (lf 1564833) (lf 1564833)) (node (lf 1053962173263995018) (lf 9003002015344788996178) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 9298276040563618513076) (lf 11678277678))) (node (node (node (lf 1105927) (lf 98961684070424) (lf 1105927) (lf 1105927)) (node (lf 16107700398) (lf 891787499989942280) (lf 16107700398) (lf 16107700398)) (lf 1810525) (lf 2023615)) (node (node (lf 1171471) (lf 105565330604086) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 129752305074196) (lf 1515577) (lf 1515577)) (lf 6912794663) (lf 3506479)) (node (node (lf 12282159239) (lf 1135009369000935482) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 9002920928561263624234) (lf 581699) (lf 581699)) (lf 16175194343) (lf 3482023)) (node (node (lf 270361) (lf 1099000916571226162) (lf 270361) (lf 270361)) (lf 1695823) (lf 16577781943) (lf 113260637044780))) (node (node (node (lf 13745036271623) (lf 1117004865827602456) (lf 13745036271623) (lf 13745036271623)) (node (lf 133602810945683) (lf 6272631652368769122316) (lf 133602810945683) (lf 133602810945683)) (lf 138553297944780) (lf 17249018049)) (node (node (lf 18143082815497) (lf 119859653066816) (lf 18143082815497) (lf 18143082815497)) (node (lf 105565532897460) (lf 801730900605157412) (lf 105565532897460) (lf 105565532897460)) (lf 7315742763) (lf 3506497)) (node (node (lf 12550643867) (lf 9150548943038434689100) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 11946229810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541484) (lf 3383707)) (node (node (lf 1351717) (lf 1564776) (lf 1351717) (lf 1351717)) (lf 133055538446547) (lf 140754200477880) (lf 981890282822516800)))) (node (node (node (node (lf 1106053) (lf 8043699229632225706000) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 6567707497755597504520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 118211661586583) (lf 14020102025499227553884)) (node (node (lf 13624254603) (lf 9298077833243826683932) (lf 13624254603) (lf 13624254603)) (node (lf 12148170917) (lf 9002839847275296391180) (lf 12148170917) (lf 12148170917)) (lf 1990885) (lf 3457297)) (node (node (lf 12013723795) (lf 16912449620) (lf 12013723795) (lf 12013723795)) (node (lf 12550840477) (lf 1098968476817358884) (lf 12550840477) (lf 12550840477)) (lf 68726792233005) (lf 3342675)) (node (node (lf 10537312397) (lf 14966489108) (lf 10537312397) (lf 10537312397)) (node (lf 50033081278475) (lf 9003074066341757288518) (lf 50033081278475) (lf 50033081278475)) (lf 112434676557187077582258228) (lf 10940022812))) (node (node (node (lf 2483134469) (lf 13825064984) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 91268592222216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 991257) (lf 1007727)) (node (node (lf 81000834017453136196747268) (lf 14362001452) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101717107957911) (lf 8707601874500905631764) (lf 101717107957911) (lf 101717107957911)) (lf 1941733) (lf 3227941)) (node (node (lf 83418980840616371454885892) (lf 819754093865517108) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 6789203553321033809962) (lf 516143) (lf 516143)) (lf 1080994218402152652) (lf 3211625)) (node (node (lf 1564827) (lf 1004413778718703654) (lf 1564827) (lf 1564827)) (lf 51132458688525) (lf 1135043461982748852) (lf 12886237248))) (node (node (node (lf 4764803079) (lf 1116992771199516696) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 115457848393736) (lf 1466419) (lf 1466419)) (lf 6241869853) (lf 8658067577)) (node (node (lf 5301985295) (lf 131953610063926) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558553) (lf 7305658340891777351716) (lf 35737953558553) (lf 35737953558553)) (lf 16577781927) (lf 3326259)) (node (node (lf 31337759285257) (lf 963875879145603136) (lf 31337759285257) (lf 31337759285257)) (node (lf 13758963845) (lf 129753781469226) (lf 13758963845) (lf 13758963845)) (lf 16040943791) (lf 3277173)) (node (node (lf 10805813393) (lf 1062972119954849848) (lf 10805813393) (lf 10805813393)) (lf 113813078204559) (lf 66528440295481) (lf 837768497676632116))) (node (node (node (lf 9740205143286557491204) (lf 138546787287064) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8929061901273753084066) (lf 90169349013516) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 138553297830044) (lf 3219847)) (node (node (lf 1224996691971768328) (lf 13422461000) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 136352328261812) (lf 8707691955289546227748) (lf 136352328261812) (lf 136352328261812)) (lf 15906726091) (lf 3211591)) (node (node (lf 12550627467) (lf 981902372551442516) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 1098976173398753330) (lf 127008023060679) (lf 127008023060679)) (lf 7718199347) (lf 89619861889040)) (node (node (lf 88255274414894044026257412) (lf 1062972121699680338) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1089990970954113170) (lf 8389615675) (lf 927853684363739212)))) (node (node (node (node (lf 1138823) (lf 9298140877041540218896) (lf 1138823) (lf 1138823)) (node (lf 1053944579064422562) (lf 8117233999950018412552) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1108007568553951382) (lf 139105067180253)) (node (node (lf 13624500363) (lf 1080949679992766492) (lf 13624500363) (lf 13624500363)) (node (lf 12416622757) (lf 9002902897670079692812) (lf 12416622757) (lf 12416622757)) (lf 1990891) (lf 3277077)) (node (node (lf 14161436819) (lf 138553095848026) (lf 14161436819) (lf 14161436819)) (node (lf 16980123829) (lf 97867675353126) (lf 16980123829) (lf 16980123829)) (lf 110016824881924623630434348) (lf 3375457)) (node (node (lf 8117288054694580748428) (lf 1004400584444756004) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509478091) (lf 120960372670546) (lf 129206509478091) (lf 129206509478091)) (lf 139104933028083) (lf 864780749122306076))) (node (node (node (lf 11074084997) (lf 16107044888) (lf 11074084997) (lf 11074084997)) (node (lf 11745419407) (lf 8707628889501600137224) (lf 11745419407) (lf 11745419407)) (lf 51133398212635) (lf 2105583)) (node (node (lf 112709673787525) (lf 16912449580) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 101165002326036) (lf 100617327796375) (lf 100617327796375)) (lf 1876133) (lf 3162407)) (node (node (lf 98966516703378) (lf 918833285667848244) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564847) (lf 8707691958588081111082) (lf 1564847) (lf 1564847)) (lf 1957999) (lf 3342697)) (node (node (lf 1564815) (lf 1004423674323501094) (lf 1564815) (lf 1564815)) (lf 14832738507) (lf 7986667575) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 963875879145439256) (lf 11208302727) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 134149546344456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 6241820701) (lf 8658034801)) (node (node (lf 13892722831) (lf 109963645616186) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023605) (lf 7305676355290286866468) (lf 66524816023605) (lf 66524816023605)) (lf 108807751488355205487820872) (lf 3391803)) (node (node (lf 1269787) (lf 1135012667535818816) (lf 1269787) (lf 1269787)) (node (lf 13691846788) (lf 101167015591986) (lf 13691846788) (lf 13691846788)) (lf 8855513644349823500462) (lf 3187075)) (node (node (lf 303139) (lf 1004423676470984774) (lf 303139) (lf 303139)) (lf 8781650092016033906830) (lf 8121131065) (lf 1135006073083625524))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 6789149493632830849036) (lf 1482805) (lf 1482805)) (lf 193522637176864) (lf 3350935)) (node (node (lf 10805715085) (lf 13690896460) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 891802893152731172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16846250187) (lf 3342663)) (node (node (lf 1286173) (lf 1117012562409111636) (lf 1286173) (lf 1286173)) (node (lf 1035941177416278150) (lf 9002902921859335503928) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16443662515) (lf 89619861700624)) (node (node (lf 1026919682161262724) (lf 6051162634893771505672) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 64327672045651) (lf 16980599003) (lf 1080977171206242382)))) (node (node (node (node (lf 1335435) (lf 360472) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 6567779555349635563528) (lf 24741897609229) (lf 24741897609229)) (lf 991319) (lf 141304224653533)) (node (node (lf 42333143932939) (lf 11677319212) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148056213) (lf 9396092940) (lf 12148056213) (lf 12148056213)) (lf 1876069) (lf 3473693)) (node (node (lf 29139004497941) (lf 98961684070444) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551351525556) (lf 8707755006783841157158) (lf 138551351525556) (lf 138551351525556)) (lf 132507057873101) (lf 3514795)) (node (node (lf 10551816850932691550222) (lf 14966620196) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 129206509461643) (lf 134155183489116) (lf 129206509461643) (lf 129206509461643)) (lf 139104933028021) (lf 1080953531236483100))) (node (node (node (lf 1155205) (lf 112155286667288) (lf 1155205) (lf 1155205)) (node (lf 16174817455) (lf 8117369107938839773192) (lf 16174817455) (lf 16174817455)) (lf 9224371956933029675210) (lf 2056431)) (node (node (lf 918813498284261508) (lf 105565196386356) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651925158) (lf 909808495569223700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047274567) (lf 3326251)) (node (node (lf 3691192343) (lf 9150449851752004452406) (lf 3691192343) (lf 3691192343)) (node (lf 1441222253865320480) (lf 891806191687614506) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7584210991) (lf 3342701)) (node (node (lf 4362346525) (lf 1004403883919212594) (lf 4362346525) (lf 4362346525)) (lf 15906611405) (lf 16712130743) (lf 16912769148))) (node (node (node (lf 11208417415) (lf 963880277192015896) (lf 11208417415) (lf 11208417415)) (node (lf 100617462112403) (lf 6272559594774731063308) (lf 100617462112403) (lf 100617462112403)) (lf 139103053766861) (lf 17249050873)) (node (node (lf 13892706439) (lf 112163071557696) (lf 13892706439) (lf 13892706439)) (node (lf 11511308769138242387992) (lf 8707628904894762926116) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 13282196226605860028488) (lf 3350935)) (node (node (lf 6107127827) (lf 1117002666804412488) (lf 6107127827) (lf 6107127827)) (node (lf 1630279) (lf 111062620389426) (lf 1630279) (lf 1630279)) (lf 1657395039200723052) (lf 3416479)) (node (node (lf 1351843) (lf 1099000918181838922) (lf 1351843) (lf 1351843)) (lf 102157552558725185994768402) (lf 140754200477940) (lf 102265520816186))) (node (node (node (lf 109960827576454) (lf 136349911810076) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412517) (lf 7305676342096147333132) (lf 64324987412517) (lf 64324987412517)) (lf 876647) (lf 3260681)) (node (node (lf 1812111379) (lf 136353133035596) (lf 1812111379) (lf 1812111379)) (node (lf 16845856947) (lf 8707773020082839044132) (lf 16845856947) (lf 16845856947)) (lf 1941613) (lf 3342667)) (node (node (lf 10478164980977407000588) (lf 1004411577682149384) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7047028807) (lf 129754720993336) (lf 7047028807) (lf 7047028807)) (lf 16309182643) (lf 864780748316999696)) (node (node (lf 10847144912192639614982) (lf 7453115184498247565320) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6241820693) (lf 16846119099) (lf 1135039058432458864))))))
set_option maxRecDepth 524288 in
private def p19566 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c1b343dd86960f721f2c34b07c90f7e1a583de8dd31bac37446dd8dd61b72364c6eb0d911a4e3758692833f1c7c0cf46a18e3e1a82383c71f0e0d1b7e38f87128d231c7c348400d8dbe003235ac6df0d691a2636f86888d071b7c34146cf8dbe1b3a339c7150ce51a1e38a86868e1b1c5438647458e8e1d12382c7470e091b163a386c48e9f1d7c3ae47118ebe1c42380c75f0e011b5e3af86d68e4f1d9c39346d58ece1b523a0c7410e9d1b4e3a086d28dfb1d5437e46858eaa1a12368c7590da11c8e3ab87228cd71d5c33547098eae1c22318c7690c611cae3b686308e531dac31847278eca18c2244c72709111c9639284888e471c8c24446a98e561222353c7290911067e354819e8ceb1a9c0cf400d8cea0032339c673001919ae335800c98ef010c1ae42f386560bca17bc32b05ed0be619582f887270d241c943e386960f8a09dc471027530f60f08c3c9817134460541f183be07c263ac1cb183931ce32e8baa985713a46154c0d8afe30325f1c4a917c52fee1958bfa97e70d1c5f94bd1807e2f425d8c463176108ee19b823a83e7077c0f943d788ea0f5a10ac1e3042908660f18218842f078c10b443f88e210fa1e8c47507a10f5623a83d4857f0cd415f42c3866a0b0a162c33505890c1e199830684130784104420583c2081210dc1e3043509b60f2826c84e30794138420383c2080a20cc4730831105e2398416857b0cd415e42c1866a0b0213ac1e504e909be0f2826e84e70794139421d83c60872209c473082510562398414888b11c4222444188e21102221c471088530c60f18c3083ef077c0fb469788e61a5a5fbc1e517ed2f5e19a8bd698e3010c5de4c6f877e14ca636c193026d31ae2688206887b10f40dd46a58d4a067a634c6990ea11cbe257872e98cf1474291849c98cb018c268837a81bb037406c802298c731542b34c6191ba20ac16788c898bf077c01b8c3d09162ee262ec15902f5316e0b880d1037531660e0872102f61a8e37586a298af00e41ad4c558a8e151424e4c5398a620a4168882498a70b6c16988c698a3015c627c03500f1308e25b8c22989b18d431e862a988f311c41c4bf98cc22fe4494849c989700ec0404bcf807e2f3a35fc6df0d7d31261db835c988f23ac16788d0988b01141ae4c43821a0fb2620c929187930fe00c8078987b015c104492b88e211cc1f34929899e132c326425783ba095a1edc92907b624aa5fcc66117f130ee2588bb8987301bc61bc7350d031c543404c35819208ba619c48903fe19dc3954c3189f6025c10d4c2f8aa6153c24e420f83b602141074a6182aa05445304c2d8c7a18cc2f34c2b83b6022410741f7896e01140fb4c29820600c414483fb1792309e28d812c8d331c5434c41f1807a07c2612c6270b511a6e36f869a984701145dc460189261254300493f89a224fa610c53f065e0324116433f8ca60ca40e6833e983f14fc284855e983b196423b4c1b8952139c0ed808517c6083435e86aa983315b42008101025a095c60bc6cb0d2930562fa865f0c99304e23a847306f530460a8840102591b2e3ab86ca981f035c07d4c0d822e0fba431c41b0842218a5d5c3291755302e156893e9813106c210886e980f023c1d146c18dc206de3b386c0834f069c0db80fa8e071c6434ec75f0d391be637c87028beb17d4062c5f30939030606080110189081e0f08206980b023c1d2493f83c224fa601c15b08710f4e23a80e107a530060e68bab17ff11dc373871d8e3e1c725fec03d17712fee2f8816105ed2fe62a2864c97ef15fc08b827097cf12245f3851897eb12940f64bf3898e01441b44bf180da19ee35687590cf517a6218860308d917962f486350bc92fbe0ca80c297db19843154beb8e7a1aba5f4c609076614625f3c7390eae1c8a5f2c6090806164a5f1c1d7005e08940f74be189ca14525efc4e7044614525eec30103751cf63aa873c97b715641244bd98d6607aa5ebc5c902960b025eac43b07d92f4e00b801100f52f462478bcf87820d725e6c3fb020604ba5e4c4ab051207ba34bc5c90296105a28dc6b10a2f1d0434b413b8bee110209bc13b002604da040c08d017501fe040800f00fd11ee28d847b0a2d04ce083813292cf13ec04b83a4800b00140018bcc821304cc00e810701ee02ea083c109020e06ea35bcbc90d6d0f4e2aa83d2852b079414a8966979b15b412b46bb88ea0f4a33bc6770d751bd638a86f4979718c42b087650df31d9c3a146ed8eae1be2336c66d0dd92f263ab872c95b3139c2728ad88d7b1d5c35e4bc186820bba385c1df178119c6338870a978f12fc1b3472f877e0d72337c66f0e5d2f1626d84810b152f0e0ef802517830a7c0f841f583be07d2377c66f0ddd07d625b81f4977f19442b046b98eb21ae25dec4b306b92eee0ef81f09773077c0fa4bb78eae1ada0fcc1df03f12ed626084da8d1f1c6c29ac7470d1d05260a28149004514c629a848d0a612ece0a3814300452ec62fb816908812ebe06480ec927f018c104484f8daa1d9c3ad45af86520cfa2d4c5af091e16a2425c84f127e0b64166884a927f213c49f82cb10b5213e16b82c905aa213a5d6c429084e106c4384967821615dc138486790ce10844b341eb83ae07aa52ecbad175e009c0158a5c975f2eb4504802f13e92eb6014802d006227da5d5c1cd0679) (ReplayFast.packedGroup 6 0x26c64d88d15034e354a6bec4bf09b135ee19b8331048d35e62ba83ea985715d424e44e989d230646154d778916124c2974d179a2e22f26bac04f00dd35ce24b85a69ae3003c00c81389adf18942d64d6d810a02b26b5c66f09b1087627d80970439355e4d88335066e355c24582049ad334743b347258e4a136a433ccbd09b121962738722822b219c08a88649acf003c1ac4d65866a0cc43ab4867880a107c4334d5f801e0d726abcd5713611bce25182811abd19c633886f2997f129465f87129ac712ac13f81ec9ac319ec0f54d5f8ada35326aec6ab0d6619ac34c809f025d356e355866d0e3d356638686b29aaf0cd419b835d001e080a699c0310506053c6994d55895e0d726a9c337066209126a8c5150e7e1ad40f44d4f811213a41c94d4d8ba610042c84d4b89662f3a2c6c6b10e8216326a4c3c306b9351e2ba85a48a5713bc2954d4580720d626a1c03f06b9144e39e85128d0b1a140564d4187860d6269fc6c90e5532ce1998337196534f60968c690b2134ee2bb826e9a73021405746858d0a1aba69bc33306620c7a69ac08d042934ce096851b0e2534c62e582e89a5f12bc1df83549a5b0e0c25f804f06d134ae2598c569a5300c40968d278a3607b2692c56f020a0f82691c10d027134860f78d1f8b2234763a086b09a3715b42c84d198c4a0c7a68bc823059e22fa25ac037096a07e268ac335066e344e02b82029a230cac2f787269a1f0724640460f8bde183a686cab717020a24576426784ce04642ba82a48797033c1e54c1b889a17b432981c1183632da685c67b03d934260b985ff0881034606880d30045341e2e382c49a0b194c22684769723112c1c68b9099a3072c6684d03841632d2680c6b50d51218622e890e84bf2ecc011825f05811a7e3a2869e90bf3404436842510c1107620e885e9107113422e8882883b10b420e49618bda307a42fcd0312c210bc42f4d03883e1084430441d885610744384115885e219a088c115022206ea4afc42d0852257a680c42b084e217267fc45908b6114c44d4cfd8666059c0dd4cfb8cb214242f6844d0c1d31fe0e686e118fd33e62aa80e107a932861058ca099ef062c0834cf5808604e217cc1cd041617c40b08c7f05f233ce36b86e299e31b041164cef839a31fa64fc5f1193d33263938cc88d1f032c0de8cb70d1e03aa667c6590396333a665cccb01d533b601980ba8afb15f40b6826c99d701340ff457d97ee15f41374ce989f2086a673c5ed0c1d15f62be844099cb050c15e47058e0a1c6a671c7490abd33860a58418990b11546014c1b9836183260fc653183d1a4e05186928d471a8c0be4c038a1232123b0c5ed18061d843074cdf807602ea66dc2f919b610e266ec24f0581336e36f86da8e4b19bc3924cd9820e04e266bc05300f1335601c835699a7123424b85aa8e231c4438c45af8b5e05f435086e699a3032c0754ccf8a7a032c349416382c605940114ccd83760adc11d4ccb8a6a19d2664c7430abd331e25985aa998b170432643cb8a860f2a661c5430459330602081f8997f136c65ec66f0d5905ee0de817b196d32ee06480ea9973190c11d4cb788ba194c23b4cb582b217bc17c4cb389e2085a658c4b306b532be32a85af0c1e32b63a786e2995707240538c809953082c17c4bff839a2ffa653c66f0e7530860518c20994b00fc1ab4c218192082c0758c21179306dc345470397660b0a2dac0cf079906760e080a318ea1c0c38d819d0a6a03aa0bdc5ef02b20cac22e865303821c5c38c86d50d3a1d3c17c82f702f605f4307860d17920214273856d0202029428a87390d7a1b2c391820d04ae16d42a0872698f714f463d4ca3819232062d78c8101d51d8e3a5855e8d471a8c3b14a81844a2a02650c1610be20be264fc1610871327602b8206983f307c23b4c9b895e0d5264cc6550b5d325e25881f2992b05a42214c93835a03ea3b0c6df0ec13246254822517c6323e5f585188e0707043814395872a0f4a642c651190a31d23b4c5ef0ed214fc1058c478e8606dc36a8c47045932361ca8c8b82e617fc2214c89837e321a642c7190e361d3c3a28c84990f196c2d74c858c1e18bc2af4c838a96159a640c6910dcd31fe32e85ae98fb00dc0fc470398ea1c0c0be4bff8cba2ffc2d74c7b81960f2a2b0c7450ac131e60ac817c98b7023c0614c5382fa1c0c23b474b8dd21d2a623c19d05f1310623b871d0e9130d62a1822e985314d434f4c1f8c1e306e3a7871898331afc354405380a601540dd46a78ce61a9a349c0eb0abe1a4c3a54c118a920f52600c03301762fe600b807897eb1d042444be98a92159a076c0cb01d91c8601b8bba8dbb1b743904be5822e15fc1394bc98c1a129c3074bc783c22fe2084c03b02112f162518bc4975f0784620476d83ba30623b5c02918211da63288c1e8ecf129c5f24765894e2fa23afc32918011d762388c5a8eb30cbc61a475798a6311a3aac1d718511d1e1128c1a8e3f0d1c5e3471580622f22389c1d717e908b6197822c841b076c10646eb83922eba1b1c34706c50da61a3836883ff07640ff41fd83b207f2117c32f045d0e461a4839085eb0cac17a422b865e08aa0f6c1d703d907a60eb81e883df075c0f7425b83ba096a12cc1dd04b109560ee8254867b0ca419e433b86520cea1f0c34b07c10d961a3836486cf)) (q (ReplayFast.packedGroup 6 0x286602c8c1286eb11cc23a8059070e0dd250bc3bf142712bc63b4a1188e2226c2278978941f11c423a8a0d812e13ec1d44a0b8aee09ca504c62708d5280e301846a93ff005c05d49f588e211d41d183a1002212341ae498785f60c7a4c2c47308e230324aec2fb0639256e0968c690b2524de14d862a90bb072c0658c808fe3033c66147ed819e150c67845618ac20cf23e9c65b175515862b086e48ecf358403943e988e611c41f447518aea24aa1f4c10d07d11c7e314819308d512c6258829703e51c5601b8c3a8e1f0a240f6470d930e31944c2429f853e330235fc47108ea13bc1d046118ca61842354c44d112919de33285e68a0304042b68281025a305c12c41a18342324a274c4a31a990f8634c870d025a108c1f041fd80a207f226ac2250e29122610f8a36871b13c41c6446d892e086a1f2c68717b10f7633283d78bbe0f1e3218566871b0bec10d437989e214ca1b3c4f10a5d0d8e25281ea86c3141c26b4353997a07aa1a8c03f0072011402184b3095e0d4c1a8806907ea0fcc564409d88ce11bc0b4844480d300940098011001e0d8c034809d06c2298a1b2c4c1009a07f21b0cac7091a127c2458aad159208940f586af0e7a1aac0eb834b0ad60d8455e84e507621c8c28a84d512b50d862b5822503d61aac384866d074e0e9421883c707c60f74004840506f20f5c55d409f84fe2ad204ec48f091a127c1a58a191412286c4fa82250ad602745f186ab0d661ac435e87090d0e1d042c985910c0618242ea8a171422027c5078d9308620e9c2368a1302ee021c1d880ae813f0a2c13982f105f6083c506409d83ae123c24f827704fe0a145078a1104e209cc15682f105f6282c50684c109ce30641074069891e123424f848b004a004c008800f020602742b58069013e28ac4fb83610e1e1c2434d86bf0e9a0d9413b8281143e09cc17882fb041e28721b2ca2b0ad62f342c9876702ee180c2378a2686c30d2c1f083e3080a10c41bc83a71442288c25f808709ca0ec44ad87f106c21a9a04fc56b02060d2c0eb8289013e281c1b283e107c610142188379074e27f44ff84bf09ca10cc2448a030e82145c2c98bcd0c0605dc236436585121c3c35a8712813f2954144856b17c61ac43a08d4c80d3040c247849f09160f94034809f0512257204fc56b0206127c245834b15c6077414083650d321c345e6871f0706013c4ad809f0ce50d963a887d280d3122c24f83650ad6040c247848d069601a413b828704e209cc33b86f70e1e1cdc1f083e3080a10c41bc83a709d212fc1c1804f06ce13643f6895b071a1aa42808afe89d30bc45758af915e20ab417d83b1159e2b5c3f884c1044613a233bc2f1054e1afc33b875510ba0ab4577820f05f62b5242ec2f115a6083c17d8aca841f139c111820e8e3f0f84202837915e501a6245849f06ca15ac081834b10ba1d343a887530e121a641f08bcd025a1014477814f06f20e0c0348aeb05161c7a42ec49f0fa715ac6a6471f926e1f4c04f800c86cb040c1a581d705120d921f2c56b02060d2c1f2871f10ba25760f686b30d321daa42ec34b0ad61c7c42e895c940b0ab4104495d8ad6040c387875307c2164420285d506f229ac1458a6d070624d242ec34b0ad61c7c081869b0cee04b40a78a6b10ba0a2c138485d854e0ab45328755898233aa38fc27705120a1c138827314e629ac15382ad05f6299453381d9098201342738c3287cb0f94140828914d10f962b5810311de0e0c1f283e1080a0de454843e58e1e1ad43898a6e813b027455143df897e0e0c26d409d813a2e921b2c36503d9027604e8a2d044a22b204ec48f091a127c2458b09020600940098011001e0d2c0eb822503d634cc35586b30dda1c24340836504ee09f404e8007009a013c1f2837706f20f1c20283e107be121c21883a70e3e0ec41c843e596ee2d741f28b208e3f2de45b08b2307cb0ab4138409d8e122edc336802500260044007834b0cd6021404383e504e209cc153809d07061c7c1bc840507c20f7c240843103fe0e9c59182ad16f11c7e17d8b42813b256c04e806c87cb00440078b61074e0e9421883c707be10141bc8b5d07af0e0c38f43658d661a64096836500d223ba1b2cd5d11ed0d8e247848d091600940098011001e2b141ec836306f2101434b83e506ca29641eb8ba887cb2a9c50283d782a20f5a1b2c10307ca054452d836514510f9608183d7161e0f9437acc2717c50f9613b827d04e22dba1ebc1030ad60f84387869b025a09dc140828904e22b9a1b1c36315262bdc5c58b8d148e08940a8875486c7040c20383630702296452d8a29140a0d962b581d7044a0f846ac871486c7101c1ec87ed12b6257442e815114b2296c5148a05076208941b186b30e290d8e2038413082a190c0d98363074a217455f815114990d8e38686f5078e0f5c1b28363074e0024240843107c9365e00e80c28d731ae43564c438876310a68cc33306620a6c68c4d95895615b40f682570d961aaa693c29b0b5116be0df85ae825f349c0974d93820a15bc1f14d91895a16b26c7c15100dd363627785328d9f096436786a89b17043409a4d8988660f8a6c3cbb703f9361624784970a6535ee11281ea97d72fac28a4d57870635d24d8cd5713620f0c325863b0ace35ea6c1c06d1b0330dc26c4d7f87120d6a6a9c1530259) (q (ReplayFast.packedGroup 6 0x2586226896097cf07246514baf9a2a2eba3b6c2810ed905f6227817c97b303d46764bcd805e35ea4d4c03113511c36256870c936b0fe44da44d583ae13524afc42f12bd2d861118b60978700ac1b14bbb838232da5d8c0d718212e362388bb096f30c7c5bbc32702cf059c1834b6f807e0eec62d4b61810a139c1064b5d88760e9a1b8c49b0292008c1b884188e0b172467043cd88ee1c141e64b4382d21102591c4f307510dde264837680bb01740dd46c186761b043ac4b218272065a069c1cf01a606ea04fc09f04fa0a245b5409f813e2b22587c8c1084a230a57fc54d09391d7e32e875e95cf1424328855e9597032c29e83cc957f15dc2d24abb8cbe177a52dc1cf0172303a0bec15b02f928660e58d0482fb07040be4a05837e31e24e0c4b71889095e2b68256936f0a24140899692ff1d444f089b7110621b42038473131e25fc48348838236220a4dcc75113c126de3a8886d1a961cfc4f189b713c210cc4ed49b793c211cc238840707e225ba4dac1031b1126ce1468270935f107c48349ad89ca14422d3c5770b4d04be018812e935712b4278870c93530a0c0f649a785362f024cac01306b525fe20083f513c21d444f6497d880627b2150c2a103ed21b6239847513a631944d9470f9066106c418470d8c4a14b22c6c18f19bd12d6018870e806f00dc5dc448582060fd46a9448387f6164203dc03301ea01ea0f9c4b9098212fc0f98277090625f450c8a5b098212fc241897d03e609dc25c89ad090a265463e84b5091e26e41438281135628144d4448584fa0a0c4d489c11355120e26084bf090626a40f9827703ee265413e8a5a890726dc25f84c10c72191424189ab0bce05542ec886c890712fc26086390c8a16340a884831372177c2e98838890715dc26084bf130a26d42c6810302a200a40f982770906121425c847308ea28146328c1312fe26bc02380190cf21c343358273010a0bec4d34a05935a0ab41388019140926be26084bf130a26d40818151005207cc13b8483090a12e4239847518ca304c4bf8047003219e4335827305f6269c044873f135d163625f84c107b6263c386810b007616340f949a988e611d44d44a5b87b6263c4ee870c94b300e44ec4a279a3a07b20f9ca27097e13040f989b90ba6191431c85df136e21b2513c6450c7207cc2ef89b7144d270602b8a0483e712fc26081f30ea226d20f9c9b708e629640f98871884224ea0f9ca59096626dc43889c103e626524e0c4c1097e25f41c284b3136e11e425c802b03da1acc34c868100de25fc004812d131e010c6bf487190e212fc260848109720dd44d68c3d00ae281415381f71382265408282570d9a1a6409683db131e1c346388c51017204da096c0310259296614d8870949b1cf428849d5832204da4dbc4bf098227544db89b893ab12fc26083f3080227544da49b7897e13043a889b507ea0fc41ed89b71a961c32438c4bf098221c41ed870d149a26d452c83f107e626dc6a589b894b3130425f89ab0bb2191431c85e71219293643889d587d2263a4d4c9c118ca26a2438c4bf098226ac0a986450c72179c2ec847310e2106c43649b588e611d44da8c6513a925fe239847506e6304c1be804700dd25f6239847512fe31944be49c986820b9a4d5c47308ea272463289aa8e1b11cc23a870c945b2edc33c499588e611d44ca4a0f811a0862501c4ad1add27c60c78a2c93bb063c09b49cf8d061bda4ddc4af007e35024cec4b306fa25de01f835a8e7f11c423a83bb180d00f601e873e91070f6c4c4486583b61284432473f852e2eea385c01d002204d21edc98f07b61c2a38fc6090b1514662608be687b71c7c4f5898f07b6146423884750742123463b451993760f6c507871f12ee00bc4f484a5075614640bb8d390d0e1acc6bd451987b61c7c4dd83ab09ce02145078977005e27a42528519133a273a28cc3ab09ce283c4bb84a50e7e146444189e28e7f00bc252873f0d6a35ea441c471110526ee4dd83da939f2f8c4dec277026d26ee50789ba92ef089410f89bc8e3f0f6c35fc3b90d7d163613b813887b725dc4c7871f0b1a27ac4f983db0762139404389cf13d212844ce8d7b14b1267623886b30d5e1a1c4f843db939e27ac4ce8a6907d227744f484a107b6064c4efc299026d0f6e4ef856b13d218e4239864508e2272c2f085d5050a07ac1ed8d1e93e701044c749f18e7a02bc28c89ef82ee280a4e7c02f1786267a4d1c2c10ead163638f8977131e296c1f489ef13d22934238819314d227cc2b5846b0c06308c4d18137094609dc14c89cf13e217542c64a69832611c45044a65850a231252dc22514b3263c385c99f008301043854a4d805e308c4cf471f931e1c7c4bb4a2d86820a64193471f88e21c7a4f8c2770e25266e278821a932b130425f899518ca266a4ebc341049925de4bb898e93a30fdc4f64977945a278c4ed89d107d218e432284710bbe278421983f112ed27464f18a2d13b60fa4239847113a227c41f889d693a3174c4f449af88e611d426084bf135e31944e84a47806a276602b807c93af10cc20f896e937311cc23a89b918ca27624dbc47308ea130425f89b718ca275a51bc4f10a5928b64ed89e30ea227841f8843308e22422514c4331b25289e2178473084225c2511c8e3059e233250fc03f095e352250dc48d0435) (ReplayFast.packedGroup 6 0x2a0253aca7514dd099e61182669233229440f82db1169099e1338317016e038c5a988e906fa09dc5158919122128ae40f8429115923a611a824684cf218c5a9826711d22dfa513c0b704ce2d4c47489f793ee2bba474c643016e0c5c6d588e893ef2a3410f8b36922324444fb4a1d8ebe229248cc9190446089456d4919945629ba488c223044a2872133c64304ce36fc42f48638c8636fc43148e9928a372a1b8c371190d21ae48c88e905b620da21ec53708d210f4488474b8a6e21ac42a858199de0dc63a58db484cf189427584af0a5e0ee41a78c23016e06844a286370c860c5c12380d5046a026451385e31b9a099c18d8d8b0b01099e133837114ef2eb4518c90d085e20c2513c0b7062e2d4c4a2864305160b144fdcabb05d927e61fa83ff174d246e026891a91f323e44fd821f146123e647c8dc114ee087c58946a780a21a9a47cc4a509562a9c10f8b5490c727e405b8b53128a190c11e82ed10a30a2c162459b90c623e21dec78d08421eda05bc3bd0b3603c407b8243016e167c207cdc51b8d02de6118bcf0c96192401f863f0c6e18ac1e08c3303762c746d5831b1b2e030c1888b6f016e15641be860304ee038c207835d17a2365424f8851144d103e2a4863f081d2c763218abb0c7e18dc14c831b007e18ac1e08d9701862f3c61180b70a9215641be860304ee038c3218dc31b520d745e8849f144f0fac58e8a2514ae293c5138a14963b2c746ea8aad005201b461b8c3a9bab01340278ace98772bcc6be8b04963b2c745f84bcf807e152c31f863703c2374c6e38017063630ec315459b8ac60ef61de8317179e166c2cf8dcd9b8a37525e7cdcd077a18fc31b8bcf0c55375661782469ba7132c1034dd18aaa091a6e7c4cb0472081a6e6c3bd07862bfa6e4c4c1197d0ef62d1848d016e192c31f86490c6e12bc18b831b0c5603c407b82470aaa0ef41a6803f018630cc0dd8389081f11a46d4840f0889289e01883fb144e37226dcc2ed1b7121463218dc3054a330c42845938ada164a6e5c2c30ead365e0098d969b9315ac2c940b7994a02dc50f8dc90b460d6a6e4c63f0c6e0f043154dc78b46371a5e3c64b0c7e19243218bc69b8f166c62a4dc58f6a109c3de4dc385da0a2c68e4dbf8b3e2aea5a9c23913f30c5c12349f793f208844fb4a7584462b6a515cdbf044229d2503c21f16a512265038489145537060268bf09b7f01346dec4a917e300ac5f881ec9b5b15fc6d64dbb895207b258ec04f009a2c722c0c2910b01244640d884110aa045442d89109b73214415249378c7e18dc49b4db7889e258a502c1590b5d216e32d850b140a157a36cc6d90d8a1fc242ac85b085e215221ec64b0c921a5c0a5843c9a1712941f245818c7e190c2c0481d9a1620726dac65b0abd36ce08581348457082c1154855884e21526d5c6370c8632d62cf85e2940b1d2c64343e5843e0f924a2c1a3036603ea428cdab04e906060e281bf10390486502818110a204844a246dd97761b7465a4db188b211da629c1cb014a116c62941ff80a207fa307c60f196936be6a4841c97032df42e98b809b5b045c1f643cd8ca60f326b0cd6100dd36ae3258649021e337a19ec65b067936a6264837a9b4f141c60f4da58aee09c240dc1cd0382071c40d4da38e0a10726d0c4c906e5367e01f80ba97bb192c3248d891a062f726cec4f50431366e22d88f69b33024c0dd40c3801e005c0614d958076030c00e8134909f078c0f287e719021f6a307c84f0c1d04f609e82c49b1313d410b45818b3616026c3c2d5118935fe16082bf028e081a421c63f0c8609ac6bf82c49083210449288429aff06ac1834d7b89d614b26b7c1e103ca0afa6aec4f5141d2bfe275852e8aa3154457f4d598c96192408381349aa700ec09a4d5183ca15fc24e4841884e24944204d4d84c20b026a4c149083135062ba85aa9643106459084129a07024410c46a59a06056436b86a485eb17bc17a4d3988c63252699c2fb042d347e1c18a9e9a3b052c1624c5998b211da685c4291131027e04f8b09155a0a0457149cf809e34b44e7806c99e32a7c2ea8aa2964305141f64165803a05945904ced888610fc0b683ea80d7342c0354ceb897e32fa60bc04f182e35f2673c1070299338618281ba924b10a421789248ecf00ac3b34cdf822606ea661c14b058533066c386aa996f00ac0178a0692bf29545d08383170d144e28986ae83fb131c0fe46a38226257a1f2c02f07ca35b20ccc15b0d46339a0bfc17f03320602031cc7d00c615541bb4ca380be0822467c83711d20b3c4674c9387820d5a61dc3c1018525ee0458c3a92ab2f941624911906e2464211891090e720dc214890a852f0a5c390445f88be18aa435c86b10e610a44bd485b90b610a44aa4c8182e60c1a63ec063040d31e6284850b120131a626083650d6f1adc26c486b885e109c435495f85fa09ca42fc95f10bd316e008801700f9015602b8055058927fe00789fe98a30b544524c4585b22282566c281159930ee0c380ba9867022c0c380c2984f0c0410d4c19832a030260bcc3700d9304e00e80ba915f207c21088ae982310b440f43bd877a3012516c10f04e1246e516806c8a1f22cc47e850f1235095e0808256981f005c10c4c0d8952354237ac02f0de90dc62e083708d830724360471f894e1c7a603c27f1b29)))) (q (q (ReplayFast.packedGroup 6 0x12725afc6ad08fe35aa5acc6671bc923fe416842f11fd133626685bd06f50e7e2de841686770fd419d4357873e1aea1aacbe517ad0d461ab835106a92b9606b8dc2950307042278476947f172468e4a398bb6169227dcddf18c90f6604b84fb043104a62bd83ec80cb0eac1d983b100ca04a45b384a106fa2d9455a8b5f18ee31c424784b716d62b8c2e9874b0d621ab43a0866f09be141c5e283f318862d8a094ca81156901961d883b307560194009801d06ba123409483d9147d0d8614486f482530eac032801306ae0df41b089c115c62d8c5b3815107ea04a2032cded06c20eac4e08a3900ca0df4571815102522d9a034c4b30b5901961b080650756270408d84ff01360d546e2835700d22b945b681511be128e66f78a3907622d626f8c385025137be1d98b649bdb28e41d883b307ea2d8c5b28b5997aa2d7a51cc3ab07620ecc24b848f06ba004451c83f5147f2d945af8b5d16c528e65b3836102a20eac247835506fa27045718129894200b41128bc30d661d9c34c8681014a01bc004812886c30eac08d83b1076628e451f8a3b06fa0eac4e08039070e2b8c5b38b59177a12a425f809f16d62f8c2e986b10d5a1d0433783610b2928fe51d8039177a10045b54a3d8aea2f5251cc35519aa0d5c2468a3f147200441a88b5d14790666228819883f302ec0fc8936843b085406d821c9bd7123424b85ac9bd325fc5e84cc588e6331269ec56b020634f20cdc2fd04e903be1c38d2a81d303a40cd80ee8b5f19540ad84510b5d1c462e182c3058a0984177443988ee1c4421c4c0f840a080c2498c0e9bcf026c6674d99842a02446cc4de585c616fc2f34c21837a30826f1c64308560b0a673cce70375378611d8246961b078c5864ddf8d2e24fa66fc3350286337c2df82c086b3011425b83589bbb12a45f5874a9bb7130426c4dd9911611744b24d4d83b602143354b13808a2c4a353c1d90d4d2e9e00b8d4c826319542848ba702610f8e08183fb0ad60f8a295c4af0a5502f61dd803f0179330666081ea9baf16f42094dd5866e154c3264171854604da0b6c17102d937462b386650cc216926e6c4b30aa1372e1498bd69b8b12cc1aa4dab9b560d720b6c16d004511a618d84689b87152435d4db981ae0f526dac04306b536be18b82449b5700e41c44da380720d726d0c4ed09de10fa6cbc5630c99365633285669b1719942de85de9a4303d460c405980b234826acc019026935460c98291026d353600880789a7f023c05f4d39844e092203dc05900f534861c3807c99d317641c284de999b13941c94cc3804e01b210ecd89043a1aea63ec5970b3a1542620c3350b7e193261dc30319d130d62558d208af715ec2bc864c97a315cc2b8864c979f17e41834693837a1a4a5e6c0cf18692eae2dd85b909392e9e317860a964314f42af45f38bee17cc31e8abb0b3a2c841b785f496a7197c315436b86d633e259fc1cf0c52065a20cc597157501ce330856680e316f420c400180e60004038437386e6368459bc4cd0c992c76246835a962712dc1ad4b0d83c208ea553c32f0a8608be69f822e8a3700c40f6851b024d2a3624584930a592a060218356935f13b429649558c7e18cc2b348f982961c1434b843d12a91d8e3f883cb0e0e1b1a098c65b0ec62eaa095c131000604aa474c5c31a9916d62a185b490c700ac389474b89522f32367c5f71a71168e2e48cc2887b134463e43e183ba1b3a19dc10307c102de19b8ccc80c70cec6d580b700c6190c62d801b007201f402c8dae881f15542a48246816f018c1c3833b1b560c5c05b81218eae04563828a76816f02dc6118063067636ac1c3874b00ee01d418b80f301f2373c08a834d024215142a3831b11f2103c32182a51aa2104c53b412191d224dc420411598460e1c6d5843d0b4618fc31b86431ade0c443828dc7063618ac4208115088e048221ecc231b56091c21e85a386ba123c2d1831b062223e46dc443d8aa6153c31f863710c6168c18d843d0c55254e1128ad48e97158c19d8dab09fe1d2a431c6431ade0afc130849c8e970c5c3a5485595162ccc10f8aec903b004c00c807c8d432bdc1108b3e8677218c2a580630856090c3218dbf1b8629da090cbad1036215419d86e70d4226bc40e80a9024124de53a8a811542087c583486392a60c5c3218dbf126e111c43144f389e60e82503cb0d140e2a924a9c31712a5006e00a801b00f9254e6e8831712a527ee02c837692a7190c4a98dbf05da018c145805506ee368a4a9c31713f521664a9842910b127ee3218625151a27ea444c889089e2542546c06305162d4c03b84eb0c860b8416281ab036603d447484af0a5e0ee404c8dc5176523e601a8d5890a312bc62b442b80ae374a05bc0f500c7190c6df885f04ce018c2b18a8d04ce02dc61185470a960e2463e894500c6090c3218dbf0ac6038c32182c30eae0df42a582770622189c6c4884111f210ac4fb406384ce090c32180b704ce36fc1768aa70a8e251442880631b452a9e32180b704ce36fc2a58547128a0e241218c7d10a321441764a8d9b5618fc31b840f0c552a0653a8b4e90a3190c42844cb89960812513c6591882157a431c2c70ebe2152133cc2304cd10ae56a822314d5099e4318dab04ce289c453842b1169289e18b88e9016e29d4431831711d2289a53aca750442) (ReplayFast.packedGroup 6 0x72c0b380c9065e056c22780ed0f861f1c3b8830d0612150c3e687c11776194c4b085ed079a306c38b843918b213943938587023903b60e58167014605f465d40cf814204f40b3832f0ee61e043b7877d0382033c2a18dc30f0e056c227877701da0c34184878b0ef22eec32989610bda0f3460d87170872316428685050e4e04762c28acd071e048c08e84c30d4d03b65ff877e814304f40ae80a10f660bc4301832504ee059c0ea80ed04161e443b8817a81db059c36e87f101da1b1a0aec13d02ce1dcc3c087770382056410587f10d8e1b0c38e86d7195218b470084768143059c064813d02ba057c050879b0fca1f1c32e8cac8143059c0e487910f8a056432e8cef17fe2f9c62986e70dc2113c05086910e0e06dc34786ea8393059c1058bc90fe2028c0db8c7f0f2d057e0b383170f661e845f287cc82bb04f417881670f6605743c987b70f82028c5e4415d85e20c743d1816703ca077c0f181c8827b059c0f281df03c604f41858319062a05743e687e303921f5a0aec13d062a0c2c0af8315061605dc3d6816703ca077c0f1815d0f8e1f440e4c20b186905760b380ed0d8e1fc410587a281db059c2a185ef0ca6072c064832f0e3a1a443838a1908ee334407683cb0b6a1164013804f070205740e484090e561b2434741c997e60da42618aa682bb0d24043816703aa1bdc3788689001a1bf4057815d1a9e1b64654415f82ce0cbc0f281e10f021ddc3be87790a86194c2f7820b0fe21b1c36186c50e0e1b5c31885b505ea09443bd8a3f039904f62c48167027a1e043bf8cef17fe1b9c38383cb0716057c3c1878a82bf059c18986cf0efa1ddc17c8786827b1bbc37d81670192077c0f1865d17ce026c09e87f90f8e32ac3f78527126d04f60b3865d17ce33bc37386910dd6009c37081b70e0e2ffc2a183cb0b6a1fc45e683af010e04f421a868e827b0e04027834919de1ba432e81cb02ce032419781d50e5610245f986f70de2003437e8d4f02be112409e81c90fb11bee0b387e50fd60c4c3ed87c504161d8c3f8838b0d861b3c36b8ca10fcd1bbe0b386530f5e33bc5ff8be70dce1b8422c8455089a1a4438381b70dd6009c3fa868f879616d43f88bcd0702353c37f86fb0d061bbc6ba842117e51626347879f02ce1fdc3c487ff0ca61fb43f4830b062a1f2c3f087d50bde082c3f886c30e9e16243fd47ed8fee1e246ff87fe8f13059c18c83130fd21f843e58cef04161fb2347c7890fee1a3c3ff8d391c061fa269cc167061a1f2c3f08be581462f92347c68f01461f2a030cd910bbd0176030805c983b116460e4cad8146343a61acb3115b609e41a08b32966f058c0cb485b8a7a216a06fc0df004510e60ad81c10871187e20987050b8209c226fc4590c3d13760218d2288f3137c23c84dc8fbf00a46c744c989922cda308ccad0c2111ee304847a824b04943ef4bdd8ada30d2566c1e503be07841448acc8c1b008400a81388b13162422a860c97b704042b683e0961b16f433b49a9936237a2134c16b04d115361518c6c8337044c0cd40bd894a26a2047c08f017914ae1dc852a883316e420c43578a9a0d5a06ec22702ce03724e7c4f517b91f3e1c189ce8f6f059c3e7820b0f81035e06b86ba828307940f0813f02821eac51f87b68f77115c3ef413d82ce0cbc0f281e10cba33bc37386e1033e04f439347a79a72059a155c45d089a1e720e4c6e1036e1b9c19780c903921d64155819e8f0b059c1138244827b16c409e4693837e32ba19cc20b0f59099e0b3822717b50736204878482cf1e9c0ef81e306721a4c3ba824101aa2c343d187af0f7614dc31f81cd02ce0dc42858a750a121ec407a80b90f7e099c18e41679b86059c3dc878f089e2ffa349c23d0ee90ce619c87a71bee1ecc3d780cb047e1eec32c853d1bce0c643d180e303be007c0f1801501761e3c53a86929bcf1eec3d187b30922126429687bf1bf214246f343398f4e381c2ac833901c60932703ce0701961eec32e81df03c61e8c5ff8d0f1956026c3d889370a4e1efc22a87b49c0f37dc3d94b9d973a2c0c1108b4a8f0711543c14bcf979e0c72702cae315da09ec5564e0397fe115c3fd4e0188ae1e0a6ffcbff08aa1fea0b3c1e503c6059a6fec1cd144d37ee031831c9bf3077c0f189370f4537de07085551619194632885090c15370e0b98dc29beb153c11d4df3996a17942df82e6988f082c29f8c470ab909a613483069be319946314def8462091a6f6c4c1094a136a6f2c6430c6e177a6efc5bb09a530d613f8c349b8707940f185ff060d158632d85609ae71c244da4cb58cca177a488c65f1969122648884888da31b44356433d838a0cf215fc5bf057d34060eb84a909ca34040f74d6b805612a45f581ea83ff131c0ff4d1d86720932075c1cb01d530a6159820882fb30a40be4be584162f266688bc90fe104ee5058be5022604ea30fc507144d185e30f86170c9933862d085e498b307042278c5888b7112c22d84531129307e22e81c1183d30ae22c8453121d27ee2a489fa918f0b5416588c686df0dbc615839e89d713ac276864c9203115448048bf85b222fa632c5750b5928c615b8ce0884f109c5184c438cbe179a307c65308ba183a5e2c3d309f52db62468d72822f28fc08b869696d715d41f64b658c8618dc2f3435781b60d5a5b1c5970b3a)) (q (ReplayFast.packedGroup 6 0x49c1ba89d3080e0fcc4f481a913da18e423986450ba6177c4b84069824e0dd44e9834700d20fa44c2898f06d2270c0ee89e903e62fd427441f98c7206a432285df00d227a44f685d3118a05c44f1847108d2119a0f8c03301ea2fe405f41b997c600bc34241b5898e1c8a0d4c75113c2049c1ba89d3024e05c44f18d4b007212cc62489e906b626241ed83f502060d2c016897f03b20df4034847303920144203838f0dee003449d89c30d36021c14684851395049e4c0864503720b1c31c83c9036a049c0dc81550351049e093899e837326044e681b9067107361a082ec837307340dc86390c8a07c44c7829d0bbd07c60f88151106107c60dc812703e226943a8829d13420fd44c741f1837207c414e89ec83e306d431c8645131e05440d485de839b18e432285830bbd06e62e581b5024e01a431c864513d2177c0f98751039a26840fc815107ea06e20e6c02b197d06e60348846836b0e144f441a980d227a44bf827b10c5049e2398a77024e06a431c86450bc1049e0d489cd036a26043a889e1024e27ca0dac37d1625049e081814f039a00a4034817113c611c4037867f0a2e049c0bb8a08835300f42588649037218e40d4856701f6275a034c1b504ee325c0da806904ee19240dc86390352159c4eb81f1052e03ea0dac27702e2278c636898f036a27b4144899e836b05c44f18627036a09dc25985ad0aee270a192cb6d0e1909ee33d802b009a01ba034c32504f606d44df827702e2278c313806883f305c44f189f3131e0f6c4ea8982836b0f340da827b04fa0ebc4cc41b5879a046c1278277036a19141d781f912fe07ec16289c8871f0dfc1c743cd931e05c44f18193137909ee13d83af84ee07da13dc3af02e2278c1e6862704ee263c141827b132e01a62bb8068879b0f344d2828713150f36141828513250ebe1638645075e18e41e4c5e306710ebe0b88a6913c50e3e20381c90ce2349217cc319049907262038bf2832f12ac13f859282e305c40cb847110fa113c484417183920be41fc819702e2263a17cc9b903930be422386410c7218ac35f81c885f3065c17c843914210be6224847108ae115444e41c9839227444f083e9075d072627f8197039211c423a84391422149c4ed82f91122225444b8435086e14f42c08889061a221c1958475112214f432c8473112606d4322855f19921d0c2d985b70daa226444282f705c6337217cc197087228440e4852709fe11cc2388475089e07044b7896b12ea196429e837111120c344a1832b02b20be41e48ce30816067a17cc47108ea25ac17c87490e0e2b2c2da8813047a24b217cc47108ea25ac29e86590abd06c629e865918f61be42af4197871e276c22381b103520be439f8196871f0f344cf838f088e06c40d482f903e2065a1e6c3cd08aa0f340e48447036206a417c8197017211c42248809089211c423a8905088e06c40d482f9032e026c06583f1089211c447384710632245a1e6c1c9088e06c40d482f9032e02e404d8439084e10e41e6838f0392111c0d881a905f2065c05c809b08ea10d421b845f11c60c2c18c893d12da20544a3827d05ee1b6c3488cd088bf197422f893910ba202a22fc28304fa31cc37386e10d221b545fd845f19a22054189880c88bf25b41898940887311c42268908884f11c423a896b102625e4065831912a20fc632e8d0e879b0be44c7438f85f20e3c3a883cd07fe0fc44c843cd88e611c41e6844d081325bc2108868879b0c6c23983cb981225ca1d7c97d131d0e3e19c86390c8a177a1b4c5690ad615b449589c4867311cc53b43258c7211cc32285e314ed0be60c7888285eb004400e813885572044226880e839311c40e488f7089223ea133c949089a252a128c25108aa11244b4425192ca11344b141f983f2264c4c5827f131907e64db89c704fa26920efc1df08ae36da0efc88d0892222a0eac497091e14ba0e4c1c913ea276c1d78a1f13110736026804f10d907264fa89eb075a276a0bfc29b1b9505f62b28d9682f7147c292849c82bf14842948baa82bb0c54123415b8066335a0a0c5a10b32127209ec427024b243421488388247090c3ab40ed887a1c12050c61f028a105200ac01501421efa00ac0150f52059c1138dae81431e340b380150f52089c050878f062a0912050c775038605043d18167019200543d4832f0146028418486a50f5902860bb86030f5e0c8c2d78dc30f71005600a82c703ca07843c682d905961ef415f87aa802b005405081670f0a0d0418587a3067203b200ac01f002a02ec0508167044e07940ef87750f461e3c12280a3068229ac547827f150904762fb845e819f2f0c35586ad176e19bc3aa82a7019d03b60f281df03c62cbc56a827f167102863d380ed04ee028424d866514062fa2076c277093612442d540a184ce0282067cd3109b502860b380cf0192028409e85890922007c0f18015023a03b43c887970f2a19745ff8cab1b860aac3cc87a10a4e0c440fc40ed8396059c0768123014632ec29a871b0dca2eec67787eb0fb617e442740ed889e03b45ff87c4823b007c09e80150176033c05081df03c6072c08e87910f2a370c186879d0f4229d44b0411d8396059c08e8123014632ec34685350d3a1c6c5dd815b0fba1f8c5e483170f6e1eec092817e82b7370c18687fc82471f0c6e187c8823b) (q (ReplayFast.packedGroup 6 0x95c57643db840a0f6c6bf4257941e124c69a808d01c600fc1f082570a0a00ac37e45058eae290a12bca53009e095a1f0c1e31afe0f6c381425783c62df42908dbd1766212a111c37d007e308c0918b1d141d048e0918219967a088457941238246088437786ba82471aec1c18b4c804b19943308633048609042ac80e30432308c38b80250246088c503843909121a6c5398027182e127c2518b110536169c5bc4223928a18ec071822317162be452484a5196e178c1768b5b054e0bbc4d38277171e1c9c5f84223960e038c52a869b1741048e01287171846090412186610cca08642ac80e3024610e42448257044611d45388c1714ba0a64177422381c6088a12bc4a9044a1bda091c9450c76086407183d902461cac5368af714422bc425080270692139404385e315c207742618acf05da0a9c17789a704ee0a642828afb15560c8c2b6825702020bc436683e10ce612e402382068e5718ec071822513fa178c0158a8705da0a9c17789a704ee2a5c6de87278012301a091c9450432048c1a3863b160a128425f83d915fa13942f18ae305de269c13b82990a0a2c24556832305e22f6a37fca250dfe2c12091c22501c60bbc13b8a01009e36f2012c717128a308c12082430c6a18ec33086650432156407180250e4e281c21c848902460b0434d8a73004e305c24f84a3157e2c42091cc2302451c9e0718c230e562514393472b96ea2bbc5228b830d37129465b8c16804b1c5c4a28c230482090c31a863b0cc2199410c855901c61a6c21c848902460b0411184750dee29c460b802514ba042c14881388447089411180270dfa2b72091c66502451a2614886888def088401586f68d372514611869b0e4f268c2f1c2fb0bc60eba38bc241048618ec33280f901e61c2e38581208d8f2764363470f886e0c8a385cc230e16148449b470b85da1c1e0a58a768243308c090869a8dff009c37ec4a1182d1bee24584950b491bde60b8a828433086437b8c23160d1bde37586f198461a7451286ef87062c12375cc230db908660f389370432257c374c1e7044a1a7468f8a008dbb24dc10cc37d18b608642468c568db702c419146d98006096a367cbb305d91b2619383230516056a363cc5b176618b235fc2851b791aee51a822114491a9e510822114651a9616787aa8d3b2bcc1128a908247090c09182ed0d1d1a6e5768a8b044a2dfa1adc6650bbe191c33285df1b1618f41ad42d7904620a416b88388d1f27dc347822312a51a3e535822114f91a3630c84ed0a6517fe6c080008a0b073c18783ae850f1414143828515911636385858c8bf7024c6134491864e124419145e3839e0c8a2afc1cf030e02d4069855e8b270c1c2fd85e28a5317ec18345218b260eba24ccbab0bbd12461458306860713e4181415b8bfe3202019c03312f6056a131c5290a42170a059c0b30172008c191816b04c50fae24c84910a59053600b814c86070c0c10b437386e60faa344c307064519fe1cc86ba86ab0d5434b467180b6080a326cced07cd192628e86610c8b148c30c86418b8606ea31cc31f04d62dda318cdfb064518b616182c50c570a2c177461f9bca2d940a082e68c2f197c19c45fd8a96089c0b383370cca2eac0dd45f5859e234a2f6c27b0411171615981ba81432fdc050426384c60c1a210ccc50b8a12720b8c171106210844a74171885205c22f1c5fd0939178608883ea8b87171c2e1849c8b6f05b422145b58cbe089c0b385db071e2d8a2d9cbbd0bc916be2ed85dd0375053600e814c86030c04049899a8b270c040d445898c3218840dd4587941e12345fe447188e206a22c2c0631af5031606285328af733c454543e987e20fa429940bb8c7a2442045c08b017515ce2678c288ae31324296455f8412058c5d981a88a2f18f431985e08a1b120426c4505850e2ab227bc2831a5113ae0a681a889932eac0f943c3807e0f0c05f44c786d21272261c04d0982360a25ac6770bca12b45d5449b82c606a2242c0f701e206a223bc4b318c911d623a8a73094229c223ac4a509522a92239c5f50c5511060b6844088e3043c0a6428785060a1c5844469895612d2233c93310920b3c498445f829210520dcc225037110e621c845f152a087c5a0445f8442089453f444f89ee0ea20bac5f702e90e6e0b6839b013109e6227828304f22ad2227cab704fa2d5a21cca6d15f2088c56b443782de05ac011422b8a7e08aa21ac1cf052d017e06e823a80b7017c02d81a8884f128c5da41838266060c0d44145882e051409c4035806a04ca205c093035105f61d283a309ee110208bc4ad1b2237ac2b8857302fa14b2068c5bd0bcd01a62e4814b11f2045c01180d102de06a202ec06900b9056e034815a880f01a4264417d80d205f21f8c06909d504a6034812887d301a430b43db80d228c21e6c06919cd0f260348cd8875f01a46cc438f80d237521bac06919bd0dce034857a86d301a45e8435b80d20dca19cc0691881034e03480d2853b01a467b429780d233f2088c069022102de03480b680a701a4029427b80d224a20fcc069175d07ce0348c14826701a4099410780d2041a084c069021106ee034864c835301a40dd41718836215a093c70f085210844834069824e05c44f180390e5e05c44f181f9076e06a44f689eb13b6129c27281f300d227820f9c1a913da) (ReplayFast.packedGroup 6 0xbc41f0c86110f90bc62248455122d0b160d580991765094e19a8bb3004606a408982c4830712b41294003827a060c17880030a3e12d4199c7b508521e32178c00303060b4609e85250a3e149c17882d0822f0a6c08b42f18536346408b41838666000c17884af0a6613bc572813d0cca060c2b1868d034e06ec64d84af0712357c26643db9812244a0b5c09502d6008a0cdc19b08e10f1e083813486df014c2754333943e000a178c0030a4604f428e862505a319946c583bd09310a5622b84551101077e22d81de84b72d2c10f8b0284af095c43d845310f9095e22b8d9a80bb003c111805c84ab09ac18f425386d21692111cc330341016601c80588307000c0c1821980ee35520ffc7af0f1a0b6c3de416b82c605ac19141db8132058c0b783228307000c2578d4482e70cd42b285630a3a1912012c3330351000e0128241027a19942b38d5d0a8e15145f480b3007a000c21e8243030605cc0c381da82e705cc0ca831e83b7090c0018241087a00f401280b3027a19945f485670a8a151c6ae8183064e06562ef829b16c9060e01f863f030602e40ca8bbd16a5060e031863102e606ac17e82c51392179a0b9c63f01ee121402e830706f607940a5861e80d700ac0354123831e1a2419340b38c76192c2b340ab89821adc3aa40898eae168c53b403d8c6a0f1a012cc23126e00f44a280250a92151431b8643000609040f18d9d002e0ddc6d4813d0bbe12cc1b7403d804a000c1c389fa804b159c332813c800700945c38c23000603d4012895f0ab2038c12b8a54804b308c01285670482000c6ae80f701e203d42a3864b0c7e2ec41218559024600f435386a1094202ac0f084cb1ba60a9c0a3800f008e005c02d80b315ae076c273855f186618c417882fd02e62b845918af1069202241e08af503fe086436586d9030508661d587390a22115422e86a883070bf457082f101ee03c4365866b04aa040413b8183155507fe2b4856d18aa12cc57d40b383c212840718221005601b4059855f186619f43018b6f07561cf44d68b3a815700942b382410006357401e86a1094203d4353812301ee03c4325855901c602ac56784c3005216a455540ab8942088401584c3162900f600180f5004a159c1208d5d024603dc07885470a8a192c3218bb1048615640ff81e10996374c0a3800f002e006402d80ab0d7600f42af8c330c620eac17e81731afe038c11184bf068e2b6c571821901c6088c56c84a10e72144430186be843319b44328d2d0ad215bc20283ef160102ae12080250ace02ac00141ff9aba048c07b80f10c96038c05584a10d76088c0ff84c31afa00a43968bb70eaa0a9c2f18aad053227220ffc22315a102ae6ae8672807b0eec60240039846000c055895f004a159c120855901c600f45c58a9514922be421c8027094a367426180171ba62c7a01ec0030156257c0d08945004a159c2a2864b0c7e090c120855901c600f42658dd3002e034c6ce8489140e1a6c53980270c620c1c12e826b064e2f1c24f8c16807b0d1c4af8ba1007a1224027869b14e62b4c56f80271986130c3e78679094610145db8d4d16221d5407e8d79054e2c2c082810315d20a54557403d92be00f2055c003004a159c120855901c602ac61182190872367400b8dd304a612840ff8a6d14f214144fe41ff8942089451081ff159d094e549822515ed08662ac8003184602ac071821908ea2a7c53785871401086611286fe83ff009c26140ab8dd21bc2001c003170e308c49b8241004a159c2a280030dd6308c2158559007b3674041834715422c1c5d08b2b03ae12940178d3300a235f45b4872d0e6e2edc33586b503fe094c38940038006308c34e4003807a090401285670c86086461185e70dba24dc01c8c230b96090421580f301f2151c2a2864b0c86090c2ac80e303c636746c48083003a024c17881a9196a187c0a084b3054e0abc09c835d093a0eac2b4832702ee000c23a8a9f097e135c3968bb703fe29ea001c225160a128425f84d70e5a1cd436586870156000c016825b1551086612080250ace090c07980f90c961c2a01ec0250ace018c3218243007a179c17381218e0a049a01ec06305de0482012c2430482156431a86330c761984332802501ea08641f082d107b600f457c43db94922e2c4af80f701e2038c01584a509862c7c0f085ff090a00fc29080b285a30f845ba82d107b6308c57c43db94922e2c4af80f701e2038c01584a509862c7c01f83db0166121433882b717660c1c36d43db941e34d424983da87c3038c52a8c2312be095e5d08b07044712942c34219804a03d4332863b0c6a090c12085590446308c12b82188167038c0c38c33064e02cc13b804717e1088e2ac8241048618d431d86610cca009407a825704460f8461185a70d7f038c4f886bf0ce62ab42508029182d1afe11084a90b0e2d32339cb4d04422c122ffc2b105d90f8612b822301ee03c407183e10b4e308c2f1cb0515da128425f85ff029e2ab42d4c18f020e354a2d3cc230d750b463d787bd1ade0b443d543e1844212a41f0804f0b0e2cd435f8bf116aa09dc2d443e183ce1aea12bc22301ee03c41f082568b0f00ac60b43e1811a078c07b80f1007e1b3c2904257941e124c2c38d35011a038c1ed803f07c21d5c12b8b1915d62dcc52084a90a0b00ac26142578b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x62600180f301f201d403b811500e20bbc1738149012e16fc0c48abb0445025e04b8def04a506263098188844703d407980f900ee0f2403a8321076e2cda0c4c4eb02d70c1c134826a80e3045403b807501f203cc03882ed02d6052c34b814903520444135416b94ee01c614c811500ee01d407c80f301ea000c02c82e1048e089c67c816702d616f46eb80711a9206ac04b822303f2062415a8b3683f316f4031865f0be606ea0c4c4eb092105ae0018247044e059c67c82e1053201dc03a80f901e603d40fc816b061e062459b8461186205341de41f9844e059c4b38095044606a40a683a482d7000c12382e100ee01d407c80f302d60c44031865f186208ec2a281f882d7089c0b38cf905c205ac19181a906de053408883b71a1228341dec223075102560b68094822b01dc07980f50006045417782e70292091c1de85bf15750ef6120831f0c020b120a4c1e103ca28fc1de411582920bb402c811482bb2c1454f82251741052614c80f300b20f4403b807501f203d400182c70292057418d822702ce2cdc22380030ebe11ac42c853d1052071c2148a27124214244ab446b929a10a44294445926e22ba0a4c077000601640a481e3048e049c2de8d4904222aec191414981e601dc07a8571035602642228333029111162b881ab05c203cc0a1807501f203d41b780210222111423584eb16a61242235c00308de188c031861b048e148c11d4445878a0d346f284eb09fa111424c865f08d515c607c80f3035201dc03a857103c215cc55d80ec8ae3000c0798de51bc111c657e83b1160d0c062558ba8856b10ec1db83a08447124c61e8df4828701dc03a80f901ea000c02c82b5048e089c0b381431bde13c411a82230ae20bba111c003048e089c0b3830082870ad40018247044e059c0c4807500ee000c123822702ce058c07c80f301ea11c41738143056208ec31f822302722cfa238c22702ce01dc03a80f901ea000c180c29906362cdc1df8530856b01dc07c80f300060164123822702ce11c46f784f1046a15c418081a9044e059c17686cf056a084419144718006091c113816700ee01d407c80f301ea190417682ef0c7612bc1dc8471058a17fa320c003048e089c0b38de509d608ec2b98abb01da12422b8cddf095e15c231dc4af1b5507ce2c381f28c6f0914641824c8c67000c1234613855e0bf40d4460184222eca2ffc1a9044e059c15a80ec881f103c6d442b58b120ad415981a9060208ea129c5bf04a5061e0c68187035117d65e2843c866b0cd41f78ce485a7231445e82d310450fbe08783ee8bdb16fc2ef45e3904a0b2441445a98c3a07e22d3c90f085220ea2c3c2011bbd16165ae849717a9044e6d28577004b044c087802504dd034606881268adf0b2c468455f916a311440f444f889e2c8c19c454998a2207a1a9cded094a0d4a16bc2d70a920b6c6c34549917e23aa2a3c61705cd151630a84ea8a470ce42f6405580aa0b9a27ac4f909ea16ba282c3350c810e8e1d188ec872f0e5c1bd44eb8c7a18cc2ef44d7905e232c16788e082e7005403c81730939090e32f8242899b123c29643d58aa20f52265c601016512fe0098c3e893f098c24dc0630b1112263a086f282f706cc388817a88e3000c2c2445b807e324a22bc577136505ee0bd800300290e9e21d83b7091a0e9c00e848f07d902ce0fd80b28893000c122443987f634f221ac53d1bf910ae1128ddc84bf35bc12f4287850e343208cc577023110862498017040d107648688e305b620c220bcd6f0e050fbe08981a887af288c41843a38bea20ea1bbc149082d0d6e67f8dd908aa115c4474297884206ea08cc575023109ee188827484872eac24c86130375025604a83a280b7016c1034241864e10d418f4223864e0c7c5bc82af052d069e4228459107d06260e780f300ea01dc24d417380ae377a02ec1cf017203ea001c003103e249402e80030cee16f44574117979e0c9a076c1630e1d034e452881f059e228a059c9b104f50176121805d0cc2000c3d180b305de0bb403181730acd02ce00187a30166272403186611b7e10642b385bb18cd02ce2df8abb083218542ce8c550c2d017612180ed00ba090c0c480030f461994193829b0446177c28f85251755017602e885f0cca02cc0c480b9034e25140d080d314b60174120807106ee159c08b835a8483000c457418984860624076c2ef05160bb402e824101da10720cac3491a0106260c4805d1b8a0f720c4c05d193502ce02e80030f46090c62d819501660bbc176828b0072276436786c71a0e1c440bd803c8167065402e8c5b01ea03e412182410cca00e403e83ef0ace02cc6ce805303121b241eb846b078906260b4818907ae0f121f7c05d10a10f5e2b38be91645088e332832705360f5a0cac05d19a903b60768a3e80bb0174001884080d30ee46c6405d8cca01a402e8567007a25542a286650486090465a8195096616b42bb832716f2073c5078945139d017603482231a6e045c02e422380d20a6c02ec389095e199400187a3048632d424c863d0c8e13c428f84ef15ca1334007805d0446073c24840698cca000c3d18243048203e403a807700b20fbc2b3803d016615142a381951ba6187c03488ae87df1e8c1f78d37022e37ca1f7c4af0cca0a6c24c851f1b5509ae04a802284cb099413582e685e3) (ReplayFast.packedGroup 6 0x118c1ae40c589da0312033c00900ce146a108c01d0022084402f45a7896625da0a7c0bd029e169a2dac28f03ed169e33d8000864b12b44d78d7b0b5e0c921dcc4ef095e0ee429745958a260a922c7c5890a55163625084d9194e2f7a2c5c4e709ca2d1a246c04d0add1086254842088e7124c2468cd308e5161e617824a8b070bbc2f682e68afb2fdc684857c80ff000c03f41b9844a2bb2042cb33151602140dc457380fe02522b8c02f03d515be0158d608827114465741498292104a1efc06d186e0f7a2abcac517460a245824555923e10a441e445f965629546e08b0687d72a3425783eb146e164a1f0c3e108bd0abe5848ba5044a2a8a049c2af012606a22a9c2251655154618c80548a9321e40ac88d683732dfc54581b915d915165a88221161114ee2598db488db07ec4d883f101bf188430c85890472037a182c2390b89024e049830508da05ea13cc2791c09144e1a080548947128c2894539894a128c2508b1081f703ec06a805484f714c40ea827a86cf12bc1b3430183da36ec1804525960a2e841108b4c8a27174c2c54297852e1c62226c8b1089a22da237c3ab08dd028638280a089eb21c4423426784ce116427a450f94de2a8c1448a6289f30d0400d438f8b8e0e3a27ac267089625621eac2b703510aae15584590896205a1b6c36d07a904be08183f9025d033e25280ce89e71a04004806e8427154c2c340d981b2084a275c01500061fca0edc01703b5133629c853b0e450b0616282c082ab054c0aa8a1487cf36b41f383ed147e08dc08842038c6a080a224cb8107ef175c2ec8ba2838f071c22443e187c2100c1fb8ac089972e7c2e98b9a805b132c016803114dd132e556802f14c5117e1f08b9707f62b0a1f0c9f9159105162e08144821b043422f40db8046036c33f4295852a0f8206fc4cb0375036e06d80de899702cc2ab44c78ba637221dac4c119810b962658206852f1c041da420585ca006a101c63d0c86191c14b4025804a09c20bac205016617e40fd89b1040a080c33880b3002e00640ba44bf8026007450d8bb883df13940f74499920223da169c04d09820b4a205c091081511f61108ab288ef2934357446b8026304a231c01306e50bf617e82bc88c3199400180150b2e167463142c583660b12224c1cb03822002169cc3909b107be2548beb03dd04a61ae8013025109a613482d286df0dbc68b442587662a2a210c51303d510560468bee882722cc45b8507115110465218151156d0b7e16f86d103d90f6e478850911e5016e059805a87a310442f04183822a060a1dec4e708550e961a28303037508ee148895c8427084c11d4095812a28aa19fc36715fe08ea10bc8630d720d92070c55501c208ea068c23100aa0c2410b84210429025609e80d101290b661188c0e801f003c6ac42cd80aa093406a823a84eb063c135c1150269086e1f78274826b00ec2c6813501e203dc083417f8b2a11f42c74095812a04f2098cb210df22b2a04ac095026221cc2f285830b3e049c2d385bd0a12179c333817f106220a422a8611067d05fe214817f07ad04c604a85e50b06167c09388730b7a179c33385a70262086c414410981e2042204ac095027909a61348839059a2092134c2d90add091623c8cbd10c5025615a8a2b012a03465868126812b17940688583012a0e841348837105220ec19f86e30dca1d3c3a2824484d30b5410dc42911c5034632f80d0812b17942c183a104d60e8443984290bca160c10d8269012a0e94284890e874b16f42f28a4502a22ae423b8c71069e051204ac5e5012a36421d0c66701a10dbe46385e2866f0234190c2351b390ad64118429118509ae41b8829026220ea134c17102620f6a06bc55101ad04c663986e30e9e04c20f9c1f31181091e34b893f082610542678ca2822b0cc408a424595ce18bc32842238bca217a10dc21b105610a4477421b885a109441841f390560b2c464418981aa340a0bdc3ef04e505ce2a488a0829331e4287401b8036045619b80558c66091200dc05500fe03e440e8c5b003600e462b8023091a014c08a82ed13b201fc001824701e6006c36385fb1971045602a807f01f2316c00d881d0072008c0298c57096612344ec8003048e03cc6f285fb0475025e2fc8616812b125c266407196ce09f4582405580e2016404a8003048a01544d3409580e2269c123807100b212cc2ee85db044e059c04a84f5046a37bc26984c6812b01c4259824d044e059c07980951bea08ec31f8553185e187c42185b502820c7a04ac0710bb6177402c84b3049a089c0b3807503f6373c4d4809505ce07cc2d64095853601c202ac5db007212cc03c80950b3215dc02a409580f2015c25f80dd002a30bc2d7823b09f205ca038c07105de37cc04a4071812a045401e809705da01c45d38015007201e45d980570c5904560388059012e02541228563097e2e9c08a8039095e01e406e8057047613c410d83110a6504562b2856305da2e9c00a85250a3e11242e18505187604540a1c057007201e208ac23b09a605ea04bc0950cca025c03880590c7618da04bc071002a0934332834d07ba147c24c4095849a01c602c800301e603e403a80770286045403882ef05ce052404b8189048e33e404a81a905620abc11d8df5044618fc279831f063a118c5a9422382b605ac1d0863f1b71)) (q (ReplayFast.packedGroup 6 0x4d60c889e70269058e5c983ad17350586080856d12b5056e1d589c11609055e35887410d6600c4144856b0676120a06dc0db153d02662f88098803f007c0cd4089835a02220a5c1a302950176011805c81b3153c06c41478006051a0a6c3310749052e0d983d0828f051c27c8147004626ac1114147810a01541b384f1010a051c65981e3046a02542578a370b12127c5d582ec828f13c40c48cb306ce02140998235012a0b9c17785bf0b12050602e83268267021402a40d7895e0ee406b4069895e01a2090c25b153904462a28ba4820f00ac0188a1481db0e1452540df8862333206dc3b1172502ee5458179156d02de0a382bc8153172c6f6409982c2336a044c1ab035e1482042c341012901de0a88438804713e40114051805e087c6b6402584fe131a011c08900462c6c04480f515160144001802503c613c408a84af0a5a04f45b28242804b009403b80e30112014438a8b7d1a162bb2012c02500a101de04480510e2a2b5459a802f00060df409e85cb0bca3724386862504ee37aa028c08916fe0164011808901ea01dc1be8051184606e45454051951602640718b1b16fa2dc4250805118462bb4042802f07ca0ed43a580870ec6356a04cc3ab16362df45de844900ea2704576408595da00bc11286850e9501d60178352804b0eac10c4023810a29dc07980f91a2a02a403a802517ae0b64104848b092a091c08881e101ea03cc03a807700460fb41cd835c804b34540f080f901e601d403b83ef0046026410484950049026607c814b01321a5a054c0851a2a078407c80f300ea01dc0548055016e0c4418d83c70176036c06f83ef004603b40a581070d2d03b610484950435037e1528bd70c2a16a206dc28f17ae317a05dc08514ed02de03b81f501f203cc68a807700ea021405481e101da06a405b8707041102de04280d1011203d40018a8d0d1e2102054cd1503c203e4079823d068a0c5c18483151a26327417283c709161bec0b68bb907aa1652042c0851a2616fc02a86670bcd021661180f31a2a03d40f080bb015202241188003091602dc1b680db09a2038c6d583ab0109036e267849301be2a3205dc23101f203d411e80b7015201dc03a8dcf1a2a078404480f3000608242df8375029a008c0ed80bb0b1e1a3c6708554817712741ce835c816f01dc03a80f91b9e34540f080f3092a125c2478c9d0412132411e823101da02dc2c9831f0b321792054c0bb046203e413b80a900ea373c68a80f300ee048429180db0cbe125431c8208824301dc07980f904ee02a43908d150a2e18541e4831f05fe09e206dc1e10a46197c0768b79016e009205dc055015301d468a86670b81022616380a907420222054c0f5011208f419882c701f203cc03a80770006048405d831706321c842af826902660c343c68821106e208c40c882702b2082c0a086c304561fc40fd882f066a087406d882d0152297c1418a6682830b1c36b82f3049e09e205dc121011208f40018821107220dc40f883b028209a40ab80bb104d055e41c878d066203e4079807500ee10dc0d4814b083e20ca05dc5090cae14fc2f780ba8283142418a83091032209c105860e824310bc09040bb988e173c05d41218852243206dc21d0046036c1cc82c51bc5041e130875d07cd02663ae8dac811301dc03a80f301f203d404c8089020e07fc16b800310d61d5c6b282c7024220a40a088330b922f5c0a5825f049e06a43ae815702c620d440c85f1191233cc17b41418132101453b41218132048447587570282052c21188e4828302640ff807500ee03e40798d65035205b416b8757058e23a402a814107ce1a5a0a0c09914ed048603b807501e603e407a80990112041c0ff800310d61d5c16382db0242055c0b68163122a21fc2f88c890dc21b5417b824f17ae29da090c0990eae03e40798d650352052c5d6841c820f041c46d88d505b6209a083c1ff05ae000c43587571aca0b1c12e843703520c4415d89191bde056c1608307071617ac1878121028223ac47688e7020e21da0a0c2db0302247448a887f0a12104a090c829107620d440c850908a21a4a083c6570a1211443b040d38a7a160205dc5ef0cae34443a1875b0aba17543054089858e022404cc40b022a0b1c07c80f300ea01dc0838dcf0176034c04c837500450266083840b00aa01d408a80f501f2373c05d80d30402000c6f78077058e03cc090816f016e02640b585930966145a05dc2c70cbe053429180bb06dd048600e840b020e015408a82c701f201d406982010242179418f814106ae0dec27d814b0eba2daa090c12101a5041e205807700ea0b1c07c80f3020e0dd415f82530b46053410881f904c20952108c05500ea103c2f2821104270a4c50541f9858e1794205805500ee01d407c80f3020e094c109819b058e0afc08a85a102f62d94108419b893a30bc06c414d8b7e310a083c40b022a0b1c07c80f300ea0dbc069891103f2041c2dc819a81a70f5c00188cf01a601541d1850908aa0534414843509ae12fe1b58126829b10a41eb4107822a03e4079807500ee000c031859f03f20b340a68023020e0a9418884be88170b1c0f081e50f1a1ebc15f86a4829b053420544838ad6120a2e0cc2d16ca148a057cbe30d661a1c35586ed005e13940438393192202bc21889ee85d70bb418b82ea88c7) (q (ReplayFast.packedGroup 6 0x5562128b7e80330a4c2bb80190b59050e0a984f681e70e1421340c388f617342e884e309c22f2a03ec6750d8a08b203cc07900f902ce0aa8410806b0d040e983170632189464b8085004603cc01a8287161d016e33181e1028608f40e983190c3211b40ba80b3040e016c1318c9d018606820a1c143010907de05280a710e907766b48468811f10fc5a1808e816302c45d9818682f708640bd41c9985612620ddc54705dd062601f8188836b11ac040805e82fb0e040e441738bb6096c2cb859d185d00c62e98031051211a465f86b109021d04274413b85de0b9c2df82b104020902099c4a908d2182423b40e18c12108200fca570c12295200cc0e10aee0a4c35186270c3a189430a81e50966007c2d58023026628b41388bf70afa0e7c009801d00322ef40f183c50422096c5d585bb072e0e22099c293004615dc2d581e5067230bc09940e18c2a038409d861d067215dc2ce81e5185e2d6402a413b81c216742bb8293132a09c2070c2930aee331a05dc577052616aa00fc21f0526189c2bb81e50966007c139826f0276004c00e85ab177a08541e2401f896615dc14981e5003e31542598d950b55007e2bb82930c4e007c08581f7061a0bec259821f0376038412d85ab0bb624dc43a817301762dea070c577061a12cc0f28586803f15dc14982710966087c313861d03ca007c1e280e118aa094a070c577061a12cc0f285870c4e15dc14982710966187430a81e503b9007e00f8293061a0bec25985770d46189c30e861503ca06d4121824b071e038412f849d067213f46a0817c848712cc14986270c3a18542bb81e518aa077619c84730a0906d618681b4803f0c34259801f036b0ab415c82b70369007e18684b30c3a18542bb81e5003e090c0ee85c704ba134a121c1e50aee12cc24e86150c3a007c149830d0c4e092c62a833908e5007e1c7801e843f087c186861d0c6d087e2bb8293037611ac13942078166081a10ac61d0c2a0ce463e844e842315dc0f28dcd164507e61198214837715dc18d8171198d06d62bb81e504b60b0c62a821e83370b34108805482e318942cb859d04c205c20c2c003002a31520b8c25b0b7a197c30a83390b3e093c189859d02e20a7c0c581851ae2066c6188444833716f430681bb175606cc27e8233036905c60cd86270c2a07e432f859f04b616f419c831902e209a4233841b048509a65bd8ab707fe13d20cdc61503f2197c2cf833906260a840cd424f8c2a0c642cb859d0aa2097c0fc824f049a03d404a42618aa2097e1138167185d0596008816484bb3154125425b8c3a18540d4425580722ef2108c21105d9094e00180150ace082c034424f943e11820fdc6650bb6076c2568003002a165c62a81fa82af12ac0ab4247839e03ea115c60907fa065a06dc0db174104764aa8bec81a7089c02ec22b02ce22b445d8831038a000c485842d11de017447b885b097e240a02ec003121620c40e28c870dce1c7421688ef0046091c487865b01aa017443e84bf120610bc0698a81121a13fc09389090cbe17cc08e80950832167461781f8848f20c40e280031216180c64c85090dce034c38e8903183a10b447786e30e9e0dac1e5859b19f60e5420440b9839e008c05c80fa8487090c42682c9108d090e16a82cf125d08d62848a268457238c11e88ba844712a464781ea843f08e4125421d8e260c0210dc57b043608742ea8aed10aa089417d899b16fd08761578b09043e0e345a8421b82ba2c1410f838d1699045608a8462821304540844129822a04a2049c1150125086608a861284230454182420b822a19220a5c1150295016e08a805a841304541b9417b822a05ea0c3c115030d080e08a8522840304542c441ff822a126a0fdc115048500ce08a803283f304542d741f5822a0fa20f1c115090900d608a803483bb045420341db822a0fc20ddc115079906d608a83ae835f04541b441ab822a0a72029c11500a506a608a81ba834704540d4419b850e34ec13c4191822a0c920c4c3bb1a7d00de25b803681130454118830300aa0d0c1a2808900b506060d582fc82f300ac1c28352826b0edc09a405780ae291c0118c4e82df1994641416d84060dda0b5c3850fbd058e1d88be080f3008c03c41618706013c1ef415b868e06d2083cac708fa2ab2082c107155a00a45124099921e236445d8769121501de1e08c1880cb0ab422b4045970a036c54f83ab00ee31c456283b309fe2e6c5de8013007201146e28a3d14a62c140ae837d17320544254810307ea1bd424684f704fa2ca45be8c0b00c901de54f83b301b613fc1d58ba300ee2b140218b9b18ee12dc1d38b0502ba2e641f981050d561ac438487410131041625385708133064c6d980651b2617a40cb40778766036c1d58077013204145c28a53160a0e1c1ac4105894e055c26a409997362e6452983a71b4501de03b840102a20ecc06d83ab17362e644e0843b160a36b41b0810100c901de1fd80db071601dc03283fb020605441b085b5160901de08281dd0ad6129c1a5802707660a040a8876b00ee05843b685010d2a17442e685030c0a0cb435e87090e460f8c64f80990dbe2d842a08728826b0e9c1ae80110026161206dc0db02c6352c5d1815b0952079c1d58ca506fa04d45628557080205ac5298151006211a469484f30d6505ae0b183ab1a41) (ReplayFast.packedGroup 6 0x1d0458b871f1aa22c9a002c11f000a0a6400b4005800a010408f80510a7213040ec84dd00ea174c0128b01160e0d2c1f9856b00c2109c392873309ca1d0457e871f09462c0c28183b711ed01860208025000a0dfc1c28af300b22892012c00500ea174c0288041023e02040318341019e006c49b8091012600ac1c28061004a1cdc5b486b50e962a22049c0c7140102461a0810b04760bec0c58091012609b2040c00500ea174c028817909ba047c0318341019e006c5008a4f14aa00bc3a583f30ad62f743588a3b0e82354438f8a5080eb01440028041023e010c5848081015e112403a40af8682032c00d8a5680eb010c08f804100a20204584800500ea05e452b4081855e04440c78109010101d608f804100a2001458489dd055e2a8c03a837f00b22e22028c11f008b00d400b40058082047c5828ba30956011401a8a1716fa112409d8b9b050a0a441fe8b671a360aa43a687530d961ad40028d62808b010408f80450a4a057404680cf031e2f6404a4045974227945d18b0500a22d9c14884dd02762e641a080cf00360fcc2b58a9f14a61d2c35586b10d5e19b43a0873d02fa01146a88b9b0e3e030c3b2405197422c14255811b04fe07a4358874104562e6c0c9887500a209ac54f405197422c14255827f03d21ac43a0822b17361aac5db856d13ca026c0178051169a02bc11381fd008a056c5c9814b01e5056e09a83b717320fcc47b414b895609fc0f486ab0ada07641a484e5032a133411184c50c0e18145e540af960a2e841ec80af17250146017809b03d21abc39e86b30d0e1aac35e84e70e8e083c0ad8229008a2f7c0288223177e06f434f8c5c82772e8c5be85e508922992098c4a1160d047e15184dd0966010c0ed860d05ea05b4093411589660062079cb0503de2e82074cd9504020f7206cc05501af19a406b40cf85322772065c4c1070a033a063cc23006a006c062ca25044a295200bc5e503bd004600b801100f102fe01f80be813322b404c887d100e21cc0ce80c501320c5c14a40c5824e201c4398099038e032c18680c701b2031449340d990e6026440381c701960c3406382950339031e44d887518061424223835b018e0bc2065c13710fa032c171835481972364439883101962334418811f0596272455b40cb82b20cac497813f123e028c610842d199622ec49a80cb06d624e204cc807002a036441881c303a20c54185831910e6196445688d9121e026419585ef0a12300c4b08447039224241ca89030a7a333c0988cc9024e026c1af85b102ca0d3c6a440d9906210b447740c7991632341c581b11121031643980d91159027601a809480d32cb45848ba3042e295a030c5d301e500d60628061027a08142e5827700d212c42ac82d1006a031c5288b0317360e1412240619782158c2b2809d035e176c0fd8060813b17b44e440698ac60454314856500d212bc1df80e903ea13b42de809c822b18a42b281cd00d212bc1df80e903ea13b42e4809d822a0272074c4af18dd03161a0824d02d2031401083410036051c00181a101f60b340d281cf02760a2c25781710c4218640a58d6701d105c61f58322818b0d0400d814702d205c4318805503420314257825e82e30d040b4801b048d05a601089ba8297015411381670422066a074c2cd0406066a00fc01f14a1035e190856681a71d2c5e18ba081730eac0f840638bca0492010c02100460252010c341017218643108147000605a4031819b000600840ea80b902d207fc0a589df0c52186407485bd095e14bc277864d07c2034a010c0b902d207fc031814b13be18a430c862101d205c417682110b7a008406b87b482e302e4031814700060acc1664169817218840748582829702e4074814b063618842c1414b863202e6001853102960d0405c414b943e000c011814703420d0425789af092103a6312800305360642063c17118560c640b88c2b08a6112c48480d3100e2e340b485f711c619741268055115a19842a580a703520c6c0a58cef1a1e1b9c06386910346061c074818b106206ec53041718756095a0afc1710cbe11942ef815f189907e60b8811c821b08dc21e401d803a04320efc449024900ce0c680330129076e1038cd282b707640ad41c181ea300202fc01100bd05d601f8174812302440fc41ad896635020a5c579029502be1d880ae806703d401940bd90ce02f2094c4591b4d04863298db080a7014c03c40d98382117428482350c5e307a062c2650a51016e47f805b007216ca02dc5e518e202cc4164035806a15642758563095e031402d851d0d1a144c10585fd05d5016e64d80350aca12bc29981db09da01a42b1805b006a308c06284af0a6603642768a1306f201a40908129192a0d0436441298aca12bc2b18128824312bc29983e11b42350c49182510241036601a8565095e14cc0ed80c51b0a28e206bc20907c10316257835d0072025202dc4af06ba00e41c4809d081a045201ac05b0a621ec40ea80d7006a23f446f88f5105a14f40e284ff06e1016e3d884af1aee03141dc852f0a62308c1b38249049a0f4c02d80d9067e0f0c0d688a90c520c6422181df0241087e0468d9e80bf0074046805e801f2d0c0078440842b009c0178a248423197c0af81a8840f04dc0b88dea840312cc2bb818481a7034c02a41d38b7e105a0bac3c10829)))) (q (q (ReplayFast.packedGroup 6 0x156401f8189008e088427381eb08421aac356801f0d7a19bc4bd8d6b1bb6136423c8443075612ec05f8083099602141fb820d04ce1b04155404795662d445a58b4509ca0eb409940218032000c1be81890042116c0028c23020a003402c8045005a1564023804f0a8a2e545cf8a570b160eb46b5404f851211a4357873d00a218240ee804f090e088428883ad168901461c28a50809f0a24070848703b9011e6118105001a016402285591592041c55e8ac309ca0382013c513050d00660228019011a036200cc00d00b20114611802d0ab2002400b82250ae21abc356873d0cde058c00c84d9000a11fc28a83d9157a292c00ec01b008d00661ec800d0ab20114611802d00b2002411285710d5e1cf40b1801701d90036611805b002e28941c28c23000a2ab402d8009002e28940138019008a00b42ac800d003a11c403381350e5a2c041a5810307b22b6c6a6804f009a018a006cc23000a2ab402d8009002e2894013801900b20114016855900ce1cb439b87310dda1cf45ef8adb01120f645688afd03b2013426180ab18d20b4c1a4808709ca0e4400680e701ca04fc2a180ff00a1019e6be8ddb00c72bcc21e8ad080b7308c02d80051559016e02d8061800601da02dcc231606018402284b300b615d40c28dd080b7308c58180590006062457e83ad09ca018402d8045005a156458083f900c6144430180670e5a35f46ed8af30bea2b42033c4331846011437687091a9e0e4c5148adb01062b8c06b8293130d018e39c873b0e1219bc28689b480c3016c02c8045184600b400185591612062457e860909ca0eb4288873b0cde174c23c405b9846016c1c28a2480b7016c1be807a80b7308c1bf8af280b3011401e805916fe016c092816f0a25016e2e5813c80b30b1c2ec86770249015e0028ab6808f005c08d80b30012009c0228c23005a00642ac82d300ae1cd439b86810d6a355c0378001008e029c1b18ad118d62bca02bc0451846156423c85cb00ae17645764057805a002402b800b014e053a02bc11b001215bc3b380a500ce09dc141828702aa30945bd4053808a010c5d182010966365405d40178036005a016c4a50261005e00b802186fa01fa00bc0170756011401e8677024a09542244017808a308c00c85590012005c010815d00160f64044802903b21304002805b005a2c1c57e84a1069213946ed872d0e4615a4022803d000601540a680d7030a0d345e9402d808a15642528225017a2b1a014c55315a10086022855900422c145d0842b09ca0f645c940218042129401783630d5e1ab439e866f1bb6136423f84b90a2a32745954021960e1284010873b0cde35f402c8af280432c1c5f083d915f9005e6118019008a15640048937004200bc582801715b500860108adb169e2d34252836316be10aa010c017160a0ef45d04017802e2c1c2c684b9098232745684017894a15c435786ad0e7a19bc5ef8d7d1bb6005a00dc5130033308c009c23f0026006c00c4013808a004c004802100162102010c013047e2464022801302ba17640924019812a152c022807300260494420815d0ba6349c1574013808a05ba005c1b916fd00260028a630012054c0a88a8b09f22802004c0091546002c2e98a9e8017004c550800514c600245518c2314de11a435986990a1e10040968101151204ac0bb800b0d621d0435586ed02ae2a6c0bf86030c122a7409a8a991b5a10c42378ccc8027001453180091546308c537846902ae2a6c35986990a1e10040968101151215fc07e800b02561ac436987410d561bb4255802909fe00d40228a8b0bae0b7c16e817f0b2206fc32a82a70c06121c138852b03322a641c983ab04f500266118a6f000a298c54f801900420024009402194de0014531827d022a2a22009c0211542001453180290e2600b435586b307ea0ffc37686811a5632c46e28a9b153a280400983ab076e0e143ef8b6b1532001c06f4021800a298c01a8d2f15162a7414183ff001200b200cca6f153e12940028a630052006401a804500422a2c2ec81530506347416f401986fa2a845378a9f094a12cc0028a6300520064544810104fa00b438983f507fe1aac3568a9b153a1b2c33785750c4e351c2d685cb0536136c23c8a8b0902156c0a982df04b2281428d40098052002408080531512015c5008a9f0e2619ec0b5405781de34ac0508a9106fa2a7c1468ceb0bb22a2a016c1e700ae01845008153151600d423a802c80c3054402bc0571a5100b60a1802c80af129454f405381fa040c6bc8a9a805b13e45454029823600b4014803714010146197807c808b015c0018015006a01142568051096a147c6d5805280a300d4028804500c2149c25680571b55018602285650ac6060a02bc03500b20252029c003006a15ca028c0030ae5010e0388ac4808305640cf40258072014a00eca6f160e0ecc5814017970e10f4595400f818a2802002c005001e172c02180170546331c691814514ed005e00b8449001f003c00bc043053207844ef81390356043400e8126801f005c02b812503c2179429d8389185a0a8c26e8c71008604dc2a681db19ea003c17a818f078a06ac1e783a8802f015c04e4005823e00145948b2d0ba6018c0028b29023e2cb42e9804115a200d414c8b2b09ba2c941f9856b09f228bc01580cf14f61d2c11286b117ba) (ReplayFast.packedGroup 6 0x4f42e58011006a038c02a8b05005a05841c28af3000a2b44118893f18160b8408b40058002003c6118a25009a089c004821501c6000e0368679176e0d94582400180060df400a8277000e002c07184a9005607b435986810002006c113842900b9000e0018c110006006c11e8005085a20a2002c0110036001400a8277000e12a400b8509047a0b1c07183290fa61b9c00c806b1076012402583110636209c40c881b008100662168003800a006c11e801504ee001c2548011058e005c00180e311ba229c4158bf10652071419e83db0092012c373831b033e0c442a440058016003c529801b044e005413b800503ce004401a8c1100320344067829b051601a40828a15043a28ec24486b08037144c0084015800a0054009c0f103c200441a085131392004c5e08239064e025c18e4015800a27740f3801101e203dc00a82b5013e0d044e481e50432004c18e4015802a2ca40078a53009a00144ee8ac5000e12a400880e301e203dc00d815100d5006e0f3801d008500560028015133a002a00ac00503ce003c008800701ee03c44ee81050952038c00d8ab1002a007c0f686b30d020544000401f84fa2c5c00ec57702f6044a00dc005133a013400281e7001e2774082801101c6006c03682a70d061cdc6f683411a6100564ce8004800f004401a800f14aa2e840038b2b070a0052003c011006a001c002827713ba2b1c1448ba504fa2da42bb86a300ca043c0f14015802200d4003800504ee2774563827d16d20a245d28ba1001e295401580e3003603c415380f70225001e0028011006a001c13a8ac6800f004401a800f14aa00ac5d084a503da1acc34080e302a20e14000400583ce004401a800f00120014062815d070a003c00481e7002200d400280c5126e0224014804d02ba12941128341042a038c00a801b198609dc153868305d21cdc05440059822001400780110682079c0048215006a0b1c071800b01a61acc340868700da000400380ad003a0ecc50e401d82a22b1a008c095001f13e400780231a561792007c02310bd002e007802309f203d407c8039006e004440e8a5900f2229c012800b003a074c05b8181024a084c10d400f812a0d0400780051429003e02a822702ce035401a8a550006003c52b89a7053605cc0a08148801f00d452a8c23144a005c14484690d621d0400f8509001e00640ba8a51080605fc0cb85cb0c5628ea00fcc23144a11a43558289006a295425482c703ae005c3d288a5103e22840e2828b147615b426680310ac10076453801703e60074630400b8012002c0a38854803b08f418483171172235c3b488f28037246c3aa40198d76295200bc00310e50056071845e802702d4058400d801a004c00a8a2b008a2e846118b05019e2b1429283371b2a01cc25480030ab201dc0c4821f1736036c5c9817709ca04cc5d180530966351c0978b98802b006c009ca2b18460034022815d002628ac611800d008a00f42928b7d066e02346ca80d70eae00fc20b40139456308c006804501121492006c00d008a005c61180130a9601cc11f8955000600fc0c48077008e22942268bfe801b006402280170a9601cc0b78c230026003402c802d000608840c480150462041c01080770966013c02d8d47173a05dc0978b48802b000c02280171846004c2a5805f017e00fc0da816f047e005400e834d003e061c3678032803f308c00b8013007e0114001897b0312016400682210032152c039816f036608cc06e80210232169200ecc23002e004c01f8003008a152c0da818d12f6017c0c48059001a08840b7823f003a068c11985a70041007600a86cf0ae5006602280170a9601cc6118013047e25540c7803b0006312c0458122802f0014006801f00120114611802d003224dc2b886ad0cde005c2ac801d142a33a400d8056803b007c004805900a20ecc1d58559008a308c0168019126e00342b886af0e7a058c356866f0d561af40178017004e1084030820f16c20cac2f7801d1496294409a8a4f0696040c6a680cd06a20df46ed84d908f212ec25e864f045d00760288385003e0072030c01f0032005c51a83850039009e00f800900b200340228c23005a006449b85710d5a19bc00b855908fe139c0134051801a007c0048045184600b400c89370ae21ab433786af0e7a005c02c855908562f7c23f8027946a0e1426c401f803e00640068059008a308c0168003002a06246a584b3004e08845ce8005168a2acc027817700a2016c0978b490aea37c46a3405b808a001402c800d04422acc259827d166203a405d405180b20eb427284b31a960114611802d000600542ac860303f201cc6e38511030a06b4028404f808a308c6a58b9d00b2000c0c4800d04422d141d684e5000a2acc4aa803f008e12cc016855908d6013c30180730a2206145b580518e7215a46b98b48809f308c0228d4b05e22e72023c0150b6e32544ff4027803e12cc6a580030312026c00681d700b20114611802d12aa01543d28805113e19a4064856717d214dc0c288ab039603ac2b4857517921a2c29a808f09ce06dc38d88b10eb234145c88518803f006400680591846000c2ac801f0312008411084e7008e09dc4ee8026808f02e46064021801a01640018559000a01dc023401f804200640308c23000a0414022811d001a016401689550006)) (q (ReplayFast.packedGroup 3 0x18bc094400780060054003801708b2114c008886e802f142c14b8c74802b000c0e583ab001a21140d38507052e0482006c011000f000c1d58006800300340004013801a21ca008c00d0021002e006800a800b00340024007800e07dc004400180020262008c00105f1003e199815e801700044eb400780020302002c0010499000e401800180220d04002800f1846004400080cf020900066118055044e0004002800715a2000c0078a25070a2c12003c001001e308c512813d0b96004401a80e3160a00b40b08af3127e0b8400940038002003c51280e3009a000a002c00f01f6073c0078c23001208540d08001144a) (q (ReplayFast.packedGroup 1 0x1c40f800f001a20ea004c0031032207c00580a302ee0704004400d990a0002003c0071059002e0058094800f004c0018007014e072c006884509be) (ReplayFast.packedGroup 0 0x14001842f024a10a40004003827a001400180130012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19566 : (runProg 6 (evenMask 217) (s19566,get4 s19566 0) p19566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h44 h48 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s19566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4733 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R (R Z6724 u40 40) u104 104),Z961,Z961⟩,(R u44 Z2152 44),Z3175⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5072 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1298,(R (R Z6939 u40 40) u104 104),Z1298,Z1298⟩,(R u49 Z2515 49),Z3357⟩,⟨⟨(R u1 Z414 1),(R (R Z5284 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1481 94),(R (R Z7272 u40 40) u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2756,Z3672⟩,⟨⟨(R Z697 u30 30),(R (R Z6004 u40 40) u104 104),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u44 Z1827 44),(R (R Z7672 u40 40) u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2961,Z4018⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1083,Z6755,Z1083,Z1083⟩,(R u48 (R u44 Z2249 44) 48),(R u94 Z3218 94)⟩,⟨⟨Z258,(R (R (R Z5194 u20 20) u84 84) u86 86),Z258,Z258⟩,⟨(R u94 Z1332 94),(R (R Z7020 u40 40) u104 104),(R u94 Z1332 94),(R u94 Z1332 94)⟩,(R u49 Z2542 49),Z3456⟩,⟨⟨Z472,(R (R Z5366 u86 86) u106 106),Z472,Z472⟩,⟨(R u94 Z1549 94),Z7369,(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2787,Z3764⟩,⟨⟨(R u79 Z742 79),Z6212,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1918 u97 97),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3006,Z4186⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1218 88),Z6820,(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2344,(R u127 Z3255 127)⟩,⟨⟨(R Z297 u86 86),(R (R Z5225 u20 20) u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1390,(R (R Z7152 u40 40) u104 104),Z1390,Z1390⟩,(R u49 Z2598 49),Z3536⟩,⟨⟨(R u15 Z519 15),(R Z5680 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z7459,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R u63 Z2824 63),Z3823⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6416,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u98 Z1968 98),(R u127 Z3056 127),(R Z4258 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5019 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1265,Z6889,Z1265,Z1265⟩,Z2383,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5260 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1424,Z7218,Z1424,Z1424⟩,(R u49 Z2701 49),Z3614⟩,⟨⟨(R u15 Z634 15),Z5777,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1774,Z7611,Z1774,Z1774⟩,(R (R Z2884 u24 24) u40 40),Z3878⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6632 u40 40) u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2107,(R Z3119 u116 116),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4779 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z6731,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u44 Z2197 44),Z3194⟩,⟨⟨(R u1 Z213 1),(R Z5141 u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1308,(R (R Z6964 u40 40) u104 104),Z1308,Z1308⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1527 94),(R (R Z7277 u40 40) u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2768,Z3697⟩,⟨⟨(R u94 Z707 94),(R (R Z6076 u40 40) u104 104),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R Z7781 u40 40) u104 104),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z2984,Z4038⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R Z6761 u116 116),Z1142,Z1142⟩,(R u48 (R u44 Z2255 44) 48),(R u94 Z3223 94)⟩,⟨⟨Z267,(R (R (R Z5199 u20 20) u84 84) u86 86),Z267,Z267⟩,⟨Z1343,Z7040,Z1343,Z1343⟩,(R u49 Z2548 49),Z3465⟩,⟨⟨Z481,(R Z5406 u86 86),Z481,Z481⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2796,Z3773⟩,⟨⟨(R u79 Z746 79),Z6244,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1923 u97 97),(R Z7852 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z3014 u106 106),(R (R Z4198 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4973 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6854,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u48 Z2349 48),(R u127 Z3260 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5237 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1395,(R (R Z7157 u40 40) u104 104),Z1395,Z1395⟩,(R u113 Z2632 113),Z3543⟩,⟨⟨(R u79 Z556 79),Z5720,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7468 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2840 127),Z3831⟩,⟨⟨(R u15 Z766 15),Z6460,(R u15 Z766 15),(R u15 Z766 15)⟩,Z1990,(R u127 Z3063 127),(R Z4294 u86 86)⟩⟩,⟨⟨⟨Z150,(R (R Z5037 u76 76) u106 106),Z150,Z150⟩,⟨Z1273,Z6904,Z1273,Z1273⟩,(R (R Z2396 u106 106) u112 112),(R u127 Z3299 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5265 u20 20) u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1443 u76 76),Z7225,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u49 Z2719 49),Z3619⟩,⟨⟨(R u79 Z648 79),Z5810,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R (R Z7616 u40 40) u104 104),Z1789,Z1789⟩,Z2912,Z3884⟩,⟨⟨(R Z886 u20 20),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z886 u20 20),(R Z886 u20 20)⟩,(R (R Z2131 u97 97) u106 106),(R (R Z3123 u108 108) u116 116),Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,Z6736,Z1063,Z1063⟩,Z2231,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z232 65),(R Z5165 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1320 94),(R (R Z7002 u40 40) u104 104),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u113 Z2529 113),Z3397⟩,⟨⟨(R u65 Z447 65),(R (R Z5300 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1533 94),Z7292,(R u94 Z1533 94),(R u94 Z1533 94)⟩,Z2774,Z3735⟩,⟨⟨Z715,Z6148,Z715,Z715⟩,⟨Z1894,(R (R Z7799 u40 40) u104 104),Z1894,Z1894⟩,Z2989,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1156 88),Z6781,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2295,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z275,(R (R (R Z5203 u20 20) u84 84) u86 86),Z275,Z275⟩,⟨Z1375,(R (R Z7061 u40 40) u104 104),Z1375,Z1375⟩,(R u113 Z2574 113),Z3493⟩,⟨⟨Z485,Z5515,Z485,Z485⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7416 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2803 u86 86),Z3795⟩,⟨⟨(R u79 Z750 79),(R (R Z6266 u40 40) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,Z1934,Z3018,(R (R Z4218 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5000 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R (R Z6865 u40 40) u104 104),Z1236,Z1236⟩,Z2358,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5245 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,(R (R Z7181 u40 40) u104 104),Z1401,Z1401⟩,(R u113 Z2636 113),Z3582⟩,⟨⟨(R u44 Z580 44),(R Z5733 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u98 Z1754 98),(R (R Z7473 u40 40) u104 104),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u127 Z2849 127),Z3848⟩,⟨⟨(R u79 Z787 79),Z6572,(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2025 u104 104),(R u44 Z3083 44),Z4390⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5045 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1285,(R Z6914 u116 116),Z1285,Z1285⟩,(R u127 (R u79 Z2443 79) 127),Z3324⟩,⟨⟨(R u88 Z382 88),(R (R Z5274 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1447,Z7257,Z1447,Z1447⟩,(R u113 Z2733 113),Z3645⟩,⟨⟨(R u79 Z659 79),(R Z5841 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,(R (R Z7653 u40 40) u104 104),Z1800,Z1800⟩,(R u113 Z2940 113),(R Z3911 u86 86)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z6672,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,(R u44 Z2137 44),(R u63 Z3140 63),(R Z4593 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1072 u86 86),Z6746,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2240 u108 108),(R u94 Z3212 94)⟩,⟨⟨Z244,(R Z5176 u106 106),Z244,Z244⟩,⟨(R u94 Z1326 94),(R (R Z7009 u40 40) u104 104),(R u94 Z1326 94),(R u94 Z1326 94)⟩,(R u113 Z2536 113),Z3418⟩,⟨⟨Z455,(R (R Z5310 u20 20) u84 84),Z455,Z455⟩,⟨(R u94 Z1542 94),Z7334,(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2778,Z3759⟩,⟨⟨(R u15 Z726 15),Z6188,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1901,(R (R (R Z7820 u40 40) u104 104) u116 116),Z1901,Z1901⟩,Z2995,Z4154⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4935 u20 20) u76 76) u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u88 Z1162 88),Z6810,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2319 u47 47),(R u127 Z3251 127)⟩,⟨⟨Z288,(R (R Z5212 u20 20) u84 84),Z288,Z288⟩,⟨Z1382,Z7116,Z1382,Z1382⟩,Z2594,Z3500⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5559 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1606,Z7433,Z1606,Z1606⟩,(R u63 Z2808 63),Z3810⟩,⟨⟨(R u79 Z755 79),Z6292,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u98 Z1956 98),(R u127 Z3045 127),(R (R Z4234 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5009 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1260,(R Z6881 u116 116),Z1260,Z1260⟩,(R u48 Z2362 48),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,Z7194,Z1410,Z1410⟩,(R Z2670 u20 20),Z3594⟩,⟨⟨(R u15 Z621 15),Z5746,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z7598 u40 40) u104 104),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2859,Z3868⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6600,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2083,(R u44 Z3091 44),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5063 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1290,Z6923,Z1290,Z1290⟩,(R u49 Z2509 49),Z3351⟩,⟨⟨(R u88 Z396 88),(R (R Z5279 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1471 u30 30),Z7263,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨Z689,(R Z5846 u106 106),Z689,Z689⟩,⟨(R Z1815 u97 97),Z7666,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2952 113),Z3994⟩,⟨⟨(R Z915 u86 86),Z6716,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2143,(R u127 Z3154 127),Z4646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z6727,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2155,Z3177⟩,⟨⟨Z194,(R Z5083 u86 86),Z194,Z194⟩,⟨Z1302,(R Z6943 u116 116),Z1302,Z1302⟩,(R u49 Z2516 49),Z3359⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5285 u20 20) u84 84) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1482 94),(R (R Z7274 u40 40) u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2761,Z3680⟩,⟨⟨Z702,Z6036,Z702,Z702⟩,⟨Z1828,(R Z7685 u116 116),Z1828,Z1828⟩,Z2965,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1086,Z6756,Z1086,Z1086⟩,(R u44 Z2252 44),(R u94 Z3219 94)⟩,⟨⟨Z261,(R (R (R Z5195 u20 20) u84 84) u86 86),Z261,Z261⟩,⟨(R u94 Z1333 94),(R (R Z7021 u40 40) u104 104),(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u49 Z2543 49),Z3458⟩,⟨⟨Z476,(R (R Z5383 u86 86) u106 106),Z476,Z476⟩,⟨(R u94 (R Z1550 u86 86) 94),Z7376,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,Z2790,Z3765⟩,⟨⟨(R u79 Z743 79),Z6228,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1919 u97 97),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z3009,(R (R (R Z4190 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4950 u76 76) u86 86),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 Z1228 88),(R (R Z6822 u40 40) u104 104),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2345,(R u127 Z3257 127)⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1392,(R (R Z7154 u40 40) u104 104),Z1392,Z1392⟩,(R u49 Z2608 49),Z3538⟩,⟨⟨(R u79 Z550 79),(R Z5688 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z7460,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R u63 Z2826 63),Z3826⟩,⟨⟨(R u15 Z763 15),(R (R Z6424 u40 40) u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u98 Z1969 98),(R u127 Z3057 127),(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5022 u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1267,(R (R Z6894 u40 40) u104 104),Z1267,Z1267⟩,Z2384,(R u127 Z3294 127)⟩,⟨⟨Z353,(R (R (R Z5261 u20 20) u84 84) u106 106),Z353,Z353⟩,⟨Z1427,(R (R Z7220 u40 40) u104 104),Z1427,Z1427⟩,(R u49 Z2705 49),Z3615⟩,⟨⟨(R u79 Z645 79),(R Z5797 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1786,(R (R Z7612 u40 40) u104 104),Z1786,Z1786⟩,(R u88 Z2889 88),Z3879⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6640 u40 40) u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2108,(R Z3120 u108 108),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4819 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,Z6732,Z1025,Z1025⟩,(R u44 Z2198 44),(R Z3199 u30 30)⟩,⟨⟨(R u65 Z225 65),(R Z5158 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1315 94),(R (R Z6975 u40 40) u104 104),(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R u113 Z2525 113),Z3392⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1529 94),Z7281,(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2769,Z3703⟩,⟨⟨(R u94 Z709 94),Z6104,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1871,(R Z7794 u116 116),Z1871,Z1871⟩,Z2986,Z4046⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1151 u24 24),Z6762,(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u48 (R u44 Z2259 44) 48),Z3224⟩,⟨⟨Z269,(R (R (R Z5200 u20 20) u84 84) u86 86),Z269,Z269⟩,⟨Z1361,Z7044,Z1361,Z1361⟩,(R u49 Z2550 49),Z3488⟩,⟨⟨Z482,(R Z5410 u86 86),Z482,Z482⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7381 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2800,Z3774⟩,⟨⟨(R u79 Z747 79),Z6248,(R u79 Z747 79),(R u79 Z747 79)⟩,Z1924,(R Z3015 u106 106),(R (R Z4202 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4980 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z6856 u40 40) u104 104),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u48 Z2350 48),(R u127 Z3261 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5239 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1397,Z7173,Z1397,Z1397⟩,(R u113 Z2633 113),Z3553⟩,⟨⟨(R u79 Z557 79),Z5724,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7470 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2841 127),Z3832⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6464,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R (R Z2001 u40 40) u47 47),Z3071,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5039 u76 76) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1274,Z6905,Z1274,Z1274⟩,(R (R Z2397 u106 106) u112 112),Z3317⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5266 u20 20) u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1444 u76 76) u84 84),Z7229,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u113 Z2727 113),Z3620⟩,⟨⟨(R u79 Z656 79),(R Z5818 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1796,(R (R Z7617 u40 40) u104 104),Z1796,Z1796⟩,(R u49 Z2920 49),Z3885⟩,⟨⟨(R Z887 u20 20),(R (R Z6648 u40 40) u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2133 u97 97) u106 106),Z3124,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4884 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,Z6740,Z1065,Z1065⟩,(R Z2236 u108 108),Z3208⟩,⟨⟨(R u65 Z237 65),(R Z5172 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1321 94),(R Z7006 u116 116),(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u113 Z2530 113),Z3399⟩,⟨⟨(R u65 Z449 65),(R (R Z5302 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1536 94),Z7295,(R u94 Z1536 94),(R u94 Z1536 94)⟩,Z2775,Z3739⟩,⟨⟨(R u94 Z716 94),Z6168,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1896,(R (R (R Z7800 u40 40) u104 104) u116 116),Z1896,Z1896⟩,Z2990,Z4134⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1158 88),Z6784,(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2300,(R u127 Z3248 127)⟩,⟨⟨Z277,(R (R (R Z5205 u20 20) u84 84) u86 86),Z277,Z277⟩,⟨Z1376,(R (R Z7075 u40 40) u104 104),Z1376,Z1376⟩,(R u113 (R u98 Z2575 98) 113),Z3495⟩,⟨⟨(R Z506 u76 76),Z5536,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7427 u40 40) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2804 u86 86),Z3797⟩,⟨⟨(R u79 Z751 79),(R (R Z6268 u40 40) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1944,(R u63 Z3024 63),(R (R Z4222 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5004 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1238,(R (R (R Z6866 u40 40) u104 104) u116 116),Z1238,Z1238⟩,(R u48 Z2359 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z5246 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1404,Z7186,Z1404,Z1404⟩,(R Z2645 u116 116),Z3585⟩,⟨⟨(R u44 Z581 44),(R Z5735 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u98 Z1757 98),(R Z7486 u116 116),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u127 Z2850 127),Z3849⟩,⟨⟨(R u79 Z792 79),(R (R Z6576 u40 40) u104 104),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2027 u104 104),(R u44 Z3085 44),(R Z4393 u106 106)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5054 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1286,Z6915,Z1286,Z1286⟩,(R u127 (R u79 Z2446 79) 127),Z3325⟩,⟨⟨(R u88 Z385 88),(R (R Z5276 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1468 u30 30),(R (R Z7258 u40 40) u104 104),(R Z1468 u30 30),(R Z1468 u30 30)⟩,(R u113 Z2738 113),Z3647⟩,⟨⟨(R u79 Z660 79),(R Z5842 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1812 u97 97),(R Z7657 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2943 113),Z3978⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z6712,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,(R u44 Z2139 44),(R u127 Z3151 127),Z4610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4910 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1074 u86 86),Z6747,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u48 (R u44 Z2243 44) 48),(R u94 Z3213 94)⟩,⟨⟨Z247,(R Z5177 u106 106),Z247,Z247⟩,⟨(R u94 Z1327 94),(R (R Z7016 u40 40) u104 104),(R u94 Z1327 94),(R u94 Z1327 94)⟩,(R u113 Z2538 113),Z3420⟩,⟨⟨Z459,(R (R Z5311 u20 20) u84 84),Z459,Z459⟩,⟨(R u94 Z1545 94),(R (R Z7336 u40 40) u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,Z2779,Z3761⟩,⟨⟨(R u15 Z728 15),Z6200,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1906,(R (R (R Z7827 u40 40) u104 104) u116 116),Z1906,Z1906⟩,Z2998,Z4158⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R (R Z6811 u40 40) u104 104),Z1181,Z1181⟩,Z2326,(R u127 Z3252 127)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1387,(R (R Z7138 u40 40) u104 104),Z1387,Z1387⟩,(R u49 Z2595 49),Z3506⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5566 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1627 u24 24) u30 30),Z7453,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u63 Z2811 63),Z3811⟩,⟨⟨(R u79 Z757 79),(R (R Z6324 u40 40) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u98 Z1957 98),(R u127 Z3049 127),(R (R Z4242 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5010 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1261,(R Z6882 u116 116),Z1261,Z1261⟩,(R u48 Z2363 48),(R u63 Z3273 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z5256 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,(R (R Z7195 u40 40) u104 104),Z1413,Z1413⟩,(R Z2671 u20 20),Z3595⟩,⟨⟨(R u15 Z622 15),(R Z5754 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z7603,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,Z2870,Z3873⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6604 u40 40) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2084,Z3101,Z4470⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5064 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1291,(R (R Z6925 u40 40) u104 104),Z1291,Z1291⟩,(R u49 Z2510 49),Z3352⟩,⟨⟨(R Z401 u104 104),(R (R Z5280 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1478 94),Z7264,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u113 Z2745 113),Z3663⟩,⟨⟨(R Z694 u30 30),(R Z5850 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1817 u97 97),(R (R Z7669 u40 40) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2955 113),Z3998⟩,⟨⟨Z917,Z6719,Z917,Z917⟩,Z2146,(R u127 Z3163 127),(R Z4662 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4768 u20 20) u84 84) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),(R Z6728 u116 116),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2189,Z3182⟩,⟨⟨(R u1 Z200 1),(R Z5120 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1303,Z6959,Z1303,Z1303⟩,(R u49 Z2517 49),Z3375⟩,⟨⟨(R u1 Z426 1),(R (R Z5287 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R (R (R Z7275 u40 40) u104 104) u116 116),Z1490,Z1490⟩,Z2762,Z3684⟩,⟨⟨(R u94 Z703 94),Z6040,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u44 Z1838 44),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2972,Z4026⟩⟩,⟨⟨⟨Z35,(R (R (R Z4924 u20 20) u76 76) u84 84),Z35,Z35⟩,⟨Z1095,(R (R Z6757 u40 40) u104 104),Z1095,Z1095⟩,(R u48 (R u44 Z2253 44) 48),(R u94 Z3221 94)⟩,⟨⟨Z262,(R (R (R Z5197 u20 20) u84 84) u86 86),Z262,Z262⟩,⟨Z1338,(R Z7034 u116 116),Z1338,Z1338⟩,(R u49 Z2545 49),Z3462⟩,⟨⟨Z478,(R (R Z5401 u86 86) u106 106),Z478,Z478⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z7377 u40 40) u104 104),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,Z2791,Z3767⟩,⟨⟨(R u79 Z744 79),Z6232,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1920 u97 97),(R (R Z7832 u40 40) u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z3012 u106 106),(R (R (R Z4191 u20 20) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4951 u76 76) u86 86),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z6827,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,Z2347,(R u127 Z3258 127)⟩,⟨⟨(R Z299 u86 86),(R (R Z5233 u20 20) u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1393,(R (R (R Z7155 u40 40) u104 104) u116 116),Z1393,Z1393⟩,(R u49 Z2609 49),Z3540⟩,⟨⟨(R u79 Z551 79),(R Z5691 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z7461 u40 40) u104 104),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u127 Z2834 127),Z3829⟩,⟨⟨(R u15 Z764 15),Z6428,(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z1974 u104 104),(R u127 Z3061 127),(R Z4270 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5023 u76 76),Z141,Z141⟩,⟨Z1268,Z6901,Z1268,Z1268⟩,Z2394,(R u127 Z3295 127)⟩,⟨⟨Z354,(R (R Z5262 u20 20) u84 84),Z354,Z354⟩,⟨Z1433,Z7221,Z1433,Z1433⟩,(R u49 Z2706 49),Z3617⟩,⟨⟨(R u79 Z646 79),(R Z5801 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R (R Z7614 u40 40) u104 104),Z1787,Z1787⟩,(R u88 Z2900 88),Z3880⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z6641 u40 40) u104 104) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2109,(R (R Z3121 u108 108) u116 116),Z4522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4842 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z6733,Z1046,Z1046⟩,Z2229,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z226 65),Z5160,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,Z6980,Z1318,Z1318⟩,(R u113 Z2526 113),Z3393⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1530 94),(R Z7290 u116 116),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2771,Z3704⟩,⟨⟨(R u94 Z711 94),Z6120,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1873,(R Z7795 u116 116),Z1873,Z1873⟩,Z2987,(R (R (R Z4054 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4928 u20 20) u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1153 u24 24),Z6763,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u48 (R u44 Z2260 44) 48),(R u63 Z3232 63)⟩,⟨⟨Z270,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z270,Z270⟩,⟨Z1369,(R (R Z7046 u40 40) u104 104),Z1369,Z1369⟩,(R u113 Z2572 113),Z3489⟩,⟨⟨Z483,(R Z5489 u106 106),Z483,Z483⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7382 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2801 u86 86),Z3793⟩,⟨⟨(R u79 Z748 79),Z6260,(R u79 Z748 79),(R u79 Z748 79)⟩,Z1932,(R Z3016 u106 106),(R (R Z4206 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4984 u76 76) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6860 u116 116),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u48 Z2351 48),(R u127 Z3263 127)⟩,⟨⟨(R u15 Z317 15),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1398,Z7175,Z1398,Z1398⟩,(R u113 Z2634 113),Z3560⟩,⟨⟨(R Z562 u76 76),(R Z5725 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u98 Z1750 98),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u127 Z2846 127),Z3842⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z6468 u40 40) u104 104),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R (R Z2002 u40 40) u47 47),(R u44 Z3074 44),(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5040 u76 76) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1282,Z6908,Z1282,Z1282⟩,(R Z2399 u106 106),Z3318⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5267 u20 20) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z7231 u40 40) u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u113 Z2731 113),Z3642⟩,⟨⟨(R u79 Z657 79),(R Z5822 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1797,(R Z7620 u116 116),Z1797,Z1797⟩,(R u49 Z2921 49),Z3886⟩,⟨⟨(R Z888 u20 20),(R (R Z6652 u40 40) u104 104),(R Z888 u20 20),(R Z888 u20 20)⟩,(R (R Z2134 u97 97) u106 106),(R u63 Z3127 63),(R Z4561 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4888 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),(R (R Z6741 u40 40) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2237 u108 108),(R u94 Z3210 94)⟩,⟨⟨(R u65 Z238 65),(R Z5173 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1324,Z7007,Z1324,Z1324⟩,(R u113 Z2531 113),Z3412⟩,⟨⟨(R u65 Z450 65),(R (R Z5305 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1538 94),Z7298,(R u94 Z1538 94),(R u94 Z1538 94)⟩,Z2776,Z3756⟩,⟨⟨(R u94 Z717 94),Z6172,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1899,(R (R Z7802 u40 40) u104 104),Z1899,Z1899⟩,Z2991,Z4142⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),(R (R Z6786 u40 40) u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2303,(R u127 Z3249 127)⟩,⟨⟨Z284,(R (R (R Z5206 u20 20) u84 84) u86 86),Z284,Z284⟩,⟨Z1377,(R (R Z7100 u40 40) u104 104),Z1377,Z1377⟩,(R u113 Z2576 113),Z3496⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5544 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7431 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2805 u86 86),Z3799⟩,⟨⟨(R u79 Z753 79),Z6272,(R u79 Z753 79),(R u79 Z753 79)⟩,(R (R Z1950 u34 34) u40 40),(R u63 Z3036 63),(R (R (R Z4226 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5005 u76 76) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1257,(R (R Z6867 u40 40) u104 104),Z1257,Z1257⟩,(R u48 Z2360 48),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5247 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1406,Z7190,Z1406,Z1406⟩,Z2653,Z3589⟩,⟨⟨(R u44 Z585 44),(R Z5736 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z7487 u116 116),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨Z811,Z6580,Z811,Z811⟩,(R Z2028 u104 104),Z3086,Z4410⟩⟩,⟨⟨⟨Z174,(R (R (R Z5057 u20 20) u84 84) u86 86),Z174,Z174⟩,⟨Z1287,Z6917,Z1287,Z1287⟩,(R u127 (R u79 Z2447 79) 127),Z3327⟩,⟨⟨(R u88 Z391 88),(R (R Z5277 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1469 u30 30),Z7261,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u113 Z2739 113),Z3649⟩,⟨⟨Z669,(R Z5844 u106 106),Z669,Z669⟩,⟨(R Z1813 u97 97),Z7658,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2946 113),(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6713,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u44 Z2140 44),(R u127 Z3152 127),(R Z4622 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4919 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z6749,Z1075,Z1075⟩,(R u48 (R u44 Z2247 44) 48),(R u94 Z3216 94)⟩,⟨⟨Z251,Z5186,Z251,Z251⟩,⟨Z1330,(R (R Z7018 u40 40) u104 104),Z1330,Z1330⟩,(R u113 (R Z2540 u97 97) 113),Z3452⟩,⟨⟨Z465,(R (R Z5312 u20 20) u84 84),Z465,Z465⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z7363 u40 40) u104 104),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,Z2781,Z3762⟩,⟨⟨(R u15 Z732 15),Z6204,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1907,(R (R Z7828 u40 40) u104 104),Z1907,Z1907⟩,Z3002,Z4170⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4938 u76 76) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1216 88),Z6812,(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2328,(R u127 Z3253 127)⟩,⟨⟨Z295,(R (R Z5222 u20 20) u84 84),Z295,Z295⟩,⟨Z1388,(R (R Z7145 u40 40) u104 104),Z1388,Z1388⟩,(R u49 Z2596 49),Z3517⟩,⟨⟨Z512,(R Z5571 u106 106),Z512,Z512⟩,⟨(R Z1629 u30 30),(R (R Z7454 u40 40) u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u63 Z2814 63),Z3813⟩,⟨⟨(R u15 Z760 15),Z6344,(R u15 Z760 15),(R u15 Z760 15)⟩,Z1959,(R u127 Z3050 127),(R (R Z4246 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5014 u76 76) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1262,Z6884,Z1262,Z1262⟩,(R u48 Z2364 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5258 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1418 u20 20),(R Z7199 u116 116),(R Z1418 u20 20),(R Z1418 u20 20)⟩,(R Z2672 u20 20),Z3596⟩,⟨⟨(R u15 Z630 15),(R Z5768 u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z7604,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,(R Z2881 u24 24),Z3874⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6608,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2104,Z3110,Z4482⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5066 u20 20) u84 84) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1296,Z6934,Z1296,Z1296⟩,(R u49 Z2511 49),Z3353⟩,⟨⟨Z406,(R (R Z5282 u20 20) u84 84),Z406,Z406⟩,⟨(R u94 Z1479 94),(R (R Z7265 u40 40) u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2750,Z3665⟩,⟨⟨(R Z695 u30 30),Z5968,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1818,(R (R (R Z7670 u40 40) u104 104) u116 116),Z1818,Z1818⟩,(R u113 Z2956 113),Z4002⟩,⟨⟨(R Z940 u20 20),Z6722,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u44 Z2148 44),(R u127 Z3165 127),Z4706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z6729,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u44 Z2191 44),Z3188⟩,⟨⟨(R u1 Z201 1),(R Z5131 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1304,Z6962,Z1304,Z1304⟩,(R u49 Z2518 49),Z3378⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,(R (R Z7276 u40 40) u104 104),Z1499,Z1499⟩,Z2767,Z3686⟩,⟨⟨(R u94 Z705 94),Z6068,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u98 Z1848 98),(R (R Z7780 u40 40) u104 104),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2983,Z4030⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z6760,Z1129,Z1129⟩,(R u48 (R u44 Z2254 44) 48),(R u94 Z3222 94)⟩,⟨⟨Z263,(R (R (R Z5198 u20 20) u84 84) u86 86),Z263,Z263⟩,⟨Z1341,(R Z7035 u116 116),Z1341,Z1341⟩,(R u49 Z2546 49),Z3464⟩,⟨⟨Z480,(R (R Z5402 u86 86) u106 106),Z480,Z480⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z7379 u40 40) u104 104),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,Z2793,Z3771⟩,⟨⟨(R u79 Z745 79),Z6236,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1922 u97 97),Z7839,(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z3013,(R (R Z4194 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4972 u76 76) u106 106),Z88,Z88⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6853 u116 116),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2348,(R u127 Z3259 127)⟩,⟨⟨Z300,(R (R Z5236 u20 20) u84 84),Z300,Z300⟩,⟨Z1394,(R (R Z7156 u40 40) u104 104),Z1394,Z1394⟩,(R u49 Z2610 49),Z3542⟩,⟨⟨(R u79 Z555 79),(R Z5692 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7467,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2837 127),Z3830⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z6448,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z1977,(R u127 Z3062 127),(R Z4282 u86 86)⟩⟩,⟨⟨⟨Z146,(R Z5027 u76 76),Z146,Z146⟩,⟨Z1271,Z6902,Z1271,Z1271⟩,(R (R Z2395 u106 106) u112 112),(R u127 Z3297 127)⟩,⟨⟨Z364,(R (R Z5263 u20 20) u84 84),Z364,Z364⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7224 u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u49 Z2707 49),Z3618⟩,⟨⟨(R u79 Z647 79),Z5805,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R (R (R Z7615 u40 40) u104 104) u116 116),Z1788,Z1788⟩,(R (R Z2906 u104 104) u116 116),Z3881⟩,⟨⟨Z864,(R (R (R Z6642 u40 40) u104 104) u116 116),Z864,Z864⟩,(R (R Z2130 u97 97) u106 106),(R (R Z3122 u108 108) u116 116),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4871,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,Z6735,Z1048,Z1048⟩,Z2230,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z227 65),Z5164,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1319 94),Z6981,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u113 Z2527 113),Z3395⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1532 94),(R Z7291 u116 116),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2773,Z3706⟩,⟨⟨(R u94 Z714 94),(R (R Z6144 u40 40) u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1886,Z7796,Z1886,Z1886⟩,Z2988,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1154 u24 24),(R (R Z6772 u40 40) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u48 (R u44 Z2261 44) 48),(R u63 Z3238 63)⟩,⟨⟨Z272,(R (R (R Z5202 u20 20) u84 84) u86 86),Z272,Z272⟩,⟨Z1370,Z7051,Z1370,Z1370⟩,(R u113 (R u98 Z2573 98) 113),Z3491⟩,⟨⟨Z484,(R Z5514 u106 106),Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7411,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2802 u86 86),Z3794⟩,⟨⟨(R u79 Z749 79),Z6264,(R u79 Z749 79),(R u79 Z749 79)⟩,Z1933,(R Z3017 u106 106),(R (R Z4210 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4989 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z6863 u40 40) u104 104),Z1235,Z1235⟩,(R u48 Z2352 48),(R u63 Z3265 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5244 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1400,Z7179,Z1400,Z1400⟩,(R u113 Z2635 113),Z3561⟩,⟨⟨Z579,(R Z5732 u106 106),Z579,Z579⟩,⟨(R u98 Z1751 98),(R (R Z7472 u40 40) u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u127 Z2847 127),Z3847⟩,⟨⟨(R u79 Z786 79),Z6488,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2016,Z3080,Z4374⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5041 u76 76) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1283,(R (R Z6910 u40 40) u104 104),Z1283,Z1283⟩,(R (R Z2400 u106 106) u112 112),Z3320⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5270 u20 20) u84 84) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1446 u76 76) u84 84),Z7236,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u113 Z2732 113),Z3644⟩,⟨⟨(R u79 Z658 79),(R Z5838 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,(R Z7631 u116 116),Z1799,Z1799⟩,(R u49 Z2932 49),Z3895⟩,⟨⟨Z889,Z6668,Z889,Z889⟩,(R Z2135 u97 97),(R u63 Z3128 63),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4897,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1071 u86 86),Z6744,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R Z2238 u108 108),Z3211⟩,⟨⟨(R u65 Z239 65),(R Z5175 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1325 94),Z7008,(R u94 Z1325 94),(R u94 Z1325 94)⟩,(R u113 Z2534 113),Z3417⟩,⟨⟨(R u65 Z452 65),(R (R Z5306 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1539 94),(R (R Z7325 u40 40) u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,Z2777,Z3758⟩,⟨⟨Z719,Z6184,Z719,Z719⟩,⟨Z1900,(R (R Z7819 u40 40) u104 104),Z1900,Z1900⟩,Z2992,Z4146⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1161 88),Z6791,(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2304,(R u127 Z3250 127)⟩,⟨⟨Z286,(R (R (R Z5207 u20 20) u84 84) u86 86),Z286,Z286⟩,⟨Z1381,(R (R Z7111 u40 40) u104 104),Z1381,Z1381⟩,(R u113 (R u98 Z2577 98) 113),Z3498⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5552 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7432,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2806,Z3800⟩,⟨⟨(R u79 Z754 79),Z6280,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u98 Z1955 98),(R u63 Z3037 63),(R (R Z4230 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5006 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1259,(R (R Z6868 u40 40) u104 104),Z1259,Z1259⟩,(R u48 Z2361 48),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z5248 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1407,Z7193,Z1407,Z1407⟩,Z2668,Z3591⟩,⟨⟨Z618,(R Z5737 u106 106),Z618,Z618⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z7571 u40 40) u104 104),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,Z2855,Z3866⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6588,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2029,(R u44 Z3087 44),Z4418⟩⟩,⟨⟨⟨Z180,(R (R Z5062 u20 20) u84 84),Z180,Z180⟩,⟨Z1288,Z6920,Z1288,Z1288⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3328⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5278 u20 20) u84 84) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1470 u30 30),(R Z7262 u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2743 113),Z3651⟩,⟨⟨Z671,(R Z5845 u106 106),Z671,Z671⟩,⟨(R Z1814 u97 97),Z7659,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2947 113),(R Z3986 u86 86)⟩,⟨⟨(R Z914 u84 84),Z6714,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2142,(R u127 Z3153 127),Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z6751,Z1082,Z1082⟩,(R u48 (R u44 Z2248 44) 48),Z3217⟩,⟨⟨Z256,(R (R (R Z5193 u20 20) u84 84) u86 86),Z256,Z256⟩,⟨(R u94 Z1331 94),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2541,Z3455⟩,⟨⟨Z471,(R (R Z5333 u86 86) u106 106),Z471,Z471⟩,⟨(R u94 (R Z1548 u86 86) 94),Z7368,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,Z2782,Z3763⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z6208 u40 40) u104 104),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1913,(R (R Z7829 u40 40) u104 104),Z1913,Z1913⟩,Z3004,Z4178⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4943 u76 76) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1217 88),Z6814,(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2342,(R u127 Z3254 127)⟩,⟨⟨(R Z296 u86 86),(R (R Z5224 u20 20) u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1389,(R Z7149 u116 116),Z1389,Z1389⟩,(R u49 Z2597 49),Z3525⟩,⟨⟨(R u15 Z518 15),Z5606,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7458 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u63 Z2815 63),Z3817⟩,⟨⟨(R u15 Z761 15),Z6404,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u98 Z1967 98),(R u127 Z3051 127),(R (R Z4250 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5015 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1264,Z6886,Z1264,Z1264⟩,Z2382,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5259 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1420 u20 20),Z7200,(R Z1420 u20 20),(R Z1420 u20 20)⟩,(R Z2673 u20 20),Z3613⟩,⟨⟨(R u15 Z631 15),(R Z5772 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1765,(R (R Z7605 u40 40) u104 104),Z1765,Z1765⟩,(R (R Z2883 u24 24) u40 40),Z3875⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6628,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2105,(R (R Z3118 u108 108) u116 116),(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5071 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1297,Z6937,Z1297,Z1297⟩,(R u49 Z2514 49),Z3355⟩,⟨⟨(R u1 Z411 1),(R (R Z5283 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1480 94),Z7270,(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2753,Z3670⟩,⟨⟨(R Z696 u30 30),Z5996,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u44 Z1826 44),(R (R Z7671 u40 40) u104 104),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2958 113),Z4006⟩,⟨⟨(R Z941 u20 20),Z6723,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u44 Z2149 44),(R u127 Z3166 127),Z4726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19566 ok19566)
