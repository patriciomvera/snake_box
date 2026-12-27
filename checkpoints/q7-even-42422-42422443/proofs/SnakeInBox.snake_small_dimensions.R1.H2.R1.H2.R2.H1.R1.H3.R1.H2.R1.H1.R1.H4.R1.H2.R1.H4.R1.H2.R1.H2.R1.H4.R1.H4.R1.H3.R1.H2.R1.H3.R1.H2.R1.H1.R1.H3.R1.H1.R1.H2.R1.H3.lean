import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s33722 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 666609717912698892) (lf 90117)) (node (lf 1237135) (lf 981891932828155950) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 113262180548666) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1004403882979688484) (lf 7047274535) (lf 7047274535))) (node (node (lf 9739988966106397196292) (lf 3244363) (lf 972875385979420692) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 981902379597906006) (lf 15772016811) (lf 15772016811)) (node (lf 12322920488879339946054) (lf 7896044232040197341236) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194343) (lf 882810542271004722) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 891802893421166628) (lf 1224988445433233416)) (node (lf 3825639461) (lf 12482723864) (lf 3825639461) (lf 3825639461)) (node (lf 118211661586583) (lf 1008923970718318676) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 122608834936902) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 878301993364799516) (lf 990893080339775544) (lf 10330320810210796666888)) (node (lf 855786745484361882) (lf 9297969746852769595420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 794719) (lf 1004403881369075724) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7231862342004387381256) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3227941) (lf 801717706734059532) (lf 1597575)) (node (lf 6510092321) (lf 107214598209590) (lf 6510092321) (lf 6510092321)) (node (lf 1477237857281687560) (lf 138551351017536) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500755017) (lf 990882084351082532) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033385995) (lf 3473751) (lf 8117450179329202356244) (lf 5033385995)) (node (lf 11745452199) (lf 9663873040) (lf 11745452199) (lf 11745452199)) (node (lf 16175079631) (lf 981883680853753908) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 882806688410271800) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570256915) (lf 107212047581200) (lf 972875387455815722) (lf 5570256915)) (node (lf 31339772796967) (lf 981883680853491736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 14497079391) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 122610043732050) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 118760410021956) (lf 12550643867)) (node (lf 1423205655862738972) (lf 981870486714220572) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 123709890961569) (lf 990896930777956364) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105473) (lf 7305712368694143107080) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 8560199054298754662412) (lf 4630814725)) (node (lf 1466531) (lf 1080971125435793466) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 16107044948) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 1004411579695415334) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1206980094371930122) (lf 3490145) (lf 945837292856688660) (lf 1206980094371930122)) (node (lf 1466419) (lf 117657408552976) (lf 1466419) (lf 1466419)) (node (lf 63228026183699) (lf 9298239977124063477814) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 909834889686761540) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074117) (lf 981891930814890000) (lf 8560172053591711318066) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 109956800512024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 1004410478170505224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 14967046252) (lf 16980599027) (lf 16980599027))) (node (node (lf 6241361941) (lf 12885426211) (lf 1044953874362597450) (lf 6241361941)) (node (lf 1153027620231119008) (lf 11677630510) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990885) (lf 860285395295158292) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 8117450172732132589576) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 7748380189865518874644) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 1117002671837872200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893197963) (lf 8264952088618760306734) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764498567338) (lf 882810541734133802) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 3309933) (lf 7231952429390097743908) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 981863889644453904) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6241820741) (lf 9298167925027583557696) (lf 6241820741) (lf 6241820741)) (node (lf 13724918085474065219636) (lf 107759388057668) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 1677910023) (lf 113262784528408) (lf 8560172056890246201400) (lf 1677910023)) (node (lf 136902151184565) (lf 113260167282716) (lf 136902151184565) (lf 136902151184565)) (node (lf 12839366271999406669852) (lf 74774039224328) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389501021) (lf 8117197971152999383048) (lf 8389501021) (lf 8389501021))) (node (node (lf 778273) (lf 15033720928) (lf 778273) (lf 778273)) (node (lf 15369576645) (lf 131953475846196) (lf 15369576645) (lf 15369576645)) (node (lf 7047258181) (lf 990896931314827284) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 945830695786921992) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3424537) (lf 7305649320498383061004) (lf 90119)) (node (lf 1826959) (lf 864790095440904244) (lf 1826959) (lf 1826959)) (node (lf 8486466157489772093634) (lf 123157785346106) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 891817740586237988) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 3359055) (lf 7231952420594004721684) (lf 900799099506311300)) (node (lf 129205167022219) (lf 1135024762163740707) (lf 129205167022219) (lf 129205167022219)) (node (lf 16040714443) (lf 7600923348458071916596) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 1004411580500721714) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187983) (lf 3219847) (lf 1044953871812460580) (lf 1187983)) (node (lf 434197) (lf 688152) (lf 434197) (lf 434197)) (node (lf 9076798002144061472918) (lf 1117015860944044116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 118760813355082) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345582600) (lf 900827138327379996) (lf 8117459212916736180292) (lf 10330428900450345582600)) (node (lf 4362559541) (lf 7379535384781250838556) (lf 4362559541) (lf 4362559541)) (node (lf 1843423) (lf 891817738975625228) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 8117306057544056471560) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3162407) (lf 8560117989505461846028) (lf 1597587)) (node (lf 12953329809) (lf 1080963977066709046) (lf 12953329809) (lf 12953329809)) (node (lf 110514274869385) (lf 123158724870216) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 1044957720103157796) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3391835) (lf 7748524305053594992660) (lf 13624254603)) (node (lf 16040452263) (lf 6641530507245635469328) (lf 16040452263) (lf 16040452263)) (node (lf 1974497) (lf 9298122882434240004148) (lf 1974497) (lf 1974497)) (node (lf 17248952553) (lf 945860937456959544) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013707411) (lf 10939924496) (lf 972885283060613162) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1135006070465789976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 860268901815189512) (lf 67626072694859) (lf 67626072694859)) (node (lf 1121531562716496056) (lf 1044957723190165586) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12550627467) (lf 12080021539) (lf 972888583474593862) (lf 12550627467)) (node (lf 516151) (lf 8265123215508996046876) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1044957718492545036) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 801715507710803976) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 118756651925516) (lf 13221568645)) (node (lf 1315106069256880132) (lf 105564055699520) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262138234951729288) (lf 131955757547606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8255283307) (lf 1004418176765280294) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3195235) (lf 8560280123490093989908) (lf 10537246859)) (node (lf 92484965266054652776169490) (lf 136349106503696) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361377491) (lf 9298059835337991585850) (lf 133605361377491) (lf 133605361377491)) (node (lf 1126035163082014898) (lf 945863680263340100) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83418980840614172431630340) (lf 1116999919636250640) (lf 891810590002561074) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 123151745450008) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 909801897895477256) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 120953527591004) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230805) (lf 13422362659) (lf 118761349546066) (lf 121506572230805)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 882810540257738772) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 7748524298456525225992) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 7231889370199221420052) (lf 11208302727)) (node (lf 127005875298439) (lf 1008919579315667022) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663173) (lf 9297996778346138517550) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 1004411579963850794) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3441009) (lf 972878685588095012) (lf 9731956871)) (node (lf 1482805) (lf 8265123208911926280208) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 1135017065582329928) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147495) (lf 1004413780866187334) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838659603) (lf 119859854393368) (lf 8560181064089500958776) (lf 5838659603)) (node (lf 136351858475188) (lf 123155772080156) (lf 136351858475188) (lf 136351858475188)) (node (lf 15101305051) (lf 1004384090159480844) (lf 15101305051) (lf 15101305051)) (node (lf 140754468946140) (lf 6567707497755597504520) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 778263) (lf 16643981347) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 105565330604086) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1044957719029415956) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 8560280116893024223240) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 972868788372684812) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 1008913530995081268) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 109964048269376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 909817291058266148) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576452) (lf 3539279) (lf 972878684514353172) (lf 109960827576452)) (node (lf 11476967565) (lf 1117012567442522202) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092016033906830) (lf 9150449850652492824628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 122610043469874) (lf 1974385) (lf 1974385))) (node (node (lf 1187977) (lf 3408255) (lf 7748461264554416341030) (lf 1187977)) (node (lf 99517816152213) (lf 16107044888) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762043081) (lf 9298167939321234718810) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121032761) (lf 990902975072010314) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959660571) (lf 107212853379100) (lf 8117477227315245695044) (lf 3959660571)) (node (lf 8389091381) (lf 7379562406379015110684) (lf 8389091381) (lf 8389091381)) (node (lf 1843297) (lf 909804096918732812) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 747672312182259720) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 7748515293456293724172) (lf 1409359877)) (node (lf 1335331) (lf 864793393975787578) (lf 1335331) (lf 1335331)) (node (lf 128107668906183) (lf 13825114190) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 860280998456541222) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624500363) (lf 3244381) (lf 891794097328144404) (lf 13624500363)) (node (lf 1581231) (lf 95667175669776) (lf 1581231) (lf 1581231)) (node (lf 16175079569) (lf 9298167918430513791028) (lf 16175079569) (lf 16175079569)) (node (lf 974963) (lf 118759604609080) (lf 974963) (lf 974963))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 1044953872215113770) (lf 12013756563)) (node (lf 101717107957911) (lf 1135007169977434136) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139091) (lf 1004392885984198664) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 120960776134748) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 12214255651) (lf 8117513257211776352326) (lf 1286173)) (node (lf 1564855) (lf 9298239962830412316700) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 860277698713649172) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 7748461248061741924360) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 6567779561946705330196) (lf 11074183301)) (node (lf 15369412773) (lf 1116998271643877440) (lf 15369412773) (lf 15369412773)) (node (lf 58829174300683) (lf 136354072559706) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255266891) (lf 1004423674323501094) (lf 8255266891) (lf 8255266891))) (node (node (lf 1187981) (lf 3342691) (lf 7453232293481722200100) (lf 1187981)) (node (lf 102816619602099) (lf 7084360451406527102992) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970752647314) (lf 9298167921729048674362) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599317) (lf 990899682979577924) (lf 8389599317) (lf 8389599317))) (node (node (lf 810733704834072708) (lf 1335320) (lf 118759202062386) (lf 810733704834072708)) (node (lf 66524279136281) (lf 1135030259721961496) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 118760074706952) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 127558314983528) (lf 16846119099) (lf 16846119099))) (node (node (lf 720662262378037388) (lf 13826023502) (lf 127557845221480) (lf 720662262378037388)) (node (lf 1663171) (lf 102266661453876) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1004411578487455764) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 7748542312855034740744) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 8117333085738890510356) (lf 11208417415)) (node (lf 1035927981061849222) (lf 119857706909780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810629) (lf 8264961099116549947444) (lf 1810629) (lf 1810629)) (node (lf 1639378441600868452) (lf 118760074985514) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 13892706443) (lf 3539313) (lf 7305793448880598712356) (lf 13892706443)) (node (lf 3557187621) (lf 810733698323546136) (lf 3557187621) (lf 3557187621)) (node (lf 12618104422856248672278) (lf 9298276015816687157320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896951) (lf 122610043633734) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282159239) (lf 136352529055768) (lf 909828287046959160) (lf 12282159239)) (node (lf 3959840811) (lf 6641611578635998052380) (lf 3959840811) (lf 3959840811)) (node (lf 14832853149) (lf 860278797688422412) (lf 14832853149) (lf 14832853149)) (node (lf 16980590812) (lf 7453151213295266594824) (lf 16980590812) (lf 16980590812))) (node (node (lf 1319063) (lf 16912449571) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 117659958689846) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638241477) (lf 860278799299035172) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 7231925394598193938444) (lf 1335429)) (node (lf 4362346521) (lf 878304194132918326) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 119859653066816) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 118760074936356) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 3424597) (lf 7305793440084505690132) (lf 2885787659)) (node (lf 25841409253391) (lf 1117024659922944112) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695889) (lf 8855337974269622157364) (lf 1695889) (lf 1695889)) (node (lf 1657386792662171752) (lf 1044957721042681906) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5570207763) (lf 1335363) (lf 972885282792177702) (lf 5570207763)) (node (lf 101167217918100) (lf 837768490630152216) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354476007638) (lf 9298276037806919712880) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775325369) (lf 111063493083210) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959644171) (lf 1008895937198424092) (lf 8560235113882099269700) (lf 3959644171)) (node (lf 8389140509) (lf 9298023790048298139676) (lf 8389140509) (lf 8389140509)) (node (lf 12987084341976450695200) (lf 1004418175020449804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 972870987127537672) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 882782500026875916) (lf 2483134469)) (node (lf 417827) (lf 981891933633462330) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 138552290541646) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1004403883113906214) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 15944059559941) (lf 3375457) (lf 909808495837659156) (lf 15944059559941)) (node (lf 1974465) (lf 105562780467216) (lf 1974465) (lf 1974465)) (node (lf 63228026200147) (lf 864791189650931766) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896947) (lf 122607895412792) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 900827137522073616) (lf 7305793456577180106802) (lf 1220629)) (node (lf 100617327796375) (lf 1008911876090232856) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 860288693024784392) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 127557845188703) (lf 8255332411) (lf 8255332411))) (node (node (lf 2214830093) (lf 12482723875) (lf 118760544239686) (lf 2214830093)) (node (lf 8657575993) (lf 102266258800686) (lf 8657575993) (lf 8657575993)) (node (lf 942115) (lf 1004393986301149204) (lf 942115) (lf 942115)) (node (lf 17249050865) (lf 828737105475076104) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3375425) (lf 972867689397911572) (lf 1105927)) (node (lf 56628540203047) (lf 963880284506996808) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 136355548954736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943787) (lf 122606687453222) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3342697) (lf 7231925407792333471780) (lf 1171471)) (node (lf 133603213615283) (lf 9297969740255699828752) (lf 133603213615283) (lf 133603213615283)) (node (lf 51132995624981) (lf 1135012667535818816) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389304373) (lf 1044942872669577284) (lf 8389304373) (lf 8389304373))) (node (node (lf 810733704834072708) (lf 107214597963800) (lf 7305793459875714990136) (lf 810733704834072708)) (node (lf 66524816023577) (lf 100066027552796) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 990866691188293640) (lf 53332555767837) (lf 53332555767837)) (node (lf 1024123) (lf 7231754255613330292744) (lf 1024123) (lf 1024123))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868501719538221060) (lf 12080283700) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8929278100447367282850) (lf 945860935041040404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 909801898767892488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3375433) (lf 7231925398996240449556) (lf 1122313)) (node (lf 10994736874783047434250) (lf 131954482479188) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120959836651660) (lf 7084387492795500675124) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211023) (lf 1044940128319766570) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 3309941) (lf 882795694166409252) (lf 1187857)) (node (lf 3557187605) (lf 1116978477548142616) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748119) (lf 1135020364117213262) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 1044943978019749958) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 10469531676) (lf 990910677626093624) (lf 13745439023113)) (node (lf 102816351084699) (lf 7379508363183486566428) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1004396184787566604) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 8559955857719852957704) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 878301994572759086) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 136351656640566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1004396186398179364) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7453151215494289850380) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 6125057699778824273932) (lf 155653)) (node (lf 1564823) (lf 1008913530592428078) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 12482936890) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927719) (lf 882810541331480612) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205138888510980100) (lf 3260747) (lf 8117369114535909539860) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 1008923977362178134) (lf 12550758539) (lf 12550758539)) (node (lf 12322920488879339945998) (lf 8264979113515059462196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 882803389875388466) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784716) (lf 3506553) (lf 972888581192892452) (lf 1224996691971784716)) (node (lf 3825639445) (lf 12885426200) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061571270) (lf 1008926169741606996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 945866985240674378) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 837759151358033948) (lf 7453376426261984362564) (lf 10330428900450345598996)) (node (lf 1126004372998078634) (lf 6863008536317934354460) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778331) (lf 882810539720867852) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 7305649318299359805448) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3260709) (lf 7748461250260765179916) (lf 1204363)) (node (lf 10805813393) (lf 981891933365026870) (lf 10805813393) (lf 10805813393)) (node (lf 13490512069) (lf 113263120072776) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 1004423674189283364) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033517067) (lf 3490135) (lf 8560172037099036901396) (lf 5033517067)) (node (lf 11745452175) (lf 864770297587499024) (lf 11745452175) (lf 11745452175)) (node (lf 1843401) (lf 1008905279020630068) (lf 1843401) (lf 1843401)) (node (lf 16175194345) (lf 1004410481391730744) (lf 16175194345) (lf 16175194345))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 972878685990748202) (lf 5570453523)) (node (lf 31339772698647) (lf 1008905279020367896) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 860264503768612872) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 990907379560972370) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 8560280149878373056580) (lf 14698127515)) (node (lf 1564735) (lf 1008892084881096732) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 990868890211549196) (lf 17248821465) (lf 17248821465)) (node (lf 8658067577) (lf 972875385174114312) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 972892977628856332) (lf 9463472261)) (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 16643981396) (lf 15638143177) (lf 15638143177)) (node (lf 1117024664621449416) (lf 909832139229970470) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 990910675210174484) (lf 1206980094170578948)) (node (lf 32439284424723) (lf 119856431841296) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020456222141603906) (lf 864793388674187322) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315731) (lf 909834883244310596) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801155093) (lf 1008913528579162128) (lf 882803390747803698) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 113255335444504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 891817738707189768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1044956072647655516) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361933) (lf 12886237248) (lf 118760812675146) (lf 6241361933)) (node (lf 1597507) (lf 117659421818926) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 1004400583371014164) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 8560172030501967134728) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 747678909252026388) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 113262784577614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772377291) (lf 8855247898978539700270) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 882798991828877354) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154239499) (lf 3342701) (lf 7305739405685070168100) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 1008885487811330064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995510293) (lf 9298239982621621616704) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936099872574701620) (lf 122608700719172) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 3691192343) (lf 13086916632) (lf 882806689282687032) (lf 3691192343)) (node (lf 105565532897460) (lf 10469670940) (lf 105565532897460) (lf 105565532897460)) (node (lf 12839492374438441861148) (lf 122604674187272) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1024109) (lf 8559919828922833928200) (lf 1024109) (lf 1024109))) (node (node (lf 221207) (lf 15033983072) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 136351522422836) (lf 13490495621) (lf 13490495621)) (node (lf 7047258149) (lf 990873288258060308) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 990910674404868104) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3473689) (lf 972867688861040652) (lf 155659)) (node (lf 8191210140627507527822) (lf 963877534721294388) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 131953878499386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 891802892548751396) (lf 16577798375) (lf 16577798375))) (node (node (lf 900799099506311300) (lf 3440975) (lf 7305739396888977145876) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 1008926174237950042) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 864790090139303988) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 909832140035276850) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940489) (lf 3416479) (lf 118758262538276) (lf 9731940489)) (node (lf 3557072917) (lf 14362001432) (lf 3557072917) (lf 3557072917)) (node (lf 9076798001593970114710) (lf 1135030259721961556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 118760812568650) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269787) (lf 927831143905607708) (lf 8560181070686570725444) (lf 1269787)) (node (lf 4362559517) (lf 837755298235498524) (lf 4362559517) (lf 4362559517)) (node (lf 1827035) (lf 891789698409218060) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 8560027915313891016712) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 828739304498331660) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1080971125167358006) (lf 15100813457) (lf 15100813457)) (node (lf 14564270279) (lf 131954818023496) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960349040712) (lf 105014367191076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476787339) (lf 3490139) (lf 972886381095862292) (lf 11476787339)) (node (lf 16040452239) (lf 702640712344371216) (lf 16040452239) (lf 16040452239)) (node (lf 1843345) (lf 8265123228703135580212) (lf 1843345) (lf 1843345)) (node (lf 1974505) (lf 1004418177973239864) (lf 1974505) (lf 1974505))) (node (node (lf 14161191059) (lf 9664225296) (lf 8117450191423830261802) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 864791188308672536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 1004384089891045384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302006923448) (lf 115461539594322) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111115) (lf 12080930868) (lf 8117477228414757322822) (lf 14698111115)) (node (lf 516143) (lf 9298140883638609985564) (lf 516143) (lf 516143)) (node (lf 876645) (lf 105012756578316) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7231952413996934955016) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 8560280119092047478796) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 963875884313002048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 122610043371558) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155211) (lf 3228003) (lf 990873289130475540) (lf 1155211)) (node (lf 92487031319406406334308386) (lf 138548129792016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970954113218) (lf 1008908577555513402) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389599347) (lf 1004418178778546244) (lf 8389599347) (lf 8389599347))) (node (node (lf 83418980840616371454885892) (lf 1135014318145765392) (lf 972892980178993202) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 131948912214040) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817045) (lf 1004413776705437704) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 122610311331932) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 13423108168) (lf 8560280157574954451026) (lf 88521223348365)) (node (lf 680003) (lf 136351119769646) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 882786897200971796) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 972886380290555912) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 7305676346494193844244) (lf 13355786375)) (node (lf 819750800901554310) (lf 1080977173353726030) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810635) (lf 6863008549512073887796) (lf 1810635) (lf 1810635)) (node (lf 1639371844329750628) (lf 909832139498405930) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745239183) (lf 3457393) (lf 8117396144929766834212) (lf 11745239183)) (node (lf 3825639475) (lf 9298140877041540218896) (lf 3825639475) (lf 3825639475)) (node (lf 1761367) (lf 8043744296414825070664) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 123158389325848) (lf 891813888537444408) (lf 5838921751)) (node (lf 136352328261814) (lf 131951865233436) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103322218715) (lf 860277698176778252) (lf 139103322218715) (lf 139103322218715)) (node (lf 17181942010) (lf 6789068426640514777096) (lf 17181942010) (lf 17181942010))) (node (node (lf 778255) (lf 16644333688) (lf 778255) (lf 778255)) (node (lf 47834058006599) (lf 109963377180726) (lf 47834058006599) (lf 47834058006599)) (node (lf 827461) (lf 105013293449236) (lf 827461) (lf 827461)) (node (lf 3178765) (lf 990866692060708872) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 7231889365801174908940) (lf 1106053)) (node (lf 4362346525) (lf 1080962877555081268) (lf 4362346525) (lf 4362346525)) (node (lf 1646665) (lf 113262583201856) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1004413778584485924) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3162451) (lf 8117396136133673811988) (lf 1138699)) (node (lf 1351821) (lf 1135026961187029027) (lf 1351821) (lf 1351821)) (node (lf 1695945) (lf 9298023803242437673012) (lf 1695945) (lf 1695945)) (node (lf 62129856946281) (lf 990896933328093234) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1319057) (lf 3441023) (lf 972878685722312742) (lf 1319057)) (node (lf 101716973625493) (lf 16643981336) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930377) (lf 9150666047623862812768) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872528070710259417144) (lf 1004423676739420234) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 909834884116725828) (lf 6107144219)) (node (lf 8389091357) (lf 864776895999770652) (lf 8389091357) (lf 8389091357)) (node (lf 70925010313249) (lf 1004413776973873164) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056383) (lf 6789167505832317108232) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 972885281047347212) (lf 2483101701)) (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 119310502125705) (lf 123159127523406) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803301) (lf 860285396503117862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3277149) (lf 7748542319452104507412) (lf 7453250302387237781643)) (node (lf 1433745) (lf 98965710602256) (lf 1433745) (lf 1433745)) (node (lf 1080987069697294480) (lf 9298239976024551850036) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1007731) (lf 122610043519032) (lf 1007731) (lf 1007731))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 7231952437086679138354) (lf 14161240211)) (node (lf 135802102669491) (lf 864793387331960856) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 1004393985495842824) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 120960775348316) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378253) (lf 12215148598) (lf 8560235114981610897478) (lf 1946378253)) (node (lf 1564847) (lf 9298275991627431346204) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 738671709124853780) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 972878683709046792) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 6789140490831622602772) (lf 13221666949)) (node (lf 1026919682161262724) (lf 1135012670153392192) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12175328519692063694914) (lf 131956428636256) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266859) (lf 1044940128051331110) (lf 8255266859) (lf 8255266859))) (node (node (lf 10537246853) (lf 3178857) (lf 972868789983297572) (lf 10537246853)) (node (lf 100617462112403) (lf 810727103401459728) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929206034056095482002) (lf 9298059838636526469184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389599285) (lf 990899676537126980) (lf 8389599285) (lf 8389599285))) (node (node (lf 85771907383428) (lf 548888) (lf 8560280139982768406578) (lf 85771907383428)) (node (lf 35737953542169) (lf 1135039055815114776) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294557) (lf 118756383383560) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298289549712696230074) (lf 5460866824533992112136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 688163) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 909832138022010900) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 972888579313844232) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 8560054943508725055508) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 119859854393428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613965) (lf 8855256909476329340980) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 122610043404330) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3178869) (lf 7748515306650433257508) (lf 11745222791)) (node (lf 434227) (lf 837755296490422296) (lf 434227) (lf 434227)) (node (lf 12618104422856248573974) (lf 981897974504915022) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 990900782491205702) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 138551552344088) (lf 972892980581646392) (lf 14429642887)) (node (lf 3959840795) (lf 6715425576528734748700) (lf 3959840795) (lf 3959840795)) (node (lf 139103053766813) (lf 747674510333100044) (lf 139103053766813) (lf 139103053766813)) (node (lf 17181941980) (lf 7748299118475156291592) (lf 17181941980) (lf 17181941980))) (node (node (lf 1319055) (lf 16912769148) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 119858981978166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241445) (lf 747687704472633380) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 6567707499954620760076) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 7453286323483111211020) (lf 1597573)) (node (lf 6509830169) (lf 864791194952532022) (lf 6509830169) (lf 6509830169)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 118758262431780) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033271307) (lf 3359063) (lf 7453367392674450538516) (lf 5033271307)) (node (lf 61026049810471) (lf 1117024662070427760) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101190345) (lf 9298059832039456702516) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200723052) (lf 105015306715186) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422740499) (lf 117660831105059) (lf 882796793678037030) (lf 3422740499)) (node (lf 99517749035156) (lf 864790088797028376) (lf 99517749035156) (lf 99517749035156)) (node (lf 136354006221000) (lf 105012756471820) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956185305) (lf 111057922941002) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6107389979) (lf 1008913529384468508) (lf 945863681135755332) (lf 6107389979)) (node (lf 8389042205) (lf 9298059818845317169180) (lf 8389042205) (lf 8389042205)) (node (lf 12987084341976450695200) (lf 118760074739724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 8560054936911655288840) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 972886380558991372) (lf 4630618117)) (node (lf 1351843) (lf 1008908582051905594) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 14362001492) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664621465828) (lf 882810541465698342) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 972892978165727252) (lf 9887580933094851559428)) (node (lf 1974417) (lf 109960827043856) (lf 1974417) (lf 1974417)) (node (lf 63228026216531) (lf 8855301946572114755638) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 891820491177246788) (lf 8255332403) (lf 8255332403))) (node (node (lf 46730922074131) (lf 927848735286345744) (lf 7453367409167124955186) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 1080969471201902616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407855771) (lf 1004403881100640264) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255266907) (lf 127558315868264) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129505521677) (lf 12483584058) (lf 8560280150977884684358) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 105564793733166) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 860280997248581652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050849) (lf 7453367386077380771848) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 6567788569145960087572) (lf 1543577607)) (node (lf 56628003266567) (lf 981894683016511560) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 138554572243056) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 860285396771553322) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3178861) (lf 7305712384087305895972) (lf 1140973579)) (node (lf 102816619585683) (lf 9297978747454954586128) (lf 102816619585683) (lf 102816619585683)) (node (lf 5704933445) (lf 8265123235300205346880) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172049240148) (lf 1044957722250641476) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 98966516703364) (lf 107214866432024) (lf 7748515317645549535288) (lf 98966516703364)) (node (lf 106115288719541) (lf 102265050841116) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057693) (lf 1004423672310235144) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615725) (lf 7305541231908302716936) (lf 8389615725) (lf 8389615725))) (node (node (lf 990879889489035404) (lf 14362894422) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940559313576148996) (lf 117659824472116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 972892977360420872) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 7305712375291212873748) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 136352529055828) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 7379535397975390371892) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 105014769844266) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 3342709) (lf 972886382169604132) (lf 9346855575561)) (node (lf 3825639461) (lf 11677319192) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415303) (lf 8265105228598277226574) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 13087506460) (lf 1044953873154637880) (lf 31337759301641)) (node (lf 138001260109995) (lf 810733700471226396) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 860285394758287372) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 666607518889443336) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 927848737299611694) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 138550679928886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 860285396368900132) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 7748299120674179547148) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3326229) (lf 6789140486433576091660) (lf 286725)) (node (lf 1826967) (lf 1116999921649516590) (lf 1826967) (lf 1826967)) (node (lf 118211393151111) (lf 117660227125306) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 882795693293994020) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143286557491204) (lf 3293515) (lf 8560090972305744085012) (lf 9740205143286557491204)) (node (lf 15772115115) (lf 1080981571400237142) (lf 15772115115) (lf 15772115115)) (node (lf 12322920488879339913230) (lf 9297996781644673400884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 1004410480989077554) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784712) (lf 3539321) (lf 972892979239469092) (lf 1224996691971784712)) (node (lf 3557072917) (lf 13422362648) (lf 3557072917) (lf 3557072917)) (node (lf 8191327264458147414166) (lf 1135026961187029076) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 945866978798223434) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 878304192388087836) (lf 7748524331441874059332) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 9297978754052024352796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778327) (lf 882782499154460684) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 7453223270889304653832) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3309861) (lf 972878683977482252) (lf 1597579)) (node (lf 12953329821) (lf 1008906383028650038) (lf 12953329821) (lf 12953329821)) (node (lf 119310502125765) (lf 13422461000) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 1044940127917113380) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3539287) (lf 882786898073387028) (lf 9597722763)) (node (lf 16040452267) (lf 1008885487810838544) (lf 16040452267) (lf 16040452267)) (node (lf 1974473) (lf 1080962874132299828) (lf 1974473) (lf 1974473)) (node (lf 1974511) (lf 891817741928415288) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 878287698908119056) (lf 7305793452179133595690) (lf 10134659219)) (node (lf 65424767508519) (lf 1080962874132037656) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626206978123) (lf 630578720997998600) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410315186360) (lf 990907373118521426) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627475) (lf 11678277678) (lf 990899677409542212) (lf 12550627475)) (node (lf 532543) (lf 1116978477548601372) (lf 532543) (lf 532543)) (node (lf 15101272225) (lf 1004423672578670604) (lf 15101272225) (lf 15101272225)) (node (lf 8658067569) (lf 8117369107938839773192) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 990910674673303564) (lf 10000343173)) (node (lf 1315079680977813508) (lf 1135009371618508858) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14564270217) (lf 16912449620) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 909818390569893926) (lf 1925227) (lf 1925227))) (node (node (lf 1206980094371930116) (lf 3539297) (lf 1044953870738718740) (lf 1206980094371930116)) (node (lf 63225878470707) (lf 123154966773776) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438002440724053245970) (lf 8265006138411358617658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 1004413780731969604) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801187861) (lf 1080953530431176720) (lf 972886383109128242) (lf 46732801187861)) (node (lf 1515577) (lf 117653516222488) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 1004411577682149384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1044956066809110620) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127537679366701088780) (lf 12885450816) (lf 990910679370924114) (lf 85837127537679366701088780)) (node (lf 565315) (lf 119858445107246) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 860288693830090772) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 882780301003620360) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 6567806583544469602324) (lf 9597689991)) (node (lf 100617059360903) (lf 963883583041880142) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 9297969756748374245422) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930661) (lf 1004410480452206634) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3285391) (lf 7453313358275015016484) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 1116971880478834704) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241820693) (lf 927851480038883400) (lf 6241820693) (lf 6241820693)) (node (lf 13724936103171109584948) (lf 909835989198389318) (lf 13724936103171109584948) (lf 13724936103171109584948))) (node (node (lf 5838675991) (lf 117658683621400) (lf 7748524324844804292664) (lf 5838675991)) (node (lf 1116998273120780468) (lf 117658213859356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839492372788973043740) (lf 860268902083624972) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1024093) (lf 6051198663690790535176) (lf 1024093) (lf 1024093))) (node (node (lf 221199) (lf 16107462768) (lf 221199) (lf 221199)) (node (lf 15369543813) (lf 138550545711156) (lf 15369543813) (lf 15369543813)) (node (lf 893029) (lf 1004423673115541524) (lf 893029) (lf 893029)) (node (lf 3227913) (lf 1044953869933412360) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286731) (lf 3490073) (lf 6789149493632830849036) (lf 286731)) (node (lf 1318945) (lf 981891933230809140) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1004411579561197604) (lf 15638257863) (lf 15638257863))) (node (node (lf 109960357789828) (lf 3457359) (lf 7453313349478921994260) (lf 109960357789828)) (node (lf 1400997) (lf 1008926176385433690) (lf 1400997) (lf 1400997)) (node (lf 13893165199) (lf 8265006135112823734324) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 1004418177570586674) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 3359103) (lf 8560280132286187012132) (lf 9731940489)) (node (lf 101716973740197) (lf 14630469656) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 1117024657037197396) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295481) (lf 122610043666506) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378259) (lf 927848736091652124) (lf 891820485607211076) (lf 1946378259)) (node (lf 8389140539) (lf 8264979100320919928860) (lf 8389140539) (lf 8389140539)) (node (lf 1827031) (lf 1004411577950584844) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 738665112927502344) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3227943) (lf 7305793435686459179020) (lf 1089541)) (node (lf 15101075617) (lf 1116999922186387510) (lf 15101075617) (lf 15101075617)) (node (lf 15638012103) (lf 136352864600136) (lf 15638012103) (lf 15638012103)) (node (lf 13282196222757368004680) (lf 90167202013220) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11476885643) (lf 3539291) (lf 8117459186528457113620) (lf 11476885643)) (node (lf 96218744414351) (lf 8264843985735028801552) (lf 96218744414351) (lf 96218744414351)) (node (lf 1974417) (lf 9298140896832749518900) (lf 1974417) (lf 1974417)) (node (lf 2105585) (lf 118759604346936) (lf 2105585) (lf 2105585))) (node (node (lf 12013723795) (lf 13087408144) (lf 8560172049193664806954) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 1080963973643681816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 860277697908342792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058409375531192) (lf 115455969452114) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14698373275) (lf 12080144436) (lf 8560199086184591867974) (lf 14698373275)) (node (lf 1581247) (lf 9150593952646429409308) (lf 1581247) (lf 1581247)) (node (lf 942181) (lf 76973062479884) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 7305739390291907379208) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 990868891083964428) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 1008911880586788928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 123159932829786) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 990896932522786854) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3260771) (lf 1044916484659019796) (lf 10537279629)) (node (lf 92487031301390908245950482) (lf 6641611572038928285712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 981902380672499858) (lf 1135009369000935482) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121114709) (lf 118760409915460) (lf 8121114709) (lf 8121114709))) (node (node (lf 99516339626131) (lf 107212852920344) (lf 945853785531105330) (lf 99516339626131)) (node (lf 35737953558553) (lf 138546787287064) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725987057755) (lf 945860934235734024) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 127556167499880) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 13422362691) (lf 1044956074325377116) (lf 121506840682645)) (node (lf 1614019) (lf 138550143057966) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1004410478975811604) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8117459179931387346952) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7453250299084138692628) (lf 11208351879)) (node (lf 1035927981531652258) (lf 1117005970372755534) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663117) (lf 7084369478396991160372) (lf 1663117) (lf 1663117)) (node (lf 1639378441600868458) (lf 1004413778987139114) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892722831) (lf 3482023) (lf 8560118002699601379364) (lf 13892722831)) (node (lf 31339638579237) (lf 9298167898639304491024) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 8265123239698251857992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147447) (lf 118760544919622) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 131952334995480) (lf 972888582535069752) (lf 12282159251)) (node (lf 136352328261812) (lf 136349911810076) (lf 136352328261812) (lf 136352328261812)) (node (lf 123709890977949) (lf 738667311078342668) (lf 123709890977949) (lf 123709890977949)) (node (lf 140754468946140) (lf 7231790284410349322248) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 86441664369572614215221262) (lf 16643981379) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630151028807) (lf 113261912113206) (lf 56630151028807) (lf 56630151028807)) (node (lf 827429) (lf 81371108990996) (lf 827429) (lf 827429)) (node (lf 3244301) (lf 1044909887589253128) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 8560054939110678544396) (lf 1138821)) (node (lf 6509830173) (lf 1135006070465912884) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 12885590080) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 945860936114782244) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3227987) (lf 8560117993903508357140) (lf 1006739467)) (node (lf 11409850508) (lf 1080987068958376032) (lf 11409850508) (lf 11409850508)) (node (lf 1843407) (lf 900818887158333492) (lf 1843407) (lf 1843407)) (node (lf 70926084186217) (lf 1004423675128807474) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 3506559) (lf 8117396146029278461990) (lf 1204243)) (node (lf 828761849185206420) (lf 16912449560) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1117015867454570696) (lf 9298240000213807661152) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775456473) (lf 1044946177043005514) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3959644179) (lf 981874339434151964) (lf 972892981386952772) (lf 3959644179)) (node (lf 4362510365) (lf 8265006121918684200988) (lf 4362510365) (lf 4362510365)) (node (lf 1585337444088922204) (lf 945860934504169484) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023663) (lf 7231889363602151653384) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 8117450174931155845132) (lf 4630585349)) (node (lf 319523) (lf 107214866645050) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 131955220676686) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 1004400584578973734) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3342685) (lf 972888580119150612) (lf 1155085)) (node (lf 1974447) (lf 100065222246416) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 7084387493895012302902) (lf 1728595) (lf 1728595)) (node (lf 942163) (lf 990893079265796152) (lf 942163) (lf 942163))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 7305739413381651562546) (lf 14161436819)) (node (lf 101717107859607) (lf 1135009369000722456) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139035) (lf 860280996443275272) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 122610312216668) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 12214362166) (lf 990910678565617734) (lf 51129237069837)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 876579) (lf 1004392886789505044) (lf 876579) (lf 876579)) (node (lf 8657838145) (lf 8117396129536604045320) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221798021) (lf 3326269) (lf 7231862348601457147924) (lf 13221798021)) (node (lf 1368103) (lf 927851487487967304) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 136354475212896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 105014501408806) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155205) (lf 3211625) (lf 747687705345048612) (lf 1155205)) (node (lf 133602945179827) (lf 8264952072126085890064) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995625029) (lf 963875879145603136) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121000021) (lf 1004423676336767044) (lf 8121000021) (lf 8121000021))) (node (node (lf 98966516703378) (lf 1597464) (lf 990889781804892210) (lf 98966516703378)) (node (lf 66524816023605) (lf 95667980976156) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 122610043125768) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 6051162634893771505672) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 688195) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 109963242962996) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 909808494965243924) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 8117477194329896861704) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 765693307761541140) (lf 13356032135)) (node (lf 1400875) (lf 123156241842260) (lf 1400875) (lf 1400875)) (node (lf 1810573) (lf 9150404814656219037748) (lf 1810573) (lf 1810573)) (node (lf 7584211051) (lf 990896932791222314) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892968591) (lf 3228021) (lf 972885282657959972) (lf 13892968591)) (node (lf 29140480991253) (lf 864776894657298456) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 1008919572671791182) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 990900776048754758) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 10469269532) (lf 8117513249515194957880) (lf 14429905047)) (node (lf 8254873651) (lf 6862999529118679597084) (lf 8254873651) (lf 8254873651)) (node (lf 16980386013) (lf 1004393985764278284) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 972858892499451912) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 16912449603) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 123157516910646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369543845) (lf 1004393987374891044) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 6789068428839538032652) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 972875385442549772) (lf 1138823)) (node (lf 4362346513) (lf 900827140072210486) (lf 4362346513) (lf 4362346513)) (node (lf 1477237857281687620) (lf 131954281152576) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1908841) (lf 122610043355172) (lf 1908841) (lf 1908841))) (node (node (lf 5033287691) (lf 3408215) (lf 7748515297854340235284) (lf 5033287691)) (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174932169) (lf 8265069185507607035956) (lf 16174932169) (lf 16174932169)) (node (lf 1657395039200723048) (lf 122607492759602) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570224147) (lf 119859854393379) (lf 972886382303821862) (lf 5570224147)) (node (lf 101167217803412) (lf 98961684070424) (lf 101167217803412) (lf 101167217803412)) (node (lf 1117015867454570696) (lf 122605479125012) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956185273) (lf 122609103372362) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 1080953531236483100) (lf 990910678431400004) (lf 10537361555)) (node (lf 1423172670513905692) (lf 7896134290838605381660) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1585337444088922144) (lf 118756651819020) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958079) (lf 6789203534629336137736) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 8117459182130410602508) (lf 2483200005)) (node (lf 1368227) (lf 1008913531397734458) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 14630469716) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 882796792805621798) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 8117513229723985657876) (lf 9887580933094851559428)) (node (lf 16174817425) (lf 113259361976336) (lf 16174817425) (lf 16174817425)) (node (lf 50033618214931) (lf 9150449851752004452406) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 891820484734795844) (lf 7718199347) (lf 7718199347))) (node (node (lf 29139004497941) (lf 107212048072720) (lf 972885283597484082) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1116998268757737496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407790235) (lf 882810539452432392) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255266875) (lf 14497079404) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946329101) (lf 12482797626) (lf 1044943972449714246) (lf 1946329101)) (node (lf 12953526433) (lf 109962840309806) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 765693306889125908) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 7748515291257270468616) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 6789149498030877360148) (lf 2617319431)) (node (lf 56628540137479) (lf 1008916280780783688) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698537163) (lf 138555109113976) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 860288695306485802) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3244397) (lf 972875387053162532) (lf 1140973575)) (node (lf 133602945163411) (lf 8265006115321614434320) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 9298140903429819285568) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172049240116) (lf 107759387836479) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 1237015) (lf 105564055535640) (lf 972885284000137272) (lf 1237015)) (node (lf 136901614297269) (lf 105563585773596) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718556701) (lf 1044940126038065160) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067565) (lf 7748263089678137262088) (lf 8658067565) (lf 8658067565))) (node (node (lf 270359) (lf 14631067738) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 119858847760436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 118760074805268) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8117513223126915891208) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 7453286327881157722132) (lf 13745036271621)) (node (lf 12550791339) (lf 138546787287075) (lf 12550791339) (lf 12550791339)) (node (lf 61028197556295) (lf 7600896326860307644468) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 122606955888682) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3252619) (lf 8117459195324550135844) (lf 18143082815497)) (node (lf 466997) (lf 12080021528) (lf 466997) (lf 466997)) (node (lf 119311441649815) (lf 8265123242996786741326) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 108864469827654) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 878297595318222876) (lf 118759604715576) (lf 18143619751945)) (node (lf 138001260109979) (lf 8043591149838238384156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 1004400582834143244) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 6567779555349635563528) (lf 974943) (lf 974943))) (node (node (lf 1564827) (lf 107214061338670) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 105565599039546) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 1004400584444756004) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 972858892767887372) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548869) (lf 3375385) (lf 7231862344203410636812) (lf 548869)) (node (lf 1564815) (lf 878301994975412276) (lf 1564815) (lf 1564815)) (node (lf 127008023044231) (lf 119859250413626) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1004410480049553444) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174032212100) (lf 3342667) (lf 801722104780570644) (lf 79174032212100)) (node (lf 102816082649227) (lf 1117010368419266646) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893198023) (lf 7379562419573154644020) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 891817741525762098) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971768328) (lf 3187075) (lf 990910676283916324) (lf 1224996691971768328)) (node (lf 434213) (lf 13825064984) (lf 434213) (lf 434213)) (node (lf 9076798002144061571222) (lf 1080987063388209236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 1004418179181199434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 864780749122306076) (lf 972886384317087812) (lf 10330428900450345598984)) (node (lf 1126004372998013082) (lf 7084387479601361141788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 778319) (lf 1004410478438940684) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 972867688592605192) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3326245) (lf 8117396131735627300876) (lf 1335443)) (node (lf 15100813469) (lf 1008913531129298998) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147973) (lf 119860189937736) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 1044925280483532836) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476770955) (lf 3359067) (lf 7453376399873705295892) (lf 11476770955)) (node (lf 11745419407) (lf 85771570872336) (lf 11745419407) (lf 11745419407)) (node (lf 1646737) (lf 1135006070466052148) (lf 1646737) (lf 1646737)) (node (lf 17248952553) (lf 1004411580903374904) (lf 17248952553) (lf 17248952553))) (node (node (lf 10403094675) (lf 9663963152) (lf 7453367404769078444074) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 1116991671687872536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398212635) (lf 1004379691844468744) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315055288) (lf 1004423677276291154) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14698111123) (lf 13087653934) (lf 1044942872938086468) (lf 14698111123)) (node (lf 516155) (lf 1134992876326518812) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 1044940126306500620) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 8560090965708674318344) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 1044953870201847820) (lf 11074084997)) (node (lf 1315106070263537698) (lf 927847087293972544) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15638012041) (lf 123159664394326) (lf 15638012041) (lf 15638012041)) (node (lf 7449976939) (lf 1004413778718703654) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 3162467) (lf 118757188796436) (lf 10537246859)) (node (lf 63225878437907) (lf 131951059927056) (lf 63225878437907) (lf 63225878437907)) (node (lf 102158438020455122562727954) (lf 9298023806540972556346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 945863686705791044) (lf 16309182643) (lf 16309182643))) (node (node (lf 83417800140907063963435012) (lf 1080971122617221136) (lf 8560181060790966075442) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 119852807913496) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 909832137216704520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 120959097733212) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 13087801408) (lf 1044953874899468370) (lf 86322065875085)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 1004403881905946644) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 7453376393276635529224) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 6789167512429386874900) (lf 10134560903)) (node (lf 127005875364007) (lf 981897981551394894) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 9297978763947629002798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 891817740988891178) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3375473) (lf 7748461263454904713252) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1134986279256752144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704818709) (lf 1117002666804412488) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 117660831105048) (lf 972886383511781432) (lf 3691175955)) (node (lf 1116998273120780468) (lf 119857237147676) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839492374438441811996) (lf 666609717040283660) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389501021) (lf 6272559592575707807752) (lf 8389501021) (lf 8389501021))) (node (node (lf 188431) (lf 16107724912) (lf 188431) (lf 188431)) (node (lf 1026930679425286276) (lf 102266795671606) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 1044940126843371540) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 118756383490056) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286739) (lf 3522841) (lf 7231871351402665394188) (lf 286739)) (node (lf 2214830105) (lf 1008905283517022260) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 909832139095752740) (lf 15638257831) (lf 15638257831))) (node (node (lf 109960827576454) (lf 3490127) (lf 7748461254658811691028) (lf 109960827576454)) (node (lf 1400973) (lf 1080983770423492698) (lf 1400973) (lf 1400973)) (node (lf 16040714383) (lf 8855301945472603127860) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 118760075051058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 3383707) (lf 7453313359374526644262) (lf 1187981)) (node (lf 101716973740181) (lf 15033171992) (lf 101716973740181) (lf 101716973740181)) (node (lf 136904298930391) (lf 1135043453861691476) (lf 136904298930391) (lf 136904298930391)) (node (lf 8658034793) (lf 990902981514461258) (lf 8658034793) (lf 8658034793))) (node (node (lf 1946378251) (lf 89620667334684) (lf 972888583340376132) (lf 1946378251)) (node (lf 3959857181) (lf 9297996768450533867548) (lf 3959857181) (lf 3959857181)) (node (lf 1827023) (lf 909832137485139980) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3309863) (lf 7453367388276404027404) (lf 872488965)) (node (lf 1008911880453062800) (lf 1135014320695902262) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512009) (lf 138551887888456) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803303) (lf 122606553235492) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3178845) (lf 8560181044298291658772) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 9297861653864642740240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079625) (lf 8855446060660679245876) (lf 16175079625) (lf 16175079625)) (node (lf 1990771) (lf 118760075100216) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 878297594512916496) (lf 8560181056392919564330) (lf 14161207443)) (node (lf 101717107957927) (lf 1116992771199516696) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 738665112055087112) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 122609640243282) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 13087703092) (lf 972892981521170502) (lf 8043618171440365453450)) (node (lf 1564859) (lf 9298167905236374257692) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 122604942622732) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 7453313342881852227592) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 1044912086612508684) (lf 13221601413)) (node (lf 12148056197) (lf 1080969474624847936) (lf 12148056197) (lf 12148056197)) (node (lf 50033081278475) (lf 131956025983066) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960523) (lf 990883183862710310) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537279629) (lf 3309923) (lf 6789149506826970382372) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 6862999522521609830416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089988771729391762) (lf 9298140900131284402234) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389550133) (lf 122610043617348) (lf 8389550133) (lf 8389550133))) (node (node (lf 99516339626117) (lf 286744) (lf 1044953872751984690) (lf 99516339626117)) (node (lf 66524816023607) (lf 1008926169741606936) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 118756383121416) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 127550597431391) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 13423370312) (lf 120960775454812) (lf 121506572181645)) (node (lf 1630403) (lf 100067638165556) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 891817739512496148) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 891787500258377736) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 972870987932844052) (lf 13355835527)) (node (lf 1035923583015338118) (lf 117660831105108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722117) (lf 819754093865517108) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441399517284) (lf 1004418177033715754) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745222795) (lf 3506545) (lf 828752498637864996) (lf 11745222795)) (node (lf 3825639475) (lf 10469212184) (lf 3825639475) (lf 3825639475)) (node (lf 12617996332616565440534) (lf 9298167929425630068808) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986896983) (lf 118760544133190) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642899) (lf 131954482479128) (lf 8117477220718175928376) (lf 14429642899)) (node (lf 1531963) (lf 138548935098396) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1004392886252634124) (lf 16980353243) (lf 16980353243)) (node (lf 140754468946140) (lf 7305577260705321746440) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1319067) (lf 16644595832) (lf 1319067) (lf 1319067)) (node (lf 56630687948871) (lf 12214501430) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 122605479493652) (lf 6778560549) (lf 6778560549)) (node (lf 3260685) (lf 6051198665889813790732) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 6789203536828359393292) (lf 1204357)) (node (lf 2214797329) (lf 1135014320561684532) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1004418176631062564) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812045835) (lf 3277139) (lf 828743702544842772) (lf 1812045835)) (node (lf 1433647) (lf 1117015865977405536) (lf 1433647) (lf 1433647)) (node (lf 1974479) (lf 8265042163909842763828) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323242088) (lf 1044940128856637490) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3539327) (lf 7748515307749944885286) (lf 3422724115)) (node (lf 101167217918116) (lf 819754091852234776) (lf 101167217918116) (lf 101167217918116)) (node (lf 123159866687688) (lf 9298276029010826690656) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775456441) (lf 1044946171204460618) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127827) (lf 981891931620196380) (lf 8117513256112264724548) (lf 6107127827)) (node (lf 8389140533) (lf 9150449837458353291292) (lf 8389140533) (lf 8389140533)) (node (lf 1585320401457348640) (lf 945832893937762316) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023647) (lf 7305676339897124077576) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 8560172032700990390284) (lf 1409392645)) (node (lf 352291) (lf 963877535123947578) (lf 352291) (lf 352291)) (node (lf 14564270277) (lf 136353267253326) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803273) (lf 860288695038050342) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 15944059559947) (lf 3318163) (lf 8560199058696801173524) (lf 15944059559947)) (node (lf 1581201) (lf 102264245534736) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 9297996782744185028662) (lf 50033618231379) (lf 50033618231379)) (node (lf 942131) (lf 105015709368376) (lf 942131) (lf 942131))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 972878686527619122) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 105558753935384) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 860285394489851912) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 127557845901416) (lf 8255332443) (lf 8255332443))) (node (node (lf 18143888187405) (lf 13087719478) (lf 1044953874094161990) (lf 18143888187405)) (node (lf 4362543137) (lf 100067235512366) (lf 4362543137) (lf 4362543137)) (node (lf 942147) (lf 860278798225293332) (lf 942147) (lf 942147)) (node (lf 17249050873) (lf 8560117987306438590472) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7748371182666264117268) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 109964249694280) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 138553498501216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943819) (lf 91266713640998) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286285) (lf 3309929) (lf 6789203550022498926628) (lf 1286285)) (node (lf 102816485367955) (lf 8855247882485865283600) (lf 102816485367955) (lf 102816485367955)) (node (lf 6241820755) (lf 1008911876090396736) (lf 6241820755) (lf 6241820755)) (node (lf 8120868917) (lf 1044942878508122180) (lf 8120868917) (lf 8120868917))) (node (node (lf 98966046916740) (lf 107214061027352) (lf 1044932977333436466) (lf 98966046916740)) (node (lf 66524279119897) (lf 98966515908636) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 990896930509520904) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615725) (lf 6789032397843495747592) (lf 8389615725) (lf 8389615725))) (node (node (lf 990879889489084556) (lf 1597524) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565910847266882) (lf 113261777895476) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1597603) (lf 1004413777510744084) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 8560199052099731406856) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 6789203541226405904404) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 123158389325908) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832672909) (lf 9297978767246163886132) (lf 14832672909) (lf 14832672909)) (node (lf 7584211047) (lf 1004423674591936554) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842263877932630150) (lf 3277173) (lf 8560172045895129923620) (lf 7600842263877932630150)) (node (lf 3557187621) (lf 1008892084880637976) (lf 3557187621) (lf 3557187621)) (node (lf 135804250415315) (lf 1117005965339295822) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 945857084065988664) (lf 963870385950048390)) (node (lf 3959775259) (lf 7084360458003596869660) (lf 3959775259) (lf 3959775259)) (node (lf 15101304989) (lf 860280996711710732) (lf 15101304989) (lf 15101304989)) (node (lf 1056879) (lf 8117233999950018412552) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 16913031292) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 131953610063926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127558718357668) (lf 860280998322323492) (lf 127558718357668) (lf 127558718357668)) (node (lf 3440913) (lf 7231790286609372577804) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 8560090967907697573900) (lf 1204359)) (node (lf 6509830161) (lf 927848737836482614) (lf 6509830161) (lf 6509830161)) (node (lf 1477220814650114056) (lf 136352327729216) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 66528037642343) (lf 990896932388569124) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885902347) (lf 3424599) (lf 972885281584218132) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 702640708586242064) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13893181585) (lf 9298086853637220974644) (lf 13893181585) (lf 13893181585)) (node (lf 1657395039200706664) (lf 882810542673657912) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422773267) (lf 136352529055779) (lf 972888581327110182) (lf 3422773267)) (node (lf 1499191) (lf 963869282075574296) (lf 1499191) (lf 1499191)) (node (lf 136354476007624) (lf 107764958093380) (lf 136354476007624) (lf 136354476007624)) (node (lf 141303956054201) (lf 118761350226002) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 1044953873959944260) (lf 10537361547)) (node (lf 1423205656265441332) (lf 9298086840443081441308) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 15101305049) (lf 122610043158540) (lf 15101305049) (lf 15101305049)) (node (lf 9445859000902036996286) (lf 7231925392399170682888) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 8560181039900245147660) (lf 4630683653)) (node (lf 1400995) (lf 1080966176089964602) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 15033172052) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 1004410480183771174) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1206973497100812292) (lf 3473761) (lf 8560235087493820203028) (lf 1206973497100812292)) (node (lf 131954281660560) (lf 9664364560) (lf 131954281660560) (lf 131954281660560)) (node (lf 63227757748243) (lf 1008906378532257846) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577880275) (lf 1004411581708681284) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 8117450195821876772914) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 1135012667535654936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 882780300131205128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 14496399455) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 13087752250) (lf 990910678834053194) (lf 51129237020685)) (node (lf 17248559289) (lf 113261375242286) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 1004396185324437524) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 972885280778911752) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764803079) (lf 3506497) (lf 7231871355800711905300) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 1080973874818842696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772278987) (lf 6715425586424339398702) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 1004403883382341674) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3260781) (lf 8117369123332002562084) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 900799095949033488) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5704933397) (lf 8855446067257749012544) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172049109044) (lf 107764958199876) (lf 13724936103172049109044) (lf 13724936103172049109044))) (node (node (lf 1677910035) (lf 109964249595928) (lf 8117450199120411656248) (lf 1677910035)) (node (lf 136902151184567) (lf 109961632350236) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492374438441861204) (lf 105012488142856) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056893) (lf 972854494452875272) (lf 1056893) (lf 1056893))) (node (node (lf 270351) (lf 14631329882) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 123157382692916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 860261) (lf 122610043224084) (lf 860261) (lf 860261)) (node (lf 3326211) (lf 8560235080896750436360) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3195211) (lf 7748434233061047418900) (lf 40133852274697)) (node (lf 11745452171) (lf 138551552344148) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 837768492375031860) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 860288695843356722) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3424633) (lf 8560181053094384680996) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 12214255640) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164807) (lf 9298167932724164952142) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 108858899685446) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 878300893853155356) (lf 8560280143281303289912) (lf 31337759285257)) (node (lf 138001260044443) (lf 8264952078723155656732) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 860288693293219852) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 6789140484234552836104) (lf 909407) (lf 909407))) (node (node (lf 1826971) (lf 963877534318641198) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 109963645616186) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 860288694903832612) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 8117234002149041668108) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p33722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444c93e88310f9a2074928527d849245b405891230c9a08cc049801d0b8a16f413c829704dd49b612480a9204a00e405891230c9a187412185f7046600742ed85c30b7a18048ea881d0f9a231c2dd83c722ce10a4230840c849309242e285c324fa4574024802b24da49fe35a86b722e604d489b526da4da43a49419091007a092493f82330bb6092c41187d911ee49f48ae917d250e11c48bc52878ec213943715283849217142e1926d21d249fc93e915d009200ac08a82330bb616fc09491370d6e091c40e87cd108a0b3c1b7928722460a2c94182a122254a0e124926d21d249fc2e285c324fa4574024802b025244dc11986b70bb645f4123881d0f9a04ac8b9928309ae45e446383cb0c0216ec325846f22d94a1e93690e9046609242e285c324fe49f48ae8049005604a489b86b7022a176c8be8247103a1f3442282cd063e04ac8b988c7079616f432685bb0c0209c488942478466091a942c23300720932941c8230fb223dc93852818c9619aa93fc5c50b860c2c17b9091226e0114094802aa4fb49b48748041078a08cc2ed927d008a4244185923910da1f74412824aa4fb49b48748041046609242ed85c50b8600ac93e886d0fba2094125830b05ee42440949136a4fb0f1491c83df2122136c0959172a4e71934335526d8492011c920c111010d47fe0868086849345f49209123049201ac8b385ff00d2444c02c801f23fe43a42fa915d00760a4c81251ff8c9a000411a85db0b8a17041838247103a1f344148831108a098413d91ff063e0dbc1739136a48301a488982350bb64904874830722fa49b41235241849217d48ae803b24fd0926939924121d249f4891824924ff0a448124249a4e601a4889824922ba01ac8b384150bfe0f1c02c85db07b621943e6887107ee11ec2ed917d07b621a43ea88b10b8616fc929864b22da119c290876308d645e427081c30ac9494e2ed925322f949f69398069222609248ae917d0c9a01ac8b38415078e176c929527b87b619bc93cc86924eb23f446e524180d2444c11a9240849308d42ed85f5049243a2939c06b22ce016400f927522ba49cc93bc5f521d149d641287dd10da20743e688710bfe0f1c2ed85c30b8210541fc83dd09d6136c2679172a4e745f4936c2430c3a176c93685f6a4e30c1c937c7630dc549b641087d511ba11a4935c763244645b292ad255106100962098024a4d321b43ee9267904a4752932c47b090e459c2ff805f07ed498e021923ea4bb1f6447b86e2a4a308cc920c5db24570c1c12646cf8e0a05d419f4025804a45b492e886d0fba20942ed9250804b49041e285db0b7a024c012801d24562194434886d0f9a1f543ee887d118e2374412926322f617cc874917d0466192c337824d08ae1b3c23d85bb081a0fb48b35263803a005420d8fb324c304440455241807600d4920525f903a4752915c3c50bb60f7c2e08025004648e427084db212245e48b984d124be459c20b922b24833ecc9209024a4bf00942e0802309a206ac26785bd003a00547578eb3081a1404078820b039a054a915c521078a024c20b8fb3248e03e48be864b017e48ac22c525d878a176c2e08025004602a4812803b07be138426d917924b745cc92cc52f09a1495e43e9255920e2192926c01d002a17cc8bd85f522ba495420d924ca4ab45f432685f522ba0f14929c3db10d21f5446e9202a4a302a4812803b0162448c11b85bd004a007412490e90be645ec20a9167249f121c206524d81163eca925d17d0c960f242ed85c101260094011847122f21d8491188db0f9a21f422c85210a4649262689172a48f007400a808aa48b21f4483881ca48700ec11b85ef0491490600e8015247f0434044523d878a48e48488023002a0f5c1ed84e1007645e4812923b839e054a91cc5eb007e139c1ef523789be04640a552358bda0c2c12652338e0a05d42835231842a07b42cc8813121e22e2917c14b245b208c400c8e5100148ae43e89070fd548a60b286eb030e056e3898155901a230c481409182b6005c0aa408f8122004c0475227888618e4338c7150e361e7a336c6710b5619b2912d21b02a1488e325866ea4430f3421e83e6a43f0a4c81c521d8e9e0e0a90cc0050006486290dc127024a082a904c62d241220a23b9c58f0d1a12423b8c7710f061dca90cc6b70599485e4178875916e21d28fad1f5106148563c0869d121a484e48788e6a423241c43e520f8f9a21c2906c12902ad47fe002800305e647fa905c8712413241c4695207920e20c246ac64d0c96449a44bc7d9112d1f463e888d4a40b04ac0a952038ec619ba900c02302a547fe1b886b7059d21263ec884890e71f4443951fd879a0f9a8fdc42d0c7947e633791f790fa47d648388daa3e71e9434e482b921220aa8f8c6ab0c7922163ee8884a3df0f3421583e6a3db241c41451eb908e47a647e8834a3cf04ac0ac51e5917e478e47687f8a3c305bc0b9802aa3bf05c40b6802aa3bb1d140d18542a3b7037c0824cbd80ea09c259ec0ab05460a2a597c30f02520b8a595cb2f167a0d5c1a58b2a967b2cbc65e834916792cbe1aa834706a62cba8ecc1f103f2075a8ebc1f303f6075a7e5c41508363f2a8eac2330491435e17e82f3060e435a8e9c04b02b13fbe8e991d5005e00cc7f751d5a3a63d9401c8f52a3a700c401b803d1ea9) (ReplayFast.packedGroup 6 0x16762c0859c87cf01241f352df8b1a162428a46818c1e18fa33fc6810cfe176296ec8bd11ff240447f52db8b0208542ac8598a5b34b64581834f15fd4b661ac835117d14b5e4aa8359138d4b5606681d8a5a74b4c0e081c31ea54b4e7bb81bd1ec14b46307863aa59f01a40228086a59b1e143c68768899f1b1c26752c3a5862c4a965c7b90ed50ffe2c6870107fe1422267c135099d4b26224848708214b1e2e5802104e10e161d78384a58b011c03480869077215c41d52c3983e0d345fc52c18256134295fc01b0042021a95ec04502a64aee00f8086a57316342c48518850f0b9c0158287256f06a41c352b580d209c2959c58b0b1a132a958c6170c261e7a166c23905994abe1e9812b099d4ab63a38384a557193411b882887831ef41e052a987a6133a953c5ff00be18b404288d791ae1f9e45b87e6a54b01140465213847a183c136483d8d3a484c41e52a381be0a7a8dbc2230af6461a1c3c3af070d461e0d081d699231784316459b8b362c3a345c68b0d0e17621ecc3c507b131d611b809904f52cae595919f0832461a595c41b082e46da593c41b0bc20f72244c48908cd2c5e5958b17164e31b41ac8c74964f0d341a88c90962f2cac5938b17069e2c6a0a8c05102a14a863c687830e554a7e01d929aa53b08dc051827aa537179c1ef52998bce19341e28237013200ec13d925507bd21b645b886ca52f17d402a8252900722dc40152958d521a8c3cf529390de201642b8804a5233f7426d8fc0a51f139426f8fdc997b171c2e48752961b186465e4835875a1f1c11683c08b370ac457d82b715420ae458883ad12a6253c2c087b1043e1fe42cd8835034206b4577854f161920d62c082b71542087c15c8b110f62253c4a983ad05622bec3fc859b106a15241c3828f25162c542ad8aef044a075a945c7bd0edd20d63a38751162a153458647f9843e1ec42c0867b0756037c1b788b9117e243c4768813107a24343fc88eb25060a7c08181050d361a7413a860100ba0264017864d0bba09ec41c8835116e23f43ed88cb105a00442dd826102ce1bc40f6878103161cbc1c352838cf60eac06f829ca4ff16043d8859aa4fb179401991d4a407179490152778bd2193411b8099250a09e4903881ca4db21143ff526ba4921edc3cf5265879e163c2c68410a4b71c5c38e879e908b241c422525984760c4c0288252a4a717b42f290f8a4a304d4269432987520ca2396c72d10cd23761d288dca49f00d41ed42dd8056477c16e833ea49b243c41e524b8b02166c0e288bb1023242c40852498e861d042ec426f847a09ba65ec23d197948f61d683c0a2e7064c29650918cf61a72484c85f1183230c46048dd84420eea438c3af0e9e19fc3cf48318b160ebc3a8879e83b71b1c09a82e283b307640f781da905316ec941866e8fc70be427381170295092e2f1824a8fbb181c03183f88fab020c3e6c81f0e5b24243f140258bb600948bd85f321d217c48ae804123aa20943ee886d10421f5446e802522f617c48ae83c50be643a4020917d0bb61d8c1ef866f1052192c8b644ff860e43a2012c0251f661cb487487cd0bb645f48ea88210faa237427f926a8fb308cc40e886511a6092c1ee86d70c591cb68be8763004a3ecc3e684ff22da0f242fa915d0836176c8be864b24f51ca639687850e511f3601a803324ee457227fc4ff078a1f3227fc4ff0f9b11a48ae45b7a4ea208227fc4ff004a3ecc2e185bf083616dc43287cd10e21f6493284668fb311ac41480251f66106c2db88690faa22c43ec90910a4245e48be87610aca06fc23690248fb314842359179105200947d9841b0b6e21ac3ec88f710d21f5445888650f9a224c1ea861d0bee20c408a927f0256131c8b948318bb601448be87610aca20c443ec1b102a120c617483110dc61adc89b482989ce138426d909122f245cc095924c8b6f176c1ed44ff804a3ecc2ed84ff22ba106c91e917d10d21f5446e80b12246193492d44ff804a3ecc0549025005e02c48918237004600742ed85c30b7a17d4874917d0c9a475440e88210f9a1f5446388dd049245e427f917307961ad42dd85ff22ce108c92744ff8b86170492c42498ec219ba012c5c50b8617042de8eaf049200740118093249216c42d985b90d6a1adc8b99137004a45742fa90e922fa16dc8b680b10152448c812803924a220743e68829106209ec93e836f22260b9c18f826100c6459c214840f0a0213fc1a045b784920094925915c804b492435a91730b6e16cc12480930046176c2e185c1251645e4270802507ae21943e6887d24a64094054926d22d94a2e945846b22d94a369078864a517092492486b522e616dc2d980930046176c2e185c1004a48f443287cd10fa49b622c852109a1496e2ed9202a4a749242db85b30492009401d9252a49b170c2e084db24b549268be82490126176c93690e90bea45741e28025247a219443487cd0faa231c92487ed22da02c40549123204a08dc326803b017e16ec07c85ff249a10bc8b352498c96092493690e90bea45741e28093003a176c43e845708f64a2c8b384152492480a945c5c30b7a10bc2065249878a024c01185db0b86170446d88dd0f9a1f5443e886908b20f5c29084db249149b6124861d048617dc925926ca51316ec941c8db120e231a936c24922da02a4812803924da)) (q (ReplayFast.packedGroup 6 0x1dba9c9c12b02ad4e4637e879ea71f19f4241538d8e960e14360c6c10f3d4e2e33e829ca71308948c353878c5a1f4440f538590be23042ce53838076030a9c0c65d05154dfe3a78386a6fb1e34283537b8e8a15ac3b74421917a21ec210537981be040a9bbc795055d4dd63d39300a6e71d1c3dd85750edd4dc642b852aa6df227c279536d80fe04129b5c13903014c96992869aa6d3087c03f93678b3a4bec0c3536590121fda9b1c82710dd4d8603f810726bf47942ce535da49a1fd29adc2810cc14d668ef8340a6af039424253558ea2151a9a9c6f302d613ca999c67926654d46070848508321a729a7c19b0a594d36034826ea697183c1375349834615129a3c619081d4d16399852ca68717a49a0d221267f16dc337533d88c202ca99dc45d115b06b43a885448eef1e54284469f8302203c45646998d3e1ddc34c53398ff6217a99bc04704a54cd64608842a66703842415331a3c60412997c8eb0d394cb633c83eb09094cae43088f0a6531f2c4325327808e4b5a992d3190b394c8e406885ea6430fac210531f83261ccc98ec4b70a554c6e9809319918223ba98bd091262b4a1c082531391121fd2988c111011d4c3e33e829ea61b0414943869ca617225c43553098e6614aa983d2e9260b4794082530390da206297ac83b10354b8e02892d78be6094a964c7df11714b0e032806704154a9e3ed8818a547079c082529b83da2342943c7fd11e149ee00e8086a4e317ac978524f81c20412925c7a70ab64c0291ac1350d8e0b92918c013003e05623fcc3af0ff10a1e12082868fb317ac3ec51db87a24b22244c3d109110b761d882dca2e716049184b27878a49ea44ec6eb113927be20c92a6922f085492545998f5a166248ac5e5250d244e2f69270849317941244911875e4bd2487c58325c5242e01a8b26920f4b5c4f7490187564a8a47ed2d9258523de1e2929a91db0f1492748c38b0645ca45bc03d246922ae2f691d4849708cc12547e3807e1f8a164c23905910916119824487770e941dd429d87560a7213dc23704f509e611b827888b70f2422d4863843a476a1f9c3c707e50fe61e383f886570ea41954261846a098212fc23504bd098e11a8262853f0eac14f44578792115a196c3a906590c9e1d4832684ef08dc13b424d84660932167c239059d0b2e11c82ca87b70f141ed43d7878a0f5a1efc3c507bd13161e584c487eb0f1c1fa43f7878e0fda1fdc3c707f5130e1e584c28a5b160c29644838b0e120a40ac863102921864318860901f218c40747fd90c61ff20f6c8c303d9223e461888e90af230c45547fb91861fea406c8c31019004642b801090ab215c42a482790ae209a3f9c8570fe51fa642b87e88fb722dc3ed47f1916e1fc2475c8ed11d52236476888c908323b442048999202226244fc901113d21ee480887a9153242c45448cd921e23323efc90f0fbd229e48788a69137243c44d4889921e2222426c90f1099239647288f691672394459485391ca214a458c8fd1161220647e88808fdb23f43f648c7920e231a3e5c9070f95224e48388928f03245c3c0490d92221e02468c9150f01233e4898780919b24343c045bb919a16ea465c8cb0b75232646485ba918f231c2dd481b91a216ea40cc8cf0b7507b640c81ec902f205c0f64815903607b2409c81503d91f7e40981ec80231f7c00847db8fb600423ebc7d700211f4e3e980108f9f1f3c00847cb8f960042915c2330bca48aa295c5830a5513b62c284ec89e3161427844ef8b0a13ba279c58509e512062c38480890b161c24244558792115222cc3c908b1114e1e48452898f0f2c26353018b0216622cac5810b29165e2c08596a5cb088497252e1875e4b821f3c3cd07cd0f061d683c0a56b08f495a52ad875e4ab28dbc0cf236d4b061e992c0a5d3087c93f48dd8f6a237294ec655253949463639250a4730f1491c52218bd24a123eec3c70fb948762f89220a3bb0ebc90e45738ae64772157c3b3055d094e11d82528923163c248453f8b1614fa233c3d108cd2cbe1208b2e867b0ec419e434187620d021a1c3b10685132e1e984ca87070ebc1c14381875e0e02138c23d04e109b611e826c84e708f41394b3d847e2cf216fc24105bd0b8e12082e289a70f4c26944cd87a61332135c23d04d5103e1e7840e8a17163428545098b1a1422283c58d0a0d0cee1d8833a867f0ec419f42e784820b9a170c24105c10b9612082e4851708fc1454411879e1042206c3cf081910261e7840888170f3c20544d187a61342281c58d0a0514162c685048b4f16242d345478b16151a2a1c58b0a8515062c585408a8b162c2a252c7879e4ba2959c3d32565175e2eb92c6a52f08ec94b52338b1a48ca0edc24103b51b3e1d886cea5ff045c166926d02954bf60c192fb917a20264808808a5f300fc1ee52f790a2228e46188a2909f240442752f584fa0e02979c1a103a14bc637083dd25df21b447c52ed900623e2975c6170c1e1c92974c0750c321042077c0f301de00aa1eec3c507b94b9e2e5802104dd4b962c087b50b31445e88b84df09b6427a88bd0bb09ce4652830cc11160a0d345f544cf87a6133a82fd05f20c2139c88b505f89be136c82f519989ce137c8cc489d8f5a161497184b7114e22a4487890b117222742cc81dd09e14b8e0cd873f096e14aa970c7470705) (ReplayFast.packedGroup 6 0x350aa5dc4e11e8d52e61498da6a96f1a4433554b5a96a3b5c2f38f4ca96b17742f08ede9143213c409488d911a2282a59c31d295e0c5aa58d42505d952be1d783b1295b04a417354ab821a52a602284450111529e1d883ad11fa0dac6ff54318a5e132a5e7d431179d529602f8084a9471c4469c54a18e122c5c1b38e9ea93f004ca4ec01f02ad526ea128d36a85b0ec41d6942ca877209440f87e70fa2020ca1d862aa75f4ebc1265499875e0ec41d9826b003e0b9ca4bc5c904d9525671d83b107663a047438dfb04d601040348d372927521c8ea5491875e0ec41d982e105be172400f8272a917105420d948a814f029c145548f813202faa46d4251a79522ea128d42a913043c15f54878832209443688eca90b0ebc1d994838cbe02c4145548191462342464c8c90c5951fe32688c69c6338c4176547d9006052aa26c3b1075a23f29c3cd891b9e06fc779522d8bc64e1c1254e558bda393617b824c8f9b1f348ea47cf90e61f3a721c7db104938ee1d883b30c3201d41394e339d5e1c4479b4e3187620ecc9094df1807a0bfc0bf922c9b6f18dc3914d718bd209342db922285db0bb471d8e331c9a36dc6f8947d1ae200e4a26881d104a208490887f124ea11a472a8e430bd238c491193f581364fd4061547d85da11cc71d42ed9c6639342708db71be201042f782ed28f70ba4a3cc3df10de519e413824c9c6738cc6db8df105da0ba4238847508d638ec72a8d711c8617bc0208e312442026c41288210fe249d4a3380c2a8ef13d428b547581362094a39c7f1018551c62ff83f2a8df13d4035840ea8db028c32a8458a8d7026c06154698b3e145aa33c3990cdd5196035923ea8c7208c47286dca8c30ec41d6870906d5517e1d783b128bb04d436382e6a8b7167c28f521d80a64872a26cdb71be217b417682e9048d38c6326944d1c61516693a8668a8af512405f54538002000c13d91eb059d50ce1d983ad286538ce72a87930f160eb4a294db7852638cc6db8d7103ea07f40e881bd28ae39543c9878b075a1dac3b18b98a8af1e4c1d7878b16b60e343b58b6e9c670bb43c983af0f160c44719828d1caa1dac71894558ec60dc460754538ed61d8c610545187163212a27c099018551361d783b30c8a192c14580b11c85512e1b88c758c9a31d2a24c7ed1041474e0e791d2a5ef4bdc195544783a206f45bacb7716ea0e345c0522d829248b41255445883251062ff805f07f150f60a4922d049950ae27a92aea85313d421894278c1a103a176c3b128560bb47199427179d38de12686e111ca208a176ce371be20ec41d682ed28560ec41d68c6d075e31ac3c9878b071a0e2c63b8b731ca715ec3b74e37a88638cc94b8e3b288250ac1d883ad1c6e36dca1e803f09ce394c63686b7059a212c422880311e6052437083592851510e1d783b105c20b7c2e0801704a5394ea1382f91c6538de1d783b1075a4f5c0288e531c66094c17785f31c6e50b6a168364a88351046f885e91ca9510694b8e3b0bce3952a1bc441286d50ae1d883ad06c650aaa1fc6b70dc150f61d783b1022a045c16f8e32a87703e49d85439a5ee13caa15d42b075a50c471b54378be20f9aa1ac3b3075a0444a19c6ab057d50c657e834d17a550be1d883ad06c5394e1d883ad00a2094c2f98e53285a2f8c1b287111c6d50b63c583b10f320eb41b1872485db0bb4a14542ba84e38cc1d883ad05de50a61b18e36a84f0ebc1d882e105be4f5c2e080171b6e094c1858df0a84b0ec41d9806904d5508e33d869aa8430e9c39a88cc98f72de464d839318f51b0636286c0a71f03949c753dd843e03849ee859ca83f086c0c18809117a1672a0ec1ad0ea2150aa0dc7c10e4d039e07380e9005550663e09412a6734ce41dd54178e060d0aa0ac7a70a9a4c02a09c2270b4d504610f93b2a81f087c2ce432b8de605ac195540d82ca1bac278540b904e206aa04c55b1889501e8ef802b05a60cfaa02c6790d35500e1a881630dda0caaa00c62518a54ffe0e081c31ff94ff63128c5ca7f705d428553f9833a07429fbc133025e082a9b3c21b26cd4fd62aa8458a7e70ebc0d0820aa7e306841c353a580fe4e929f7c19f267b03c499e53ed85d24f5c86b53eb80a6055a9e3d3c707b54d3e39f934ea73b068495646b390b20eea321c5eb07ae21ac43488e524ea1b6c2d986b10d6619bc466939c8c8319042de8642a7d3479408153e784fa0e1a9d0d3a102054d7e10f935f02094b262c08165259216729f0d3e1034e0b7a9f2c05d04c14f8e03f8186a7c3076c9f082e0a497085492553e18d8a150a9efc04501114f7624193db911a22fa9ecc0d7230d4f5e09482dea6df05d428441b587a60f442a040ffa3c606d407f488ba6de222a448c81511214f560b586f325354f4e172833ea7a3069c10553cfa62604129e6c809102523263e888c8a79702fc3f9886ea79309ec02e87db10714f1e31693c58fa2219a9e1c74f050a0e1a9c6c3af27194f069618086a77f039413a938aa77b202442d83baa777068c2b681d6a77306b41c253b7827e07129dac8a911754ece0708102a7631a4415f53afa6c60f729d6c05104a54eae034802aa75317cc31f53a7833a067c01553a582c6061a9d1c1a303ad4e868f18816a73f09541a0539d91ce1a6a9cdc66f27331fcc471539785160a529cac7bb0e8e))) (q (q (ReplayFast.packedGroup 6 0x7c13985c70516028ca5788250fe239ac7878ed71ba5363e1628e31006620f4176949105d2092c4109275103a4844a2f847108d211cc1d783b10766172435785cf04e6007414580a31b42363c7358f0f1de719341244da19e563c647a38e7b013619547724d8f858a208493a88250fe220749088e31006620f42f1823305da38ec1e4864b0136116433788c7018615542ff8ef2814736ac6ca8d8f1b4235dc32580a31dcb148c22c4ed7837e513a73fc41b07b538c617685272936526417645278a4e11cc73f85271c620b1441e85e305da38ec234847123aa3b5c40e8825104236247728ef324221fc493a93f4a84b1164061855524453b5e17694251cfe38c4162883d0bc6475476b8d23104249d441287f1103a4844293847108d238c4162883d0bc6355c6a393f5a446192c9fa4ed7858a38c441e85e323aa207c3e8882124ea207490785ff0a4e11c42348e7f0832017c31683f90e1213ac76b8f311e123be63b392229daf149c21b851a9cff38c4162883d0bc60bb471d83b3075a3bf42ff94251abe106402f943b23a9393604188d70c55149e2938e31058a20f42f1823305da38ec1d18e4d00f2475440e8825103e483c3f3886d0fa239d468f8ebb1b06189ca5c83c70bfe5294a6383f9010618b410b81650f9603ec08f8123102a2294a064e4d9c620b1441e85e31c9a38c4162883d0bc60bb471d882510da39fca4682ec8a4f38c41768ed7291a028641e82ed1c763aec2ff8d1f016a0b142f183a30832017c8ea881d104a483c90887e707f20fdca528083042e0594070846d08ea3b7c7608ed12742192c29380a108b13b5e71882c5107a178c72682c5107a178c1768e3b104a21b473fd48b07b538c61769425058a00cc01c80411a7a11cc691483d85da50947188f4d1c62357441e8e7f1df23b5c73a886924ea0b1c1d983ad0cd61a44a444ef988e620f273fc5ed058920f6718883d1e9939d616280331cfd20f67188da7058a357401985e9058e20f478a809b1cea2074412882124221fc4436927508b2030c33785551e8611c476b8e7fa99e0f6a73ad27d058920f67188da7290a39e471882c51aba00cc2f482c723aa026440e88251042481c3f8927504f202fc335866f0cf61e9441e8900858f19343258e79290a3c52162ce3105da0b1c73f82c51b4e50940178d5c858b0bb4a128e7f058e0b14696802f1ad50b161638e7f1df217d41628031005e359492c8e7f1afe39d471887930f161e643b587250ec61c4462e42c5858e39fc77c85f507aa39d401682ed2932094c1628d3705d2193435b837128a539fe14994b1058e532c2398e029ceb0b1c17694251cea39fa77ccef9006a00bc6c14ef99a7a00ec6914e7f9b5600bc6af4e7588e60bb4a128edf006a357a6e0cd77290a363a5c2c5ff0c55190e03494a88c4f34f402f8eba858f0ebc1d982ed076209b42e3826b003a0a2c31386431bee01647188e251c76382470194251a5a10642398d6b013252646fd8239078e17e471585dd0c9a0b1c34884a50cd652d46e042c784720ecc1d682bf29a2129c3f582c71b81190e3218293058b0ebc1d982ed076209b42e3826b003a0a2c73083af07660bb41d8826d0b8e09ac00e828b1aee526472d82391c76399c1e38e311cf217e43c9878b03ea07f473d85dd08e211a473a876f03ae39ac0e187670c962e3c5c282c51051190e17694251c7639fc3218ef9297334f420c8eba9df30bb420983b3076209b42de826b002647f241cd44b10721fc4a274e7f85da52641498ef9094a39fc1b88dc0a96b0b1c46d4e7f8f261e2c0fa81fd1cfd3be617694990f261e2c0fa81fd07660eb415f84a71b820dc473fce811af63a6c238876f03ae3a4c0e1876717350b1e3e582c7118d37061d78bfe8c8738c476b94b905da52647188e971e9a512c41c87f108e2513c0e18f428c4f38c41768e3b07aa50943138ef91c4a357420b94b511da0a34a4c829310ca39e474b8f4d1b4e481ca25462785da509471d83af07620ecc1d685e11a860f6c43787f304d609b402c801d0b7a171c2fc828b29a60a4c3138691057e03e473f948f1b561a4c34a8d23297e0ecc14983db10de1fcc1d68691057e03e4a478dab1b821c246bf8d1b05da0ecc1d8826d0b7a0e8c92c8d6509ce1d8c3214e7f8bc20f6c43787f31aee34d406294bf037a397492c8dba8c4f0bb41d983b104d60ebc13685c7003a0a2c2f08e3b284a350c1ed886924ea189c73d87630cd9189e1d982ed076209b42fc8e3b284a350c2f083db10ce1f443138709297a370617683b3076209b42de829329320f6c432920729ae53646e092591cfe512c75b4dc19bd6512c6e054d99aca49646bf54d7846e0bb41d983b104d60164a4c83db10de1fcc1e294d7022e004404c8d7f07620eb41b554d79af653560de944ea9a70ebc1d982ed076209b42e3826b003a0a2c2fc85e11c7650946a183db10ce1f4443787f31bee53443488627294f1c24a5354d187660eb415f80f901a2523c6b554bf90ce1f4443787e907620eb4a5f808519220d645f454cf9c620bb471d841b082e3be2a5bc64b296d53361b88e60a997010401a8d2ca993173c14554c78132026c73094851d81531601a83dd0e5a020aa61c8751031530632a92f5253952fe01a886f10ce1fa43e8808506a23242a5ec3b1075a4b626a1c4150836) (ReplayFast.packedGroup 6 0x115a47cc309122606f447c8803246d48ee1978270a4531d1c3b551f98c024f9278cc5ff083218b2787c6b5023208cc18588b7103a208c44988e5098a1b8427587090a353b5e3c687850ed53b4638293fa9d7701041264e6b8136192c8fc84569cb700e40198f589c630a0c0d483809bef4c2c1ef4db1859e1f8c1c986e29b4317b435b824d059a211440e481b814208d41d783b304b2095c40d87cb0c8a024c1454d6b80160b3a667c64d0cdd029e04e8dfb05e6029a65bcccf19a2153c5c740a7875e02746fd8e031ad6029c1478df706e22f425c5c0a1046a1e4c3c583b107661d8c3b58c651052096463b40a79bf60ba465b8db10bd61adc6d08b8b1bee029c71586451cb52e2e6d085eb00960ba43c983af0f160dc471881151716054c0e7876d19992e2e1d783ad0eca387c0e78b8b0732330a718c3710d6e0b3c42288f31d75368602584db09c2385470f812b247532de09c831a97071ebc1dd4b73875e0ec41d68cb5196e0e645c142ff875e0ec41d68c6b18da0e2c5b940a3888a023a04ec09d28be028c17f8d6b1c620ba47018e6b295e36c470a84db0d6a368475dd4a70dc139ae7358e2a9d531f2c3ff4e7589b60f7a735c5cf014e37dc326945f1c2a136c35a82e91cb71d8c37188f51c7749d49014e31a8be0ebc1d882df27ae045470a8e031b6238cc7188e2a9c671e4c3c5876a8147028ca214e3189ce00fc1d783ad06121d8c4898c85192623e41c5947c814738c41a582ff28be028c71982931ac938ce1748e331b42244a719c2931b2936866d088f89c630a4c6d54903861a510a1a5c3af07620c449eb42ff813a17ac70180a38526360a04ec09d0bde17a476f409d92060d2c051809d05fe346e18580411c62093265cc5c90b8218fa17fd4331bcd02761a5809d021e359204ec0a1013a03e4481804105fe0934412882310061f9c4728e3b1a36517c273810b1a9a046435a81490dc20ec41d6835106b232e268dc04105fe093441188e528be0ec41d68d9509ba1ad496c86e0813b240c020834b0146517c0878d1b1b2a3594185809c92070d2c6e4830b1c65027612686b509be04641e580a1046a0e8c40e88251046224c40188e5098a131c91b81490dc21b8c37581650e6615540c9820f0f461c4c914890300ba215c0f687cb013a14b271dc05d02fe0202719cedf007a517c763824d10462394489c4df0d6a49ba1a5c0a328be0ebc1d894af02524f5c35782e90696360c7638247104623940258edf1226135c91d8ed09bb30aec31e4dcf8c9a19a21a5c3b1075e4f5c1748041069620f6a3388fa869701041d883af27ae0ba4a5785c10d5e1724a2f883d1b4e365426d86e1049a1c24412886d06960f72053c3af0766029a41ed45f076204a441e8041075e51ec9eb483d8096136c270923b1e450d2e209863e858b136c75440a3a8be0b040508235075e0ec430082c5078a01041a594af27ae1abc174830f049620744128823103e47b4463886d11ca1f4441e8dcf1bb2017420d82610146097a6e7cdcf07b537666a694a309b61b8241ecd95107a35fa6e7c4150c3a373c3888e331b763a926e7c0a10c0218a41ef86dd09b6198c7954dbb80d652aa41ec4db0fb31c44370434b858a517c71d8dd91aca136c02083c5014218041d883ad0fb234a402e841b12162194437886723da209c3e88261049632441a582e90e120d9c6e247d9a8be376402083c50142180411a83af07620ecc35a8dcf05d20b7c1708023003e173c1458dbb107a1f64463864d1bd520f6021883c9b9f010c020824b104a21b41ee8413082a51946e74e3b858a0104185824b1c6320946d0c86d2471363e0358088907b104c91f462789ba0f7a162c3af07620b1417493d706163722162d45f1d8e0f2c0508601046a0ebc1d883b3058a0b7c9eb82e10046372435785cf007a0a2c1258e61103a231c293c64d1dbd0b161238edf0142180440f87d1104623946c182c50c521a4408782ec858b517c76387110d6a3a7c18782c51b910bb61d983ad057d0b1626f89128147207c3e888250fce020c042862d01be085c0b183510dda040c194884f0fed028617682c5107a178c71880330146189c293949105d2092c412886d1cea02846c145278146149c162883d0bc6090ca4a82ec8c4f028c7188527058a20f42f182ed1c76368473594850c4e3a1c7408e5b290e490a313cda11cd6521405182c51c6200cc03c883d0bc608cc1768e3b28be5244174824b103a2094907886d1cea3aec31394b9298e3b7c7638e61078e17fc1fc87db0c9a363a735c0a3058a38c40198527107a178c1768ec11d16106c476949110de0ba4413824a9b43028c1628e310066149c41e85e305da38ec04d8da11d0e524c7404da18792028c1628e31006601e441e85e304660bb471d945f29220ba4125881d104a483c4368e751d76189ca5c8edf1d8e17fc1fc87cb0c96363e25f88c681470b1471880330a4e20f42f1847308d211c40518e9b1af63a2c749864b0136475440e8825104248443f892752849028e238846908e60b147188033107a08cc1768e3b075e0ec41d9945f29220ba4125881d104a48443f88d8f295e0b9c08a8023003e09cc2e3828b014636841e4809b0fb6030c02f93869b430b14239846908e2517c7188033107a0bb4a4882e90496207490883af0762363c17380230766)) (q (ReplayFast.packedGroup 6 0x163c02f805d0c9f3c049638e588b271e243cb85928b6b08143c481f70f2e0c4491e833f11f9164e39292b91e8113063c485890b1a1e5c26083db29c61c8a2bfc6010bfe14966fa92c71c1913061ed94ef098113b611087b50776242497244c19d9e39d47904061801e375c03084711b9a00ec6d485e1082a0f6c6f7809b10d249d42c4858b098206c42be8755244513066e6803b1b52178420a816987b621bc3f980c280c3003c0b4806083771f2c26088c682d3003c6eb8dd11b5202d42c481f703fe162c2f0803b02ce0f6c6f781690eaa07442be416990d249d42f0922282cf16342c784130836102c0358d2a80c311c46e6400f816a36a42c681f703fe15fc2c78d051bca375c68e81d30792026c2ef800f1b9a00ec27083df10ca21bc43391ed24221fa43f987d11bbe541c03084590b6a193c32881691ba24b1ca538db91a56017420d95010f963244042826102ce1c2c388870f29fe060a0b4cde51b9a13842ef803b07be2194908809b016a07dc0ff81d300c21164328864f0b6a16cc22a9507241e0f242c6858b082a11fc0dd816907f233ac02f84451a5505a627085df00760f7c43283f102d21f2a0ddcef91bc905a60b484e10bbe00ec1ef886b1166239468e858d0afe162c6ed83d324a2370c08f81bb0dd6536a0ddc4f1114a227c40a88cf0376164c2b04061aa0e13842ef803b07be21ac4728865241e0f2468e858d0afe162c29185251bb60f4c9288dc304721adca76870b0e1e231c327844d11a2228c5ce84ed09e2105403083f6973b16242c6858f19f6153c5ce55078b1a163c30085ff1b724b1c6e854ed8d6e536e3b286da801f36a46ef85df29b6376c35a84d7086e53b46e885ff001d53b62c6858f081217e4007c00f0c9637baa6dc58d0b164acc26685c1002e536aa57c5890b1a145a682d4ed295e541ca338de90f221e242c58f2109ae148c3b48d051e8154263888eb2aa0f37a478655058b1a163c30085ff1c8e4b1c7745503888a4c42448c8910905540601d81bb01fa02f2a7fc80f0f0153f625e83f10f9553d622294f4a94f16342c794a6a9f703849af400f8a460f2447c8883110a225c40c800f098d53e62c6858f0c0217fca7bce3f258e3afa725c58d0b1e392c9638ef0a9eb0114a79c069011951f62c6858b28f953c609482e4a9df16242c684130a3953b605a847929d737a479a54e98b1a163c30085ff1ca339449638ef6a9cf16242c694e5888a145aa71c4130a2d4c963d89324a9af4c6434d54af816a11e277ccdef0bba192c47c921111b63be2942c5e325093aee2f78ebaa5db23fc46752dd982a0d345f74f3b918a165a76dc0630c0e0fda74cc58d187538a635a92ed246d36a66d48e291db537a62c4858d1bd138a62c4858d1e7637a621b85169b5337a474c803b1c5236a27a8c21b0f5a4c04794d2dd0e253a66a578e990d6a17ac1ef886b11ca1b6c3b18f509d3317ac1ef886b11ca2194422886f0b1a162c79483d324a23a64a6b94e18d6e20142f582f90fc6045c3718393059d204e44f8812a95f1c24a5754dfa5fa4c02a6ec7ad22e552f603592649bd3139c26d94bd1bd134163b08d04a9b710dc8fe54d98b1a163ca6c525da4ba21aaa6cc06b0852102aa6bd4671bd1534e2e784d2a9a316242c58ba71a0a153c68554cf8b16163ca65c0b10cbe119aa5fc7550af952f6a338f28a96b16342c5926ca96316342c5858f0812102c2e3801d08cd4bb697686e2a95f4ae479d538b81ca4e2aa53c4331f21528e10a949ba9264c02714c041052638a2a4cc7b30cf20874997d32f077552563d892e929274c6434e54918fda1f4a997d32f10b952360229240a91716342c586af0d6a3664a3ec12b09a551ee1978362a8cf16342c59386a8cb04a40a854138e124ae29c3c12b09994d1e2c4858d25e21c2428c526d87a64942917c30b04993f666c692c71ae93e46035840a9f1b1eec2bc9412974315345d04f858ea206b41c34f7180ea4d1a787c7bf0e553b9693682ce9a9f4f14315491580c6097a47cc09b1dc9230e16791eb18e9215e2d984c68c931834206445ba45e48821f1c45b009201540168f7107c63e34323c5e511f10f8e2fc84df0d6a04641f18049005a0f2c119830b0bda3e147879221103a20944118893118e200c47284c5098e191c3258649246e245437186e10b0a230c3ae86eb10ae353c4684f858bda0c2c119811907c6012401683cb270e3e147f6860f0c1a3e447e780630fae026c2348fd89ee3116c1f183e5009201540168f711f1a4e1c8f88fec9f0b137c35a811911ca225c7c253878bda0c2c26f86b502324e1c40e8823112623947c2c4c50dc213ac384851b1fcd3dc622d84df0d6a0f8c02485e51ee20c2c78792211046239448a84711fc53dc62f2845b07c6012402a846908e23e147c4809b0c961d84291845909be1ad408c888311ca225c36d84c50e1213ac28d8f8688b711c402980491eee135c7bd80550092014c7b286b50bda08cc00983cb08d211c47b88f770136192c3b082490a4620a446d85f90796484444988c708b6130c23d83ef09d610447b75453861206f491b543b8e8a14faa12c765174d4fee2e48270a7eb0c140de922f04994e1e185824a8243026c05f40978796048404b87caa4df068c2a352438a3e1be428b44578136115a91fc5ff0832017c1fb44578c96) (q (ReplayFast.packedGroup 6 0x21b46a286271d7d351617a8d790b52392c30e8d449097137c37042f5a97a390403482050f2e0b0417a833f04e10bd6a5e8e41256a4d3432882f51c1a0be472085df008e01a404684131c821adc6c6884b10da392c21f8ebf1b3300fc27383dc85eb194401e82f50bc60a5c7208d991a960a847348099049a2074903884504f216cc6c64d999c82361e034804323fd1946720861d000a059c3288d4a8b5352f46c3457f8b5218746cc8061060e15fa6ccc3090b5135e62c6858f1af110fe21f804929e5364e138835d0a3116a62ff85a929f218046f48e4a8b53364c27385a89b1b0c7c1978e89022e0b322d4cd93007e17fc30085f90b1a163c6c6857f0b52104c20d84091a6639042d8c04729e516a66c9803f0bfe180472585a90b624d1a6c6c5a91b19364e2ff86010b52187403081670afe519c0208d7509b636369d785a90b62188471b4d879c8201a491d4d7da8b221a26bcce89258e38d26bac58d0b1e39249638eea9a8b10fc3c487970e4a4b7a699c58d0b1e35149638d329ad31e242c4858d0f2e1c9428c4d638b1a163c75392c71c71352e2c6858f1fb133ae8f687e0996f012c0ab457f8b1a163c2bf4a7d8b1a163c7c846db8fd221da328c10b259d059e6f780051ad21b6c6d480051ad219440b38a7c8ca301846da8233196e19446d495070bc60f2440c886d19d6373468ec04107b533ae00284731ad102a62c5858f0152119a65bc64b0c9a2a4e6eb94cf1b7d2a2602791fc94fb11cc6e646db88da375a328c58d0b161ad435b8ddb24da370a030c06108ea00146b48da90ca236342ff8daf0bba36bc3b1948b28ce36641e587910f1216342c5876b255635e4a678d930c9620a45498a89096e29f2328cdaf1b52163c2c692c71aea1774a338d9907960144a458cb719d623cc3b186db0e121942675c601046a177446385db0c9635e4a678d92996f136c6c38d9f0bea47ba3ecd20f0fb9194695c8d9e8bb708dc2ee947e80c31e443c4876f00c21d943b18f4a80c3018400280510f2216240fb81ff0b160a4c1468da5070e35e40eb8cb706e235f40a8c12906220b942e0825280c300141498d68800f070c0614005800a36a42ed806102a2533c6df85dd08de373401d8167000e0f6a0a8cda90bb6018400294cf1b7e3794328864d0bba00ec0b38767164d01862ed8061000a533c0a88df908d6388c3ec84691c0d2e762aa855b1a0505462ed800508d60542003c64d013200ec003464fa78a32420a8c4691b521774a6781510c9e39dc73283c528ce39bc26a929f10d6239435a887d8ec21b6a327c4691b52519c32682370bba193c1e287d929d23c9c26d86b526064a7a327c64d046e177476594f90c9e3b520a8c4691b521774a67887d28ce05447328ecb29f23b5411b864d0c9f0f2c3b086b51051054638485dd299e00eca7783db10de21a43f992750c9e39dc3888e5f0626162c2c782490c8a119c0498023018606c40a8464f8076519c38487d91e4e53bc35a864e90fb533c7398ecf1e6a1f661e284e11de649e494f464f8c9a08dc2ee83c507b6219443488c724ea187c33545db9b52177c00294cf00c238bc6f780b50bb600ec32745db9b5200146f780611c5e533c43e80b50bb60f6c327cee308de3d2c73e87910f1216240fb81ff0b164a5c3b48311070e075c74e83710eca32da2edcdef1c5e519c797886b11ca176c23785f51e964a5c92c82e91d721ad426b87d88bb737bc7178ee310ca519c79783cb299e39f411b887d0c9e162c2c786b509b6231c32284670046176c174831325e21c4475c45db90de1fcc02885da8c9f16342c786010bfe193a43ec41329623c0420c8d6329ce3d02328c4691b99059e0b384151ba1176e43e944e8b271fc49334061800a533c121800f816a0a52003c5890b1633aa002c00f00c2001c2c98da90bba00142ed809b0c962e7468e84711c0e194469894e71c392e762c4858b104a20843f88b9c9a3b36a42c980050bba4752682c111008a4aec0ab45db800a36a42c985dd1c2647546d485db1a96539c78645db904a21b42ee84711d8a130620d88ec800f01846d485930bba519c0038f072a0a176a003c00f00c2164c325809b28ce11c400380051b5217742c4858b098233ae43788690fe62e7693a80c30cde22960d894be800f36a42ee8ec529f23b2c1e486b5051a001c73246519b52003c03085930c96026c00285dd0b12162c20d88ed164e21bc3aa87f3018606c42be425f8c02017412f45db87960a3473686b5000f1d8c9554005816a00b401d802f007200147098ec50bb6352a002c03b0b26192c00380051b521774a33847129f23b2c35a87631051176e2fa83cd0476519c3cd879104121e242c481ff0f2e162ca6c825306220a343b586c9016619842be85d9029a4eac30d45939e3a164c2ed803b00723b8c94b8e2e8bb722946b186511e3a164c04d83c91b52176c432886f0fe6209c4678e2f00a22e740ac81b101852e7608a81290f9608e474e45db914a358c78e859328ce36a42ed8b9d1c5d176e02885da973b178c5ce925e8bb7094c94b85db09823b8a5cec65101360f2411985e30f9604540ab80531cfe3b8a452c8a51e39233e2f191d4914b01142c9949d2919164e04d83c928ce3cbc6d482e90b260c4c1878e2f1d3a08cc01c9285024620743e580590ca252346b146518b1a) (ReplayFast.packedGroup 6 0x19020eed24508b106263c787870ed506160c481dd03094b9618584e71a354b7e0388270a5932c4460e834d17ed4b1e0248088a56b2f54582813d16bd3c763d68f1ca55715bc3b452a580ea09ba0adc6ed02b639d27e5cfe51f963efa94fc07309fa103a93bc07f2521499e6df90a2a4cb1bb40b1929aa4a301a40338342a4771eb4917c21b0b39438e87090e31efd47fe41788750fb947be7c390f5082e43ea43cc3eb264213cc44d8878a1c7105c87151c787d613ca7ecc14303053e4609482e29e5f106420d918c9e534fdc2694f1d9e521672062c6ed0e250306062800101813c3618781d08e5b00d43964435886a01ac3244f07888e023a396c0830e5a23b2780c1a107093be697687128d2f1a5c3898eeb91fe23a2754cea9029533ae01a841b00ba097c67580829dd3088c0e84ee382ca4d9a765c06b08193b1635b8117059d353e6a783da9d7f052c00580c29d73045c1664e2989be38a222dc03908b53a761e494c09d33086c9644e89842e4d82244c65709110b762e982dc964f179c59345d78a96175a742c099000d21f62f2887c8c4f00fc31349138612244a73fc03927e939f62f394869ceb085c9d24d4b843e352a68dc5ef1a3539ce01c91d48b5317842d44e6f806e514a736c03b07bd39a62f392229a87350ca5c4e65843a4de272fc553263d16662c085989a3b17bc68e4daf862636ba467c033119d396e0208e5a94a7089c9dd4a45878a4a7a485c3c5121522de11988b6934304e403045738b1615ca4c1ca53130629141c589a093070e341cc898294a728c45298393130d13062f084c084f3026432682789cb3152c9724e4b808a055a724c06b08664a92723c70526dd3906304860b0f3d38fe37683289c7309f47c24e35a6024f6c2424e2fa382473429191c69c27172c2e186389c1b18944f24df980e6102a6fac65708cd37c62b884d09bd318442064dd780de082a6dfc4e109ce43226dcc30f03a936be92c85f32859368636082e481db163c076820a9b2708640c14967847a0f3c30c924892cb25944b385d89b1b22c444a4b379b1a364c645813d166d364e0a2813f1635363657a8b7702862e4a6bcc4b70aa642f26bac38907162dfa6b1c67901c2217c42e87fb111e23ac9a881048d0b1a142ec4d4b81be4fa49744d4581c219e42424d33845a1f1c2d34d1b808251e2648c7b70e4523e62c593d090af089491e46bd8cf252522ebc90f276a165a166c6b7059916a620a92f88a4b1ec49af445190ca0f6a17ac52310ae23e2054c525007a178c11982f501520f1c2bf858d0b16163c2738e3f0616137c76583d324a213349598e85022a008c00f85c90d5e173c2338ec508a2350495a831f04de0b3442485bb0542195473244518bc608cc1e3805f049a207490787cb118e114491f452585ea137c29284e71c0d149629284e70b1216342c58e3f1d9613349598ecf002e007c2e485c11b26094a292c2050b1a1e5c2c584e71c7e3b2c1e99251099a4acc19f801f27f50bd62388de905e913be91f843f90ea209217ac4e51e69059e3b5857c81531874054816700c20bd427784e7087d0bd6054816705ea13be2fa805523fa10dc72542f5887e392c1e282f51a66242c43387d125720bd4699841b0afe1c24648432b8bea01548f741678b1a163c29240a98c3a0cac0b380a928ce35d2054c61d065600146a582f51a6600cc2f182330afe0f2c35a84ef0152231c92f40a98c8a02a46d744ef8b1a163c96386b50796187419580051a960bd469980330bc608cc2bf8e5909de231c40e88ce89df191432580a91c8d10fe2c6858f29ed0cae17a8d3300660cac21f84df1ae910fe21f858d0b160f4c92884cd256635e400f85c905ee13946d084e724ca3bdc18f8ebf1c8211dc1398d4b052e0a8478092771cd10cae21f8e4b05ea34cc01985e3060a093440e8823108a224c4728df1287a346c6b181790b5235e41958e991b424bdc277432b8d7a0b34262832b0de650e22d4c32f0bae16a4a0986e0887f046408b843f1aea1b1c6bc4d1b9c820f3c17a8d330066178c126881f0fa2208c472882510da16242c68d1b0826147438485a90dc1346e2bf85890b1a0f743168e3f0e12109428e48f5884612ca328c111258910fe2c6858b022a04642698d7485eb0bd42e585a9087e10bc53e45a98b1a162c35a86b71aea49446bc443f8b52383411985df05ea17242e3857f0c3a194421f800502ce352ca3e80a91aea3ba41e58d45118d10fe72085a91c1a177c68d843f1d7d19462ef881d0ca200f491745a99c8201a42ef82f50b7a15fc30e8061008e4cdc17485a91ac60c346bc86b7022e23d475f83c5007e139c6dc88651b1a0f726dcc239108a231c16783711cd2533c6d7cee91a8b192c78048f59c8210fe21f8e4a8b530ba430e80610272177c1a28711063252d46ba83cb0d6a137c37088f311ea49d42d494cf1dd23c042edc64b240516a62bf8e690bb63c0217ac7890f2e1874a5e8e41047a01a417a8d79296a16a46ba8d631a8a38340308047256a4d3414b872506061c4435a8be305a60b546d785df09be1b8475f88f3079a17d4903802b0bb2024c13f864504f239a26d7c6b50bc200fc26e92f11b1b104c0464d4585ea35e42d48d6305f652f472080690c3a351400281671a9652ac7254d45a97a0bd46bc85e3296a35d401e824d104a))))) (q (q (q (ReplayFast.packedGroup 6 0x1704a7f8cf109a2007c20655d5abaa3092af4c4092a86578630a879ea7a34f44af055e78b7a094aaf2c5f523f9578e8cc9266abc32f8c62186d918b9577e3128be0abbb08f41575377a6ee0d0aaedc5bd23f901be037840aabb30e441cb8cc2aadb1eacab655d783f60752aeacc430c4a3102ab7c7ab2add574e3d7938584424e12ae8c6330c5e4922721ce430489528e3d894a2ab9f0e345ad55cd96ba3084ae5c39317f9338e3d887a719c557266268c570aaa2da25b3c55916cd244e2f289128c8f00dc323489d8a96227295bc283256d56060e7958099bf1eac66f546586225192a79c6ff29e54eee1a893baa7731d449dc53578cfa4d5a125c0330495571e2f48e7290a31d2c42852f98e0a4be2952c61925492e2e2f28b8a83770f2c0dd48918b0e2242a7ec3c729f957162bd8770aae755cc9d54de9891637a29b1d3632441541e10d9506ab8718242f8863cab8302b41bc8131035d1a3e304868eab7f22c443455bd89be40c282bc4db09ce415aaddc5590aa63132adcc34f17dd301e0c98191180d56de253851ea9af1ec4a6b8fca8c27184c136531b8f624c6c34d55b597764e3c60955b3965656c66088c2d06b22c12995d32b2ad556be28f8b2aab5b0b4497055ab9da21462abfd57f183956a630495a78be618f2ad2cc112b4713b461455a18a921dbaacfc5f32a1d5676308848b0d1d522e10d948aab37316460e835916213d8e27083de9eb73d6c20a8f62a6574cacab34b678a962d9aaccc2290781423e84484db211d347675d93631a39565e18e9563062d565618e832f0635564e26d9270ab23184c137558f8c260aa4137558d8c0248b2ac5c03524e1562627384df22b5561e2b781aeab0b56147b684db1ee5561627384df1f79560e35b86e2ab03012c90250f38d6a1b8a82ad0f309be4152abfcc0b07162daaabecc1b16d20e2c604549b8f62526aabbd5770e5a43d2abdc5dd0bce467aabcc5e90bba4422abbc5e90fab00cc3ea824ca393468426d91c8aaeb00fc2739270aaa71ad436e553d8d8e554a9cdc64d01324e6c05f4af795ee54f2ab9c7b12925551e10c83592ad554f6aa3953c8f371e743cd9571a7ee1332ab7d3ab0c4a524aab6c6250d3955ae3d983baaad317bc93455678f661a6aab2cfcb26334c6434c5385a70a2372ab1c12902a540fe20b903ea76f083c9db55618f0e1e543924af7aa8e08641098af6aabf09f49f8555d84fa0b64970555b85ce0c6aaacc417206555263ce879b0cb20a2caa480ab0415555e91a8ed084c3018c1304e5380fe061243cc78f0f0e394a3bec07f0c4a1bac0b2887886531df419443fd87fa142a5ccc38f07222e62aaac2210b39554e09a84d0aa5f0b44a978384a643018c9905551843e3c723e6c7cd01092e261c88b88aa9f05340e8554da2ce45ec20a915caa970b447184f0d83423c341c25549815a5512193c163064d337e3d687af19bd03a60748076a23b017c02e911caa8f088410a821b15e9551632c828aaa87184420455418456169aa9cc5bd2a7154fe8da91cd08323f8aa71d4f929c52e3e1c48395072e2e3aa9ecb39041e2e52a9dc01d051554e62df868eaa6f18947f49535a376105c8d14489891211e2a99d3191f9554c657b814516454ab616892ad2a5f07e419f552d88363d7aa8fd51f100d54ae0c981ecaa53153c0c991729e0304fc5ec485185b23c02406ce3f10a22304406859909ca060aa6fc7a729bd54961f595250b39549e304863caa4b4f6c9ab55238252474aa90c4c90d91547e0c987deaa3b17242e7868eaa370d4c5f153b985b24ee2a8cc33f067a05c413755178856142aa8ac16325f9537e10d81430aae537aa89d2fb260154460d082d10709243611e8241067922a6454890caa1f182431d46858d121a12a86c2d90709542e2ac813f0b2e541e97d8180a157427c85584171ee954162be8478aa03012c0a954ff8a0e140c0b9840ca9f30f4c1e78502a9ef09041e986c70bb153ce16a833ea9df0be486e52fd843604fc97e92daa9db01cc1a154e98e7e066c29554e7a1fe105c87b54e3a3c214228d6cfc7235a106c8c154db834613429e8c6d70da63112678c50927a2140a674ccf119d21b5c64d54c182862d8a445c21b02c6522a0b5c0e502d6222aa5ec6d917c552e636986d117b1222e1f586f311150ca64278328a963167c39154a7834615c42a25491a922030aa4ec7ad0b395236011801f01ed522e97e8596a90f0b44367547f82ea0d0aa3ec16b09e105563c3879502a951e63c3879506c21c92a2cc16302ca2fc2a29c35f0e4950f610d8217158950e63d68c588db7017ca2286db010547fe8ff8914a8271e9c2ab9300a7f70b4418d488b91161212076c22301d905562898722818b058c1a8815501894fd62868e468d2f1eac34b53d182de13429e2c2d125594eee0b18e3ea75f151429f81a7255113ce37584f2a7571ec42ce53a582c6060a7e5c7b10b292cae5958fcaa6f3106c20c90f0a6df486c0bb53678f3a1e6c3ca834306f2082a9b0c6ed06a21c4a9a8d3cd03054d363da936682ab05540c353478eae2332990c60707f54c7e0d681a509a14c0e01988cf0832017c3ea52f982ea0d0297bc01f011146f67f691a7082e46f2934c04124d124563038914a4d349a468e52f18072164c06052ed8e4217da8dccfe72342105c8dc52458e42) (ReplayFast.packedGroup 6 0x25e1d883af02163a04a2e8ec70236380c04e8039298e047c17480a1046a347c1d18e9f048a20744128823240e1fc4429827704f60a6c14c865305d6095c1928323012e0edc0dc81ed11a20ee43af839e876f0e8405d839d0ebe087494d42eb875e0ec45f3410b876e046c70183b3075a0bac46d8527007200cc6c18d3d02163b7c15f864d0d2219a2293c11b1156380a175c11f05d2046c701884505d616ac2d9824d00060b3a1dbc81d0a4e0bae4229207023e0ba413d800b05931adc167411f8236380c1d7811f05920bc45e842c9823e046c70182eb1b0600e417882c885d70a3ca6642c9823e046c70183af07660dc47309483051e3b0476f8d830c9617a491094c7268220941c99472823f046c70183af07620eb4740945d013a4f5c1708ec70072372435784df0616528471b411b8c8e3a044818d1f01420ebc1d183b1075a230c74f83210526360c1468de51dbe398465a82eb28960edc1dc829b053220dc42482c90596047c08d86bb0d724a6a461c6471d0236bc6e48117285e0ba435b88c29c470ebc5ad48c38c8e3a0414682931bca3b7c73088c31b05240e7118e5112063a02728c3af076637945dc4e2381420ec41d98e9f0c8e3a041908bb69bcb0a34a664647813a191c76f4da5806e06f40614d5b8fe6238c9014647875e0ec4a2e834b1d8e191c6e44aa58c0218aa220c3af07620c3c16f416b8432087455240a98cfa05aa026d4eb1daa01346d480a92cde11046ad40a9815253acb368ed494fb08dc04c87ca815353ac76a804d1b5217840548e2300c200fc1ed804d0152388c03083092cd621ac472804d1b5253ac76a85e10b12163437087090a323cd2026cda529d602a47118a7d0be6094c02684789b4b53ac76a80a91c4629f49938d5b006a59bc72885f3078a533c2368e771b4a3d2c11b80990bce23b443287cb1d2a4eb46f24a7da9d63b54b3682e90b12163453e8da50bd659ac736886b11ca1b843848f350886145253ec0a90526388a086c0552bc902a60868ed508e602a2086c10d24d2356a086c5ef008204346d491d5104a21b41ed84418826105453e8ef6821b02a42c4858f021a111cb3840a9ace63b5405484691e2502a605485e91e9502a66d2809b1e4e356cb398ed529b23bdc1e380390466475441288210fe249d42208e950fb6018c73f80a9286e36a2220c09b0b12163c0028441017e03e425994b71e9539fe74a8e7eace7369401c85ef23aa209443683df2cdb139c26d966d1bc93c9e6d28039046616342c58e510bda59cc78994cf1cee02648ea881d104a21b42348ed5078a59bc1ee87cb09b604542668f26a7974f2c47656738bda369404d83c91ca200e411985890b1e4754934881d104a3b543e587f11d2a001405f80f92ce539462c6858f00ba017c72856738d5610e425952698bde59bc93456718d5612cab37c4130b1a163c20d84171b52597477b566da8ce3c9a41ec5ed107a43ca74ac119022e3a52b35c6b70d6a3a5674a94b51e4d59a608c84df098f1ad4263566789ce136c83f4909abfa2424ab54e598a9639649da890eaccb01fc0c0566381be4e82b30c6f90a05547ea8f8182acbf088c06681d6acbb183420441a78356069ab2dc13d194559661af8856acaf0d6c41a5655835a1d441c256538392054a0d3c1a7005559461a8815aac9f01149025355835a4d52b26c5830b02340a3a6c7490e9a1762b25c5ed09ae1d9418390f2ac93014c8fe530b8bd64c2ab23c019004e054a900c015240159162c3858119e9590e15992a4ac831384799562f8076588c92b83daa8df0c1c68d4d8b9b2e58bc6c58d250b923674219946eac7f0c44906563d88a65874b13563b8f7e58e637c8722ac6f01ac214808cac6b007c0a95633a8563cb2b18ce6b0db24882125c30b0495588e2c385832c4558be6cb8d671b1650ac6ce562d89c2589e2c185812c4d4c2e26d83dd2616130e2c185850d6a130ab15c047011936362c185850d6a135cb158d8d098558ae2c185810ec2135c2af5629803e4aa2b12c5830b0a136c35a962511ed589e3b0855eac4b4c2c26144538b0e160c3258452a8e3161c2c29470ac47026c22a5621837e1582b0fc4552c3b4844457561b904e233a04fd207013e09ec0ca87caac33192c22c5615a3da4f92a73c6790ab2528a334c7630bca19a2045c04700d2022a9bcc3b10df61e7a319c0752c2918be319862f0bb144b637c8724a24b449489684191f293e0e7c1937929cd585e559807f15f9585630c840c9f073e2c7c084151f0552f6380850899d31b041704ce799d252f464a86d319cd38de2f68e36a97b1b44a5e46bf8d861afc3cf56138dfa1e7c361850aac23183c138530f829a053c0774eb381ca4c3a757ceb31d5e082a9c2c7b52709583e3bd8712ac1b1ecc9c2560b8dee1bd42ec50918f66218c9439090ac130eec0f3885b10124f8ab03c21d069a4ef473a56058f860d8442b5339843a4ce2775ceeb2ad94c3610e80e10f6619e49865603868a15242765339a6720412b00c1650f5e0eec42d8809113e364c26f940c89e7059427953e3842e4f8a991d3232ad557ee31895faabff1e342888c90abfb1ec4a0755fb8c6a49223b4c7b70ed157e62178d8eabef1dec34e55f586b22372af9c50100e6103aaf8c6f90a1157be27292392b7e1592af6c04f2bd717c48fe54ff8b7a)) (q (ReplayFast.packedGroup 6 0x3172711c7830d91386673790589bbb14bc2be4b3b83461d4a596cb2d16760d341a48c8e9b371e543c3872a967f31641ab8be096672cfc1c88b3296772c941a38b3a998f0e6c6634cbb8f7a48a2596cc73165a0d4c65d4d6b89ce431a6a8c4db2085348627390c4995300ec642c5e10c02353a632c175082109ee1b88d6b04f52e2e91a86ce970f09f41574259832609625bac2150a9e4c02210c42127552dce10f949c911b1bac0b2867901c2120c44684f096631c14a3f464f8836193c2604a158a5e54f225fc05f0796483c3e584bf2889244e2f992589143121c319481b8d7e13423aec5c90b8218e23abc6ab0c81181629784d08c070ba49e840b781c2084c1d285872ad6526442f952b10ba23ac42f888f0ff61ecc10e94050cf203842ee84830206192c05b866f23ee5862294c55909d913ce0b188a1277513161a6932a886b19bc8fa929c84f3555c3674259842a153c93f93b50a5505665ba8b8f17322e1a0a4c1491bba09e41d783b107660c240ac8e19007a17b4719824d103a208c41388e51e7a1d8c4898c85142a31dc6328f1f28be3a3c08b86b706e213120acc7930f161dac0a48ddd06120a4c0a48ddd04f20ebc0fa81fd075a511c6cd414984f2052404b8159252e38620acc2790292025c02981f503fa10d478f812b02b20964161c0d703ad096621a8f1f025617b41d7827907624f5c74786b705e21e4c3c583b323a63cf43b58d9b0ec6321401c88ab04b2285463b8c650586207441384c5903639c221ac3af04f20ec49eb8e8f05e2080c3c9878b0f320ecc1d684b50a0e14a47988f3d0ed61d8c6428c93194e32a41c584b7098a2e04656948324dd09e617482791d1e517c78f84351e6213cc6ee834b1c3214a6b2585ed11f6209c12344f3886a3cc413c8e8f28be3c7c3c9878b03ea07f409c81c109b207543b69424886b0524238809684f302841018793040e1e2c0fa81fd076209e470c843506263abc1908f3d0ed61d8c5fd443584f238641498ddd03ea07f46cd81d1037a1e4c3c58f3d0ed61d8c5b7427984f210d4262c2430292025c23b8294886b10d479881f504f239c41b881fd1bba07540e08e22886b10d401981391e6207d43c585a704f239c41b8824305821e4c1d783ad062e1db43b28345198e334459a87b5064910d679881f50f16169c13c8e7106e20ba43c983af0eda1adc45585ed0eca208c66888e510a61b8c2ac83a084f309e401c828f1b3509e61d983af29063c2479e864b04f1001e04d800684f30ba42f4824d1c76208212ec0f9057d096e2708e6c8293052479e4259a8960bc4903881d2441052612d8e190082052426d8f1f28be3a3c17986b70bce0f1405082350f260ebc3c583b30ec648ac3b5881d1042211493a8e691e125214738864d06e20b2c463825918d1096e0a484db1e3e517c74784e71bba04ac2708f310142080c3c982070f1607d40fe876b04b6366c14891d3039e39c418983711d5e0c845b9425b8292136c78f876328be3a3c2f3825b1e1252147388ccf23ea512a12dc14909ce377426d8f1f00761d8c3c9878b0ed6517c74782f30d6e179c1e280a1046a080c10381f503fa0ec4325809b1cd239ac5c58829164e238423d83130bf2181c20987f11d5e3bb476580bf0642354403f8b308293179c1e283af0766096c73894831e12192c13c8d9b0076291404d886510de21ac908880511ca116422b847b086a377418488930c96028411a8d2107460974747945f1e3e1ad408c84c521e614a4a7e88c70dc2052437584f30eba180ca40425d908a08d435b8117118e1f2c12e82cc886b209c05082351a420e8c7608e1900a20d2c74786b7118e181c30086050c063bb479b84351aa201740088123032e3b1c37086e30f461d5c3b0937111a13b1e2f982e904a53b061d783b124420ba417b8ec084f30a44a378e1884b709e412d8f1e84f33b1c13c8d9a9d8f517c7478371253109e676382931c31096e7638e191daa3a3c35b812304b629141498d9a84b719342f383c5014208d44329207118e0a4c6cd809904f2096c01d87ca9dab19342f383d5078a028411a834b28be02746ee8f1f0076026452281190d6a21943e59207118e096c13c4ec7875e0ec468d82e906160bdc6ee8ec1a7ae3a3a74fc58d27213a5636082e69d030a9c13741df84460752083c5ef1cd9040608081df020d39fe3d5885b10ba23fc47595f70e2539de1d48163102939be27291069cc307e41c24e51843a38de07093cf1a89380e37f834106860b541b6452da6024ed42964de58e9654326e4c747251536be3e182292479360e2f0841b298934f689687291a3f129428b4cb58f86215a481d31925d1230e3e19658906f15ec0ec475f8e8a1dba35dc35b25f10b2e35b837105951ae633d87b1292657f2329c5310995191eac4908e8b5752e45f24527aa7a3b421dcc30f06d90ede25b940c864b061410c93bc86470864b0042eba6de082a14dc23f04760a5214cd53d062d02ee01c824d289202ea13bc5c70b7e18ea12bc5cd0b8a18ea122c23f2bb906e672392a525f1047e37d833e82374e9c0e84097823e0ba408d8e03075e0ecc04b8e6129060a3c7608edf1b06192c085c5e90ec64d0204bc2750236025c1b88e81001e027204bc11f0236380c1d783b102163a04a2e809d1d8e00e404b830f0a4e372441288031cdd) (ReplayFast.packedGroup 6 0x22fc926888923c623ac52188cd0c9e28144f78949043e4a0ca1180df0d721934a4981050bba17f428f8413092618b453688d326ae483c46386ef2889193e48f8a7b097a2a5c4488a9b152a52144b88a91133e22f444c88b9111222fc8f188eb118a21849a0919714da193c4a489ef897a56dca49464f8442152cab59567282203846a293dd292a04142ff844d089e1774017841900be18b44f7864f11a605fc0dd84e89487267c45f88eb1172222425e8a9714f625c4548854b11222a6ca42891f07861ccc39d87371486465c9a08a6d14c22524ab38d45292a2a762ff85dd105129861598a4392e22a4439f8a430e761ccc4cf88bf11d622e4444924d097a2a5c4488a9b290a247c5028a9d138e088494d93250bba29844a4849914da4e3c21a938a953b25c45488733153a1cbc3de876a94c30f0c3fc4a2d874a0eac9a08a04933f12f454b8a7b12e22a442a58891152a16524b8c9712362267a4b8d1cb153a0f4c1e893550726290a448c4bd0efb129428f9492897b12a42518a7b14c2384c25e8a9d11222a442b6899f0aba1df4014801b02a64372448c4bd153a384c5308a7b00420f341e9855112e21df48c490dd095652a493b8948897b125453684bd0efb167ca4944bd8ad6384c5308a9b290a008400d83cf07a612ac25e8089145a3b443be44bd92e2298401083cd00360f3c2558949011201fc25e88079f823f3420a8fe8897b12ac4a4821701c2058c1d4856b1522160c53d93951486066c44887df0a46201c9b58f4a87df0fbc25e92a6909b250c85a8583281621343ef92fb1c7e066c160939d14794ef69b889c6a5f7266ca058943032642d43ef51f5a5f616628d9c089124146b61078217124925662e985c30ba2172c1e783d30dd61bb44b28ed112b13f261688314950f19ecab7467d8cfa549215ec2bd138d1f163e28856950b0f3c1e986eb0dda4ef24a3c96102ca29923bec3cd079e0f4c8d68a8507d61df454391b300fe251c7e48948a3670f341e783d312e225bc7e4c6252a6e148c8d94a87879e0f4c7e685231f911df64a08a8f12d21df45484a858ba6170c2e883cd0b960f3c1e98965150e24fc5428a8100fe18948fa9536a35b174c2e185d10b960f448d683eb12ca2a1c49f8a8500fe18947eb51ad879a0f3c1e891aca16b038406f90b4943f0f3c1e98a1f1da22992498c3cf07a624c20cbc1972611461620c841b230927e61e783d313f23b444ff54cf879e0f4c4ed8ed1136d53361c0838303de1e0c91e54c7abea271aa62c0d703b152de5408ed11445502e1d283ab2682280a78fc0d91e3d4a6e3d9869ca3d719e433d90b594d2465c501508f8af6266a4fed19713f93cf637d872689c707fc3cf41b5879a0f4c0da908f09b2138c8ca4d519aa240ca0dac3cd07a20f4c84f90b52176430c29184d50369241e1a289071ddb1bec19e4a7fa68227f2167c371059e47ac94e498983420e0229fc2330bd2192ca05824c836b0f441e98a73253606d479e853f14fe07bc3c185a713112e3e7768b8ea943128c2be549d8f4e54a2a49d49302222482a49d2bf124147c64ed83eb13a1248649085c3079a172c1e7949323e22caa730c2d1067a0cec3c68e60a92724844e754858cf619e45369197140952062f3866b24f223b2a3fc78d0f061c9aa39c7b70e4d248625183cf079a112435589e713c61ec4a3995552bfa16744e3821b056e2482a39c7b1079e0f34224861d117e23ac34e867909262742130c60704c151461e683d3222d51263c6876aa88f0ea41d589f8a877037c9f4c21f02054ed610f93e92601397e2ad82150f4e397c9da93008ad715ac94d542f8a2e490c2855425879a0f44067857b08f14f5e10f931aa7a30f441e98a3326aa296a9e7c3cf07a6058c0b293bd944e3b44541493192623b4449f539183de48f29b0d23b124146ee2898d329dd7251c49c8625127619e41e783d323160fac49f8ed1126224e431287ab12423bac9b0518b879a0f3c1e991bb231613548d94a95952a2a5c3d88a9a952b1eac3d68a94a6e308941e0536fa3ae0aba9aec21724c94d0615889c6a6330d8441a529b87a20f4ca1d52998cf24c924c4c9890aba156c53b49899322155c4cd494d932225344c4526f8a221be4a7c526985a20c5a92cc72f0a8d15b62b68f3ca3ef1be428794f8a3eb148c7ef51cb87a20f4c3a2856f0a7d46c62b88f3ca32f1a341e783d101ea12420eac1f903e207528c4c3cd07a6431286ec3cd07a61374864d19709be428226ec3cf07a6432420a91b109ba42b2864d1cb09ba4322341c3cf07a21a0c24850c5a38a136c8ce508f879a0f4c8e2919d09ba430a82cced10a2d414606b8478929b25342098021079a006c492808900fe3d2c8218fc109ba3dda821c4d909aa3db27a5c3cd07a63dcc7ee84e31f793cf60d181b49e6f10648c44f35a8224d749c54f1f879e0f4406f80e11e3d36e63de82251b713c9e1e783d302c60594793477381ea1dca6dccdb910ad3cc6168811e9e4f28847688a6e9e3f298c3b989fc9e270c1c86e4f0986be1bec1d8833f067a08140b8958f0f3d3bde36184ca9ddb0e640ac4b8f82b22e3ca284edf86ba521a76ac30706120bcc8284b6796ce572229bc79f0a6e206a765c0af08cd3b1e5dd935718253b061a9834917d13a3e1ab8bd29ce3416417b90809cdf307c719cc0d071a))) (q (q (ReplayFast.packedGroup 6 0x6d41a989af036a02241a282d11e6207e41da836f12221e02067c223019e461a114c4ab0a2d06d61a280892682271c3e1923d04520f440da892d01be269a1e8c0890f86075691e81f125ce0d3a0dac3452682271c0ea80890f86215c0da88351322511c510816313c60f4c1e8935513ee52744ef434f8df60d020dac34503aa271c1e983d126aa00a41e6801b02a60d3c41a89070afa06d409f83b7a17a136c85041b58052006c0a981d507a60f449aa89c7106a15f40da80890f8648f4114820d2682268c4be89971336224449294130a2222f445c8993113e493425b816509e21dec379890113020954730434f868a07544e383d307a24d541e7834f1da20edc36c89f6876f285c4bf8a0d1416397c41a8a10869f174c014801b02a64d0401083cd0b960f4c171827320be0d3c1a4832112fe599c09f9078869f075451789810736281a0eac089138e1f0c9144089897a255404483590d6502261db897b13ae075439c939d05821d1c1e983d126aa25542eb821b097a0d3c04495110a56288c42f854b11821662044c0890ba600a400d83cf07a6055c17195ab28a114ae0ea81a10e724e742eb8955097a15ec6dc94c6869f086c0b1880c83ab0edc4aa85d7043612f40448739069e0f3c1e98a35130a21348e5857b1472152c2cc88bd101214ac0c18139036a14640ea92cd0a1514ae4aa8739097a0d141ac93bc876f12f42eb87ad12aa1ce41a7873d146a4b6c8e588bd1472227c42692fd06a20edc295484d92aa0d3c0b181650a551cf639c874707a60f449aa84bd0bae1eb44aa8089079e21341ac890f25fa0574a4985190a161e1439e490f897a25541ac85d714e6153c276484d8e721d1c4e387bd0e7b1dac39c46b3a68225541a784bd068a0d441ab89b725ce1cf22ebc95501121ce41a784bd14ee28f4a0593cf23962a344878943042e42d435989c70f7a175c451834506a20d5c91e8a27142207bc9e245d781121ce44cd908f0bad1ace044890f128642d44aa82170e72472c546834f147a1d1c9e784bd281629dc3d783590dae2844451899b2a22289c42686b29147160c451490f81121ce48e58a8d0b0625549e7940b069e28f453b84bd093246dc534899b041e04fc0c9890f06b24d4407282b31405243e044873923962a341a78a3d236e266c0c9895514ee04fc107849914d2160c9e7940b2682271c50187bd0452039491e834526a1241e483854b0ab2265a483c99b0aa62a32451c13f2a3d13562a9807f1eed022639c834f097a008400d84ab0aea12a42518e1301124e5451a8a33148224d44ad807f09a92246014801b02a625323c0d2e7137e0b44483477d8aae13b239ec9bf1cc226ba39cc4bd13ae1b444fb472f874a0eac53f469b8e8e4b2a295c3cf07a628dc7688a18869f275c1a786d109790d3e1a789f68787167c23c434fa3960d3c25583c289bb1bac454890e87870d3c25183c30042006c28d91b287870d3c1d383c30e7e137425484a31c2615d40cd8583097a0f3c1e98ed10a561cbc34d84bd127a29e451087ab0c4a5942397ca5f127228743d5867901c24d7234dc0210036022423d83a71dd6038410b807f09aa28ac0b18351279a39d226ac3cd079e0f4c31295371f8613547ef45d7879a0f44828452b8b0612f44b7895912be1eac33c8625242913761a784ab09ba125425e898d1276128c7c684a90a36258452a8a6b09d61eac3129651143d13761e1834f097a00841e683cf07a20f4c2958a630aa615d425484a314d6384c52a86252a6e38bc8d194a909b914ae24a834e878712f41e18a8f0f5629cc1a783cf07a612ac2ba84a3092a25047098a5b14ce18948c583eb15023b44511965112d10f0e254834f8efa279c54a8755074e12f41e1834f14e6247454688910b0214ac5339197093228044a0867b043e57f435c88b9264a187c31188cd0e721cf4414452b8b0222441d383cf07a619e429588cd0e5e1ce439e85d7132e08540c892db118a0e2c9a08a0101ca25a474c8e77296d175e33c891d0eaa175caaa88bf11d608841e193250d3a187c4a445d78af64a2c4e3452b91724b6cafe8997284a25021a7ca95074e12f41e783d30b061cfc0cd834f150a29dc8f588d1114614ac5138ed1150612dca06896a8a57160c54a91eb097a2a1446688e70f0247ac2eb84a70a55175e4a190b512d6085c73b452baada29721a7ca95097a14ac2eb84990d3619e433d8a6313f622742a59341143e0d3c276469b93ae2a5439f8583074e12f444e854b0b2a22e446686ed299d175e39f8583074e12f449e889d12621bb42eb88cd11724d822ebc6790cf624ec8cb892e8a57066c39f8583074e12f410f95fd117214ac37585d70d3514aeafe88b90b0612f41e783d30a5629bc7688a210dda1a6e46686790cf627f4531452babfa22e4453821f0b061d542a5852d0a5612e448f891b0d361bb446686790cf629948cb89fe8d3757f445f88eb11720f0c4b888cd0d365254374864b1293188c414491fabfa231445c821f079e0f4c48f8971119a1b9c285815d102a037c070894892e319e433d8949943e465c4fc491fabfa22e410f86ed119a19cc33c867b123e4d041a78908923f57f4462821f079e0f444fd849101b239dc4ab4891879e0f4c37586ed296d193e9058f18897b28b425e8a970b02247c1e1889115362a54a42899f1172) (ReplayFast.packedGroup 6 0x24c61c589ba925f0ae44e149238442087c10a8987056e248a496ca310322261a3b7c00f0a921dbc431c74510c5174600782410476174418a46558caa0ae432a800f048a25dc4f089e5056e1ec44949283108623049748b750a922774492c7452515195632a8a4d1236091411d823f057624dc14a80b51e6a125c52346558caa090411f800f25c2091411d838b1332246c15d8891052a02d479a849713151956120823f001e4b844dd400f8caa0a6c00789829243043c14a491f834615c4b2f491b848a0a5c11d823f0e73522414a46558e7227ca21ac6550869246625584a9057d1ce6120823f0702068400789c3073225da007c2b7001d08c606b815b844a4e8a007c2b902b62784122823b047e24a44f289f3046226ec1c98977044a1ce40078d4a8e7315242a689dd03460b0a118c919048a0904118823f13121fe4925897682b727cc41a834505721ce448d89ab2cae26cc4f589e50f4a24a44a8815b0946272a0adce0d02b5246e120823f07220e6c4dd898912ed1ce643c89ab0482009c11d80190e7121e6b028878848b246c4d2824513852476598851890f3090411d83612c8e0c52122c24513760e341c589f310f225da48dc2b1134921e611e823f0af621e406b936e921f038499c49078ab2292244dc999071628ea448c93712660e2c491486391222a2c4318998912322444ca854b131d22462a7855914e1218e2a98a74901b0874ab5480b9662146a122c241047e0e041c181fb0f1e091239cc1571da90a6e06b829a8e5f035c52945d381ae0a522e8d3712c8d172e355863a8b871a1c157456d901a1ca437d83628ad71e343c29391070914ae1f58889113612143bd91c689e319e401044d58b5e35f225ec7950f0e1c8a258c1f32bad0f4e00d874b0e9e18ba1e6c035164d0af62a9855d0ab234420dac3931925036606c8397072a2e9a06ccca707322dea044cb63182a0e6462240298a3e391a010c7b3265d006e00d84ab0041006e00d89e28043036401087b3005206d415e9197011224e452a80e110c64ce2044c2bd232e036401087b3003606d4044894314d208746b1956a81130af48cb892d011247dc06c80210f6606d410e956b10b6358c404894727c6258215ec021076a4ec406c40218e724d044e38021135e022401483610a56255207fc50b0a2d00a6014801b80360af2014d49301fe022200dc9d7004226bc04481b500520f3400d83d306c258140a98646879f08649918d9281ff144c4f1408d8f62507a010d493097a03fc04480210036144c04640ffa92612f400d808900520ba40ab859f0a2647dc07f856d09624b541e744b1803600a41748157079a0f4c52c895f14ae296c0a184b7213a138485e43cf803600a417481570962275c1e68143079e135403f893f096e250226ad0431eed0f3e1e683cf07a63d2c8548417213912c604485d30b8617441e685cb079e0f4c4b1896512d212dc2788f4b0e424614af140ff8036022401482e902ae167c28991f70ba6170c2e885cb07a612ac448890701fe258c4b281451af225a42b586d912e503fe04491f7036a46b409e84b10e5e29bc793893d0b0a060c03f8f1f10163ddc07f9350896304f404491f7096215ac4878a8109aa24fa487c3cf07a635e44a0849500fe299c1f58f6e89630f341e995850db212c2483c0890a26224400d802905d2055c8fb83d314b2257c52b813d1af20e3c9e844bd897a278a341c7b32c0d12f634184bd01b21ec40da895513b6275c0b28143283d1a0e4e780d90d22104c34184b3232e243c49680d90f6206d4afe821f117e478c483810501be255a487c41310c5241e10f807f25464da23c0c41922b11a0e48d8738896301fc4a542bd9236271a06cc9070f02279c4db82bd125a243c4e78955036a058c9f182171016478c082924f01b21a0c4e842bd896225540b181b513c64d3415e491b836a4e12483c907121f12944f3490790c612b44f34863920e2552406c7bf1b6d1e06044878100360d741af83cf07a63b44010880d011a2484390895513ce006c010808d135e0aec4e382190b86006c12981b5079a0f3c431885b1012241c0c3818502ca29641858f82920f243c4e74863938e170c00d8253036a23744318906921f01fc496490789522972431c3cd079e21361838f82901b02243c0835f138e0224a498513036a4e144f1478193ce022437d87bf0d561c9239ecfad082a3eda2ebc417083645a2278c1b5079a0f3c1e9916522b6105c7d841b592aa13c425581b489e313c40da85d70e730adc4e344f18e7213c449083cf07a6416239cc4a7036915ce89685170e5113c608881b5a57e06d225ed26f011106d60da892083ab1edc39241b5897a02242898511036a0d141e984f103aa271c4df89db13ae278c1c58e5912f6277c2b9838d13ed075604483b50f864d040ea46b383e248f2278c3450112175c9a089c7196a13c22ebc34d136d13c60da84bd0112144c28891ad137e24b44ed89d713c626dc4d3897b0b0a037c0c885591cee3cea25ec4bd068a13c44e3852b857224b44e789a713ce085c03f80df020a478c45f95fd106a278a278c4bd25ce0d1404483b5069a0afca67892d139e269c4db84eb00fe0d3c100868313a247c49ab931310c512f68cb9341069a2744a67892d139e0fac03f8e51056a279a1e8c41b225d06d60da834d136e)) (q (ReplayFast.packedGroup 6 0x41c43788271d751e464d18d2708ee07dc25b80048b6b104c384922c896f1c8495c447788ee35540bf8e1d0066018415e804d096e17bc23a83db1b3e4d8c7a044b7857a12dc02644779aaa0af402684771b52106c25bc4711d9d11de4d7898684130a8414a42058b8218ea0ffc033245907de104820503ee07fc23b8413096d11de0fb8205041207fc23b84b7a95e3aba23bc1f7040a11dc03082090b1a07fc2c58eaf086e3a8c95c8709136d11de0bf8e011a76082410285890b1a07dc0ff8eaf0a32371ca338eab006601843848477132648747538ea30d6a105cac944778066018415e804d1b5200142bf8d81245a11dc20d8ea282ff16d40bf92e3134105fe2c4858d1316257c4ce85b500c21e443c485890b1a07fc3cb858b0e4e2f8c0bf8b1d16422c8c58f84b7113a3c8458c94b50709262e2da899d00c21e243cb8da90e4a35a4a848be28b6b26742c4858d136616d428c817f0b1a162428c8ddf0b160c649368f2109be2c222dac9b3131626742da49b38f2e26743c487250e4e16242c6895e9317267403087890b1216343cb858b1a7626cc28b851908261c24392843d1d4600d44c58dc7136f55d435786b509963aaa4c5c06128ce0c44755898b2b2526ce4ce8209040a07dc0ff8eae896f01842c6858b163a2c8425b8b1e935711c46a0499d933a059c4d1c2bd08ea01324ccc4430c81059e0fb81ff03a20af402687910f1216242c58166930f104c4cc89a31de1189e2c4858d0e4210f428a406180c20bcc17482bd009a0c1c1848dfd1b6a04a4313800523a635ba313c061060e26cc2c4858d130e38722c7c763164d0f762f0862680c326cc4ce858d0b16163c93683dd061201822c7c2f30612370a1eec30905d217cc4d982530026163c993899d252e26ac6958dcd1ba2376c2f584db082e0f7443492751bde17ac3b18e69199e2a4a4d9c2fd05d20c1c1848e011b8e4b8c03049af857a11c402642f5a422224c17a49ab935600fc01a8d2a935737340188d408b1f16342c7860d0821269e0888f06934b2c141a98c1082ff082410281f703fe05fa4d1cd55082e3b3a4cfc60f0c79267648989a09337534c23349998b1a163cb2e4997807e052c4cad29307b1131eb0c800b098d264e2c6858f086259724c8c5ed05ee560a4c6c6b50d6e263470b498f8dc616cc901498da96a37f20bfceaf1aaa05fc6ef42c3802658d215ec791057a1e24ad042bd85860af44c694d0857b16242c582bd131e152c2a88bae931f162c2c482bd1756155c5d4498d858616242c5898d17422e8a4c6c5890b162e724c5c6af0d6a1adc9598e8c930f1c8428c42c38a9207dc0ff82c2930b2b842ab8aea8edb1d043b649838aee50624c0c7a726d11ace379947c8ad70d6c2b5952f067e1e0c359497f86c256624bec01524f525ee9528e4692ef1adc2f287630c9a1b8c4799207108a09ea327c64f288925ce2f584e10ec2497447b495792ae05bc28249718fd6513a4b7c6f90e4d25b63d8869c92d7037c4ac41df8ae2068c0ef496980e6375a4b2c6350c6217624b1c1ad0ea25074267838492c31c944afc4430a2d257645588c510c257d22b6c6370ad9256e2a68c268a5b064c10a852c92b3087c98349578a06391c37e82e287ef530c1fb49558b9a183c3068077005525463a2876a84f309e431992f8929b08cc721494b842e01fc4a3d3152ad9245602993928c231844af0474da42e245200dc01b0e99069e00d81a68237006c08d494580364e9a4a1c01b2bf5250600d95d0927f006cb05493d80364c3a49dc01b26b118be00d862e8d0b006c34240e78036039a49cc01b280d1a2e00d868a8cff006c33f428780360a1a49bc01b24d524d600d92489267006c8ef493180364782015c01b0055176600d85d8804f1d843364019804e00640ab492f886218f2496c55b2929138e0fe84e2925319ec94d4923876a2e3a48dc7c31e110b2e17982ca9213088448442dd8baa0b72483c35d1e6122ae3da95548ca71b0c329489b807222aa12dc5eb04b505ae110816a91231ed4671444182521102077c01b052e0914077487987524992431c20f2a151b6e20c86da8edf08dc74e42dd8dfe0b7232ac389173113ce0ce954e857715349a2429b8bce199a007c29b0576003c1bbc5750ee10c563dd937a8577278443189230b021dbc15b831505761954120823f001e4b8412283ab147e26744a2837706e20e3c06f8a1310f22a64279896c90c71dbc15b823f048a08ec14a80b510c6352c49448638ede003c2a4886325151dbe3b78987048208fc00792e1149a0c54527824504760a5405a80d11122241c6a5476f847e08ec14a8241047e003c970889b062a091405a891b071628fc068876e9237043c120823f001e4b841228315133a226c05a876f9122352c2e8c5490ee10c56120823f001e4b84497893112ed0aee120823f001e4b8412283ab047608f449985d112360ae43dc82bb1436261c518892d052a24dc598838f01be292c504876f062a0d744ae8a5102ca537218ac241004e08eca8083148ba324cc120823f001e4b8451d8999144a29341c785d1141d246e4998241047e003c9708977123628fc5148a4f071e284c2e8c35b0ba1246e48d8655048208fc00792e1056e26cc120823d166224a43d882450756037c4dd89d912a20ddc74c493392ee08fc007824125c2) (q (ReplayFast.packedGroup 6 0x1b1e363931f2469090619d83410482289249dc90d127532fe1a68cbe99d3310cadc8c1499c704c41054cdd85b20e0a501d2dd1611094e501825281cf003c0734c0f96be30bc1cc8c10972b303c66e4a4f949e2c525c6cb8d172a32341c78cc4972b35d41ca8c82971b2e546ba8b8c981f57341cc838b181d33765b795cf16b9336e16b83809997315c60d8cc787322da264dcd0b19960e3466b4c7997be315c1cd8b68836b06d463c46558caa331a53ac67f14e9324e4a092ca984f02b41454bb3982e304c5f480a91775292e52590c896f32de464383991935206e3cb881a975b147c0a44a47948e12da5d5c58d05cd2ea63a284b6974305340a7802a973b095413686278142189a5ccd2a50c1a53b42074b8f96624a94768453f879214fa4bdc97b166128062ef8a00834f069c2a049ef83fa27ba440c4d911012e2ea048b62835717240d585350056069465e4b7b83f202cc4994b4d928a0baa5a3c31b1643133c88b41ab835606a43a9417782ee082a58fcb05185e2fac5ea8c29184a058ca6f4aeb968e2d242a68b4c95cf2c3c60d834d17e92b862bf8152955b15642ab8b6e9547317458a8c21188a312c191c3590645262e4c594bd0bb11c06380861a95370ebc1054a998da2305254bcfc509b63f8254acc11270a30a2549c7bf0e461e645494a07800a281c1054a938f7e1c8cb1d878d12c12a4659886331c8d2a3e57e8b0306aa2c4a546c37b062d2a2e0ba870505a20d0a542c07712892a0e36283169503085c5564a7f86a22ad253eca25067d29ee553807f16bd29e62728fc094ef28941a14a758cc21762539c74f0e9625923d1c7ad0f463452538d117161129267af955920751e1e3ca87870e4d16361d784b70b1a2922537c79904061422534c78d14d129b68b18fb9082e45aa535c93f0e4509ce97587250df609ca534c6611449299e30d85d882ef00740bb4a658d7e4aa2531cb8b246526ae3e189aa94c300142074a5f938e09aa52ed3af0995296e0368270949b29347ad841b207d29662e492a894af1bec1ae81d494ab1edc4af4a5195420d3455a4a4f869a2fea108c21504222b12526d02d206e10647ac495783b6255a525c4e7076d29263a585d8948f3a7c38085d893b739c44ed94ee9487147c89685169483154466d4a3f8a96155c66e4985930a152c2a68ae6947b086c551464f8e22193a51dc01b2a4128e686690a508363dea51bc6bf146b1e5c9544a339fee136c7fd4a319a12343c2ad8ba4945f2ecc2ab8bac945b139c272919c945718442064a299452428c7bc8417215d28a6514841b082a3dba514cf6d08324262513d0ad2142105c7bb4a258e061bfc2ec465b8cb612da511d507245d28866b591a0943f3e1c884841b21e905de0118176943b1b045974a1b8e321c7c25b4a19815603da50bd1bd1e5e3f1420a8fce87a3449450b83d11f2d285e20a84171f35284e49f87249423411ca969032941f282c3c681d4941b1d1c505c7b70ed528263c687830e490a1e3638135050d281e27e840a940b17846a74a03802e278a500c05d0c02393209bc1fb040204da4ffc9f9104927f6498850a93f70a1433049f9806e200c3f88ebe93ef04b40bb4639869e0d04305863893df1e4c2a24853a2ea06fc81147ef90a61fba2c9c0390b2627ba4f9c9310a0927be01c812083bb192c0ee49e7a91e29f43f549e586f20a524f1c6c105c5278629e89dc93bf1a8ca9349dd8cb6119a29dc53b09c50dfe1bf828a87a70ebc1e984b6910304640df803705ea1ffc0a54523813607da263c5e50c960f2429186b5119616ec4408897098d276e1858e7093b3401487581bf20a5275e0d489d1834a00aa4e7cf852a7915ae168856a8f771eec2ba85a6939703bc15749c780e201b410549c3856e0daa4dfd2f9099d26ee17c8eb8932b139c4ca87e2936f008c0ab49b3838e082a1dbc3b709ae138484e49af815a082a4d5c6fb28a5268e11292f292d31be4288872a848f17a41234005800a25a24d0c005278118460028610933b00146744537800a14da40dc00510350bae00282ea8ce300143384993800a3a524c6c0052ae1262e0029612930f00146d046bf800a1afa4b0c0052bd1257e0029378926f00147204871800a4a52360c0050d811e7e00293f28f2f00149fb4791800a4e323c4c0052585189e00292b08b6b001492d45a9800a24da2c6c00510e1162e00292268b130014912457f800a486a25bc0050f3d082e002820a88ef001435f8f28857b517423488ac82cf24fc3934107800a071c9124061800a25a4206404d8016000c05f4005820e11dc25b842f088e3bc46d4857f1e42018415e804d000a11d46cf406182ce136c2f085a910de21ac40288e500c115fe23b8107096e111c6d4842f1de2059ca3394b51bbe3a4427385a910ca21bc435884511ca538225bc477088a041a030c16709ce00fc03082bd009a16242c59237114a43ca23bd311020d07de910803928ad05fe2e485c10c79059e4d781070b121634a728ece820f041c2c48477068a1e242c6879712c24ae2083c17f020e07dc23b84b71c0e189c4d18d6f000a04e40b344b7934605fc0838d6f1a6211dc0fb8061096e1c243908da9000a106c4c684e72b1512de95c8476820f041c019847703ee018425b8da90afe4ae42da94ae820f0af402689ab0f22268c693806109ce) (ReplayFast.packedGroup 6 0x15b624e86ab0892128615a92a4893b3f347ec87bf0d561cac37c8d9b2542257c52582b9093a12bc250906112c22caa24ec2b9140615b452786f90f7e0ad457387a70aae165445c8889093a4184595849712c11276224849d07d2375e5f68ec726ae375a7eccfcd05721aac47e84a52b622cac7e7c4970c293f363558691195345ec6548fb322fa444c8ae8601052655ec20d862b21d2586c46c4fc39b9a2c0a7cdceed068d3e5e1858f6a9f1b1afc2654f6f85de43627b6c30105de3df27add13305ee43827a5c2850bb13d065f28b571e770e4c5e84f35862e52b418e4bcf80ea24ea1a3c347179d3cc6149831c8b7345747d9917d0b72448a797d15d2ad243a253ac00f075e16343c68a750d820e0a794c0f70afd06be00f81ae9e4f19743a946158c661852790c4a30c8113fe17e84fe9e3f1e3437a8a749e13100403b4eeb8c1a2982771d10709ae4412760d0e91a3a4572753c53b0415185697c84091bf218541a04e9da5322d82725c68d1c953a3637c840e99533ecc8bd915d0836444c8bd902519524572725c0f5055d380e5508ac906b22ae2512d37f0bb11c1e25b86110e0d06be00e81af138d0cf6512833c9b7354649094d87806a00fc7b54d7d937e5172689c12d05cd343e1bc81ae99eb10e466fc0532bd51b96a3987b728911b7e21c87028b5b1b942d686de99ab1534a0a8959117207944539308993b53c486b43479d820d1a64dcb0d25be57c2278c4f119e9323e2388b2a8a0b14147b84b47968e2f52282d233161a140c282861725bd322633d932499073a346164beb9f6a1d847dc4b918c1a18f25a3cb0506922faa568c12d05c929aea0e81db2ca9028e08880a294cf55ac1dd8cdf1a2512f6641838d1961036606c8d0f19150ee67538cd307362e42051c155051a011c962808700ce0194051836b06da0c349bb83b8885f045c08c914a81470554023808700ca4b1414680a3134e12f415783b882ab055408883b30773023c25282be82ab0554088808f094a0afc217836b06da10ec00789a70bee0ee47018a6682ab04444d3808f088a055437c842f1d7e140c1b1850903f2003c4be94e3008a129415f8ddb27ce517418d41558222023c22289a702aa15b66ed8a0a82ab29ac1b186fb02223604725808f088a269c1a284bd02aa15b439187a115a2044415f81111b02361c13e8dc695a304440478445087601e420984931642276c6be854915a2323c64480e1193929ae0888b47257a023c2228ecf28323a7414a89a7259e376c21d82e90e12104c007834500f2129423c82bf0cbe557c53587a1193636e4270911921ea467c7759032968f044404784a5094610ec4d3835d088a0d1415f8d8100f212f418d8b471b0e09f44c987a11937326c58493851dc633526c3cd8705293c1ea008c549d4f0e5c1ca8b9a998b33141c88ce094cf3a9c14a95950546299a6c3c0431b0e272a778d05720a9380e6c382bf1b0225f40078043051e24cc0778e030d160aba1dcc2bf06d6003c96783b91de20a045124a678d160abc1408a2514cd3bc66c0897d001e0114967830f126603bc9bb4eeb80725632767c045039a07244d04ebf8a22391a75cc5112be132266478ad109da03846444c8f95a24ce46468959191d2b4656884ed15a93abe755903503823fda755c1c3037a4282753c2d5063535e60fc8d788a87006c2a14ea3982a4e1461f4a698f2a29a274fc5270a31338e172951d130d04b60968ce29d3b010c0e381cb13413a562bf815694971e643c5872a876f292c27283b6868f2bfc1a38b029d231e643c587249d1f37d423c4e8d97aa0d5c5824e7197a64e145ef4c87992e4e146434e598d8e3b4229dc53b103539464569234953704c40968a9b05c139365f195df17a936a69338dbf1b51390e02392d70e512ea63de8ba88cb7195c32d4df593ba37d44af4e418ad2133271fc22325e52a3e0c2821b2a25262e547898b1c5f0d64a8d498b9d1e307a0aac1550f821ca46ed895f06c51dde3bb898a94d717dc5354db59b6a307270ec7c1296138660f984909c2f41140de90c29c270e4c5ff4a4f949e3082706c53309a1381e1bc8e01a9920b9a6cfc2811b3d37f637d89388e07171c2df863c88bf1c0c3828a2508be1042690cd21233d16a60c4861b0b5110ce03584332c5537be0d08c269bbf1d8c9cd4ddb8f1a1e0c39146858f2a1e3c3648684840b17241024dd7976e0d3457d4bed960e2fb41a68c129ba30e346044dcd96020e3458a4dc7980630541c68c449b87178c9784db9a33a34748834db7872630326dac625183d36a627291a29b4332f43134d9f84ce17626c9ca251275360600b92ba9afb386468e8d54877325f4022808712760ee49284d7983e207421e9c7bf07a514b62a7852c92ef0bcc4bb4d7584363f62262c2190989046e007811a932b00fc4ca4cdd928657fa0a8c05102a11d2e3a58cdc8f471eac3d14d6f8f5a4b6a6b5c00f0bb1189e12a86269ad316149ea48a3841e228a6b1c035279516e63269480897f16e425f44c58cf6131204fc237013d24e648689389aab4674272909e9a9f44a48d08977227929d60078a749a830c1c17990de9a77306c5ef8353161d34c660b83eb182534ae19f890d126529f653e823d0675349e1ac8b5c9a2b310c60a83591611344660d8c5506b22c3a4d2c9a517a9343e66c839b1725)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc8a74b39a70a3c1a096c20b025a37f2349c693268d28f60b58a3c95bb05ac59c821715b9465e2aa855b1899134e8ce943d161d11de23b948d09a520c641883332ca92ce60b58a3d1671460e3d3859ca13b085c84e4a058ed62814078513380763d4a4abce4712ad28f610f8a3c93c7465c4f140a5814a03da7fdc3c5078e460a718c78d1a5533ee17b9132946316042c2858719f51e46518879118ad309e37d91c4927309a449c49d19ff62f7a0bbc3811c622742055c28b184e02ac0bb4b7796ee2f8a905c1fb27cd04de157813713953ca671f91f121ae0ebc3604cad97a22f941c68bd297132e240594caba4023ca40a94ca1994232b465885511955427e0299596993b32748d941ab8b9a06aa083c1fd020d38fe9f691b2955b003c5564e07824e594a6fec0ad1c0d1c061ae8dfc819303249f742ad80da0ab2344c6890e011e8e2c887a29ad31aac84f4ba9875a2ea25a3c0cd1c7d278605789e087df0f2c1f74b1f968e2c7a1fbc3c707ed094ea2182528357171c0d544c789ae131a083c1ef020d328e1d48d689943328465151f798a2153c62a51f1a3663e4486b51eb8b72166274ecb691d3a2daa646c1f9040232328f0c1c303823fd28efc94503ad474e092850aa39704a47c886c505bd471e2bb81d8a38b2dec19f51bd98aa46de5fa8351161d16e610d85b8950b475c8ec8a8503ad1bfe2e486ff2a3146ce17e83070612414a523c785148d46c657d8bcb06b22eea8d6c27d29e1336666c9290a3473eac7d8c4db1f613d767ac84db1eb9467e07782be8b1301442c44b7796ee0d64578519da87a16e28acc01700a6556a059c19f01652b0e03492c6945f2c343b99158913b2b14561889d156d261686184df23890ab6156826a90172614517436790160d9a8ccc01725ed3a9e27c84f71d4d465e1d782dea28b3e8c89e841722892d9e5b38b8a9faf06bc1374fa1882a3e827e3cfc71fae10547dd5161a2c207628cac37b0e79345e539838495d3136c7ed4ae3829e24c48894aad927a2e22518caad171528be5718aed0aa22ba22aeca31145e15642ae8d16a31719ec630518986120bcc8404b4d829e2d328c2c4cb222d45ae36c8c2ea2d3089c2bb93d8a2cb0c3cb2a516383ae461c613516182ae049c0eb4c7b98f63e22886cc57184231744ae8b14a1fb133c85a831a9993444c1614cc3818e034c0154c7ba1fa1b6c8864b9b87122d6a5c9cc8b19860e3c5c94b8983f607cc0e84b35936e055c499812906850df6198833306fa138c1054b3398f62ccc5c48b9a96670e6c1c78cc892470eb41d781588cab0fa46a241b596660e241cb8b3482b306d40ac89230ca94566952826b0c2601b424841b5924606d40ac49af870207e44d7514b8cf623423d1c7a30f4e1ec468c512f856e0db2892c12d1325446630096148e03100c3804bbf8cf619e45df45338a662632882c4db2209444e0e681c9041526de00a89b6991b02cc4984c718bda518c12646c58d8a4fc2262cc8d18e2318459184c5195d0df6105837d15a143ce4998342a1c313d47c64ef78e8a3bda86fc1bd209536866d0826ea1bb31145b190d987362f62864c5130a1e102a862ce4b057d42fe4e582bea17b3b545ec50b58d7e4aba857d3fd18b5415e0e18b6e99a333448624fbd9f0a2e5266cc4e109ae3ef2650cca70a9a3282666d5d919b20e246664cd189c2415a656c54b0aae32b225ec4bd198b33141cb838919a12e2e5c58c3ea15b155c5514dd196322ca41c68b1a897b12f464646c398ae374460d43839f0a54f41c183810d864c7a854cc1304364a62670cbf5161e314c60d8163079d29065208ce0a1472c0c5ae951517d1247648e836a933b1d1c4ce453ba54a09b452f86130c2e07e40fd853b0a1542860ec918729e1427e22192449efb0bcc7be509d8756598a847cc450726300a83bc44520ee028a0aac36102a93c4e1798f12948f1e343ca8799148d2a6e54d82e2a0ef0adc047505986b6028a82bc4d72329273e4e7945c9fb33f64335505597a22d5c1c58bd2a0a3466485f84db21453d2e30185ab17c528ce51984e72b791e462ae8b688b6f1e447a585b6944b51743a8953c81e324d43b54061800a082c03080f1005526be718838103f625523c0c0ab135d16de3c88a24848f19b42db82468e7b04a44c345d78f02175c39e449d89521272821c4f70a6d40fe5848bef06a2310a746c6f71d193fee60d839718ad3fde37d87249a7b01fc10f9305245d1276355849d0f7e34f27f0c7630eca46027efcacb15720e3455b4f2786f63c9a78fc6f71e3d0f4e3df800f07a6261a528ca5115713dd603f8b029db71d8c6af4a8395063cd25bcc4e71ee90a6e14d88f68e9b1d3476d43b987722de2654cab9154e0e645654781a2c21e047d5449d894a0ae465488fd25f2147424e4ca98d561294348851f195138ce03f890e9b9b37341ac8e329fb349e41ed4b7b84022dea7e6cc57270a308273ec61b0b192e76028963e953f0bcc1849076940b1e3430d44d587b613545024a4b982a13b461f472b97a62ff41c88c208b73087c10a8a9e853749e414d456da56e0e0c16b8387005607e40fd8076893b16e4355849d056a1cac95282b90ada56ca2dcc49d056a4a9435586912a9a45ec7d9917d22ba459c01a957b0b7243a473e91d48b730a342dc472b8f7e366c950895f1739) (ReplayFast.packedGroup 6 0x10d61b8843484f71adc13d527988760432485c6e325de242a8efc11112f926567bd8fa9132a3f128e2c33514bd45665df9324a20b12b45884ffb84360eea740c67b053d37f61ae834e9b9b1c242d642cf8612045c35b82ce943b110450e41dd8bd2077251dc6592209041e31581068bab175451d4cdb8aae49e2199c79506652b760368e80834b069466d4a3d95ba164451e4131826237f2533c3c91ff526ce0e5862b13650fc66e6938487df0fc41f7456d801e15b226ac5dd09a9237646e8a66921b24348e24b3580aa456200cc0191669410e8218a649fb3179c7ec45b7801e16da3bbca6f0eed345e00791de9483003c68b4a3f947e290251dc5c914754ac62b88230a55f22e492688c50756205414f815d273d4a9e30a8e46a4f3086c9ba51e780a6479a7b9c4d71ee5478693c8c2117ca0e545b74f71a3c2409c0de90929ba30d8415f49358c9a027a2c5c9350b151cb620d85e10e59077604d95c703ba192c739855524a11cb639680091ac5010e02195f894b711ac3b947cf80be1f3ca2241b5836a374251dc6fd1475277e100833f14b501be7b88e4b00de277a951c93122fd1a163428490a2bf05c419d42738f7e09ca8add15b22ea136c8af515b89c2135c8ad529b906a1462937c1cf0ee116262c483808d0f1a1c9374dcfa5a209dc19e4d279a4e2db2334cb1517f60d4462e462b821e0bb435586910f261e2c1d680b505260a3c3b58473012e02740538dcf285a0ba475d882124ea028c31592950cd23d326e7c3af07620eb471f8317195918ae2ef80a10c02208440f92750fa218ac20d8d5f1a6a3b6c6e75295858e3d32949c28f27120ac41455209a41247e2948d65502b215c40ec4589875e07bc0fd81a10b1108ae115881b2a814a260d091cb070149ce8cd84df21494416152868e9e7b12b479e8b02a1530bdc7ce4fdda20a42921bec6c106f93c06326928924e504f609e94c116ad04f609e8f0089bb0e9c26e4f3d983a42a460d46ff85aa1bfa5c2c6ab16f717cc4cf426d8f1a1e14313826c86671e1419989e290971f0c1af8f3c8e7f1ad4425469f9286283a26ec73f0b0613722a9c165041e154c7ee813f0d3d229691088250fe2207490880390c96026c22c934301861484452488d8b92171c3dd85a70ad21d4a1a0cb7b14d20d02340c6410d021272266cf19170a48fca22888d2949122e306812b285613d426685c10e925974245858aa4c701a493148a18856228229bc5e30832017c29b527b86ba047a918c3db1b3f1fb443442dd84760944127827f05ba367a083d23100ca004c08381cb0f1147a608894a88fdb02648f487ed24ea31d40618393199d49e693c839b07322f4a93ccb57072e2d72899c9c72c2123b61ed88ed226549de215851ea4df1d0c9ad4ff78f6e3fda936d33525054616a418478877719ecab9416b82d60eea85fc28d217d250e007894299e333c48c2419d83f606744aa526b936e0a2a933c5f1133d499624a94ca8edb1db4960525dab7e0f7a542c00f1509496e30a8ed08af315e43b84e73807251d47395253a89e4e64667462f8c5e376a8fbd2a919a147d672584b29537053c02b437d86fa2a6a825c1db283a4f827eec1932639206e298881a9cff39fc40649818f4e3f744c04d75917e079c998434982c60d246ba4fdd83ce4d7a4a5c0df0cf6252a3cdc21700fe1ebc1ac9609267114ae070924f0a561fd2155c2ab0f353e6e10b807f262d3b1676287b128713b1662987ab18a9343e10d91f50305338621686489717180426349439286282a523cf9b131527f63c3950e82d300ec0b448f38df227f2423c5e5108e212442292750b7623cc333861f0db926fe5738ce08f231e445c547cd8e3a1a9c320453780661f321f1c9bf139d0be617c8ec4866f3f741f18f6082df291c3bb8503191a05bc29b426d866e09b24e1cc1d09da314a014cd0f13860c341ad82b3051a129c2558345235e00a2687c10f13860d6c18d82d305a20cc419984ab095a0a5415981090226552410580ad0f921dc4ae2856f1a1d40f628f95170a312ce659c910692ef147c7f24029805212b428e8b3923a234844bb48d79ec2412c20c903c805300a49528b308107020c46b8f189c471e147114e178446075c0a6814f01cd2c6e9ff8e168427084c1078b1a9e3b1dec78e499d8f6e06244ce8a0aa20f47448fb9046a08b441c8228523237d3c9e3608f27096d44160de9038940b062450240e781ce444a59ccb39152943d688290f4a4a317a499f95c6a3ef47dc88451af894e04327edcfdb260646ba308c611081d10465989417082147de29191c081e3003c2fb80f089c747dc5b6437f86422f9a056c0ad09c619741bf52498816102400995e6a46b102c20480132bb52ce659c8db4a45b193489845278a4e1b3a7e8c4db1fa148a62f59252a11f423c5b14075847a01d401552278ee24b84ac35225895a190290dd5392a4d485e2388770a3bb1d448ee4e599cb21b3a8eed41d08d6151a8cec499299545fe523850aa29f17ac2ef85e5234d1d2e8ee874aa2631794337927924713df61838f7c9767175c1808f8293bf3dc41578e4b2a85266e5d98a948a7317044ef40af826602bc29c899aa05345fc84a81bf2051343e0568d0e9e0f16d43204e7f8c4a39fa5d9cf07270a2eca783cbc7188e2fd40548c328e971d2c2ec4977a262)) (q (ReplayFast.packedGroup 6 0xeb42658999094e124c12783bd077e0a34158893702de0eb42668477222e06ac5b144cd83562d8c88b8531145906ae58d85490ca6445c0d58a70899708940e843ff8f624ed20b6c5f325a209dc186823b06d629dc0b686410be64b44acf84a7049e42fa1d0cf2100ee0c3425183a1051a0e021d0cb7b2b5217cc31e872109561c741768dd11e0e0a3415781f3111901de35581fd03f607e40f785f30c3a0c34189823b068a0e841b087210e2e1c7403b85090cb6173c3818a3508f21a1425384a3222e152451e842e874307f40fd81f903de17cc30e830d06260d14102863b25a2266432083ff282e129c2518493146a0dac88b8a7107420efc49b43a193c211e42a481ab8356310461f821b2ae61dec7a841ab9a12343467b86bd15c901de0fe81f90be6021c186831304760d141b0835d127e1c8438e8777074216d426585d912ca183c0fc823b0eee01dc25584990566266a03bc1fb03f201dc11d877703de176426687bb0b4e093c0d544cd83f607e403b81ef03fa28d411d84b30d0a11ac29e87710ea6093c4eb44cb83fa18740bf86bf0e92129c2518493222e3b2c51e84790a9210be60a84ed1a0e13b427843a183fa07ec0f785f304761e3c30495a90bb2124c36480af0a6611e2043d50301460adc04383a1011d021e2658313061a028c14682b712fa360402383ad077a021c03282c9011e0004174823b03624ac4a629503099a104c21d842f132e353a1d0c43b09960a4c18983a108d62c6c5b144cb86260c3405182b7077a023c0009503051a0adc4be8d81008e0eb44d0808700ca0b2411d84cb25625314266843b222d13364c68df10dfa538a265c4a312fa360414984cb0876133226ac4e51309133616791171bba28b2265c837244d11463b185e5131d10f626a85b3226110ce0de8037022e1adc1b88ee502950e86000830d05d20a4c14682cf1a9e48e443588e510de1fcc4028865108a00fc1ce901d29aa44821cec5eb022e1adc6d842cf89ce44f48c782cf22510b26023806b24810006164836101460d74219800106260c341749087219a3dec35b85df074210f4149828d200241d40178371073a1dbc865846f2171020e20c805f010510f62ff860121622c3483143a18626000418690870d6e0b241b080a31ef610cc86682e9214a0b2c8658a39214a43342ef908705260a3483a837108d642e494e925511d90b2e2ef843c85930a4c18982c900023dec800802f061a421c17482cb051a41d41b8839d08e2432a1cec76503863a143f783a0859700041899001051a0c4c1648433000228e48528f7b005e43342ef830d210e0ba41ce831f059611421cec5df214a00bc1ed836b210e41d41b88865240e4a7485c886f10aa0ed41ce81c308d6432a165c84505960a3483a443d8eca138448542c9aa060b22219cd690593000418990c6800710f4086400186260ba42f287630002000c16483d5099600ec4b984d5086619b447088df10da23941ed86dd08261c2426685f30c7e17ec65c860b0c1a12b4302808f28b6289a266c3130592132c01d8763086619b4470886d05d2000c26a897300021334a81846b1b7e13047bb44cd86260b24265803b05d2000c4b984cd000110ce18982c905d2000c265803b12e6000421984cd88d6430a219c4cd0c420b2418982e90ec6000c26584d5007625cc0008433085611ac3b88dbf1eee106c61744cd8c420b2418982e90ec6000c26584d509b600ec1ea800108961794a818a29164e0f6c326886510de219c90787e90fa20a3483590731ece133439646218d220c4c16482e90ec6000c26584d5007625cc1ea80010bca17cc2fd83db10d6239436e8709040a18ec305860d1332181688b90c30a5e33c22fdc4130c8218f439093110c1a42aa26ac5e50dc64bbc52244cb8592000c000829306260ba42358fff12e600d47a995031ff90b2618982c905260ba41868ff304f60a347f842c9800211a4189800105261d8c23581d90ee23aac5b7400386260c3435b8001000611a483c40038b660c4c2f28763061a0a4c35b8ff30cde238443686b520fe1abc000803b04b60f6c8419081082650c430284f5003e41ecb1582c880030a4c18987630bca0c3400180010b661abc35b86b50cde3fcc83e907920fe236c470809b00764844436845907b61484265908109ea540c83d82c9882e3da2000c293000600042a4847880030c4c18682e90002135483e400180020c4c18682e9051a41dc840827b20dd00061898293000617943b1864b0cde2384436830d000241e47b484c1210235a4842400185d217943b1864b0cde237c47286dd0e12238443683c9047209ec41485f9051a1d8c2f29069000223b495984132751000e14983130ec617941748003059209ec2fd864b051a3d9c7f8802f0cde23843f8800708e241c22fdc2e90626000c26ac27b051a41b2164c31300061adc11c80550526179418682e92c6e50dc14682c91ff242dc83690a70c9a512c1e385ff25e90b2635b82390ec617941e4864b04f620a495985ff20d5000e189830d05263fcc3b1847103b21dc482b9082800336f4832906d20d20f1435b82390ec617943258e69108e20a446d88df0bf617f490888e50dc61b7426d870f0c3e188426a80010006486422c82c907520dd445494e884f71d8c2f2864d199e236c903884504f54ace84290b720e6) (ReplayFast.packedGroup 6 0xa346bb837101420ebc1d8837f1afd013631580a1075e0ec41d68243009a02746bd82f7028e35fc18b832105fe31b4635838d2b8a31da026d435028e04dc30e80970142095424e824307620ebc71f8ebb104a1fc440e88451a7202841d983ad1a36136c6a6945f062e34dc1908c5f059a31b46399091009904de09b81479ad2052209bc09704860ec41d78e3f1d76209443685ef1cda025c050824307620ebc71f8137029255a420b814704aa01e424e862b0c3a0ecc1d6814b162e2cb40e085490b3e559426241c18f260ebc0fa81fd075a1da40eb815882970b1475292e52852527c6e24137848652cc04b85cf07620ebc71f8ebb104a1fc41d9814b051604da0a5c243063a024c0e04147812e090c1d783b32b8e209441087f124ea04dc0a3831d2966173c145814b03834e0c0d89200828f1e2c3c995c70ed620940a387f101264e0c0d88922828f571c4109275075e0ecc0a3414b87660ebc0498147851619149014137848618ac14a41178c1e36e204ad48f017e025414e40fd80024a5a05ec1372002070c865408781460ef44d0407788863b32014c3a90dda3be2005c4ad0c8200a2000c001006201dc27382e90016104c2f58d9910d62394434927508a101de005841300ee00c42f580011b3221ac472886f100a21944228087061a0ba421991571f5202f40e0847708ea455205ec4131b3221ac472886f100a21944228433241e139c01f8997246e04548a8914d017a455407e81172aea1c240a38e410a31051e27584f5288a452208bc6af0d9637c49548511174903f648586af1be213442b78ba6817b139c2098997022a1d9416580bd2bdd00c61d08030817b148435784d080630a4c05e8031000201dc176830d037a40dc80f80fd209d00c605e800b0626051c08b8763000206f42ef830d06260ba4757901904721adc235902f0792192c01888470c0217fc4dd900f205a0c7c5864147886e11c458d4117800204dc18984711fb902f60058001062602f425384a50946124c21b846908e21dc40ec91cf0ec62e7c5d88aaf175e03841ff8291237d03f62f2876308de410421a828d202902f60008087055201dc8a7800b061a0ba405e9019206e3d6481a846b20721d8c81986b7022e08e4209902f08560f24325902d108e017c2ff82f91376232c2dd881907ee0dd41b99275100221d423f847d0cce051ca22869502fa328a05ec001010e0aa4005841300ee0c3418982e90536469c4ca8edd1dc246948a18239022e11ac8c983c90136052c43b91a10856463402f87cf247e3aa43e587d708fe137c3f587ff109202f40a382f9137603f40bc837310261aca14dc001052201dc8a7808705521d8c929830d053611ac146912685370a6c89f42918c96026c90193991b4905b620d8c84826f07040de904c806308e4414400b810e000408683a1001600c409b81bd021a0e840058077229e0c340b6913f234a40d43b1829082db0004086800b00ee453c18682e908ea11ac81c9037203240bc3b182390d6e0f24325884713760c7c41486010bfe403c266902c806300dc018816d08ea3f0209bc30d0002021c03b810d0742002c8a7831305d204dc8d291a71f8a450c23a846b0472045c81c91930792026c0a5887711b223ec8d0859f073a10bc75482cf00ba017c18f911b231a13365178632885f49cc36894771f8a3c648c6439da3421adc71486dd23361c2428a84eb09ea51148c64137861a01dc08683a10016453c09b913f0ec60a6c148c46d232210d4148912a853740d441c828d225504de2358475061a04340058137203244ec04d864b1ab6030a09bc30d0002021c086800b05d211ac13d8117047211d4146813711aa3e5489392030792026c471814b900a1fcc0a3801100f602f2005c3a100020ba4273923910ca21bc4358845100a23940058475073a1dc403b8087061a454c8aa8fa508361d8c617400b800248e443588e510de201427383a1061a0ba4217829b0fc6002c810901d0ec63734a2d400b8002139c91c886f100a0ba401f814b00161fcc9c1429b800248e443588e510de2014432884509ce0c34174829b073a11de0de902085370ba4186800100ee0e84217846b247221ac47284e7007e11dc266901b203e1d8c32585ad05361c2434895d4899b06f40004477a47221ac472886f100a2194422843389ce0e72217d23910d249d443588e510de2014432884509ce0e74228915487431d9400084e50a921dc462242ed8382437a03bc6ab00ed0b3e35b92fe855300dc0b6407780ee18342f991fa80ef0a4c03b423b8ec63f9a03bc07702df10e4086416d806200fc7ac4137a43e406413d901280ef1aac03b849900ee0acc146824f02da1c74390835d06c20e841a285f30476129c38195a9133629bc0b7407782da1c841ae8361074201dc30e8313068a28f41768dd1051a11dc3188493026e44cc1548c9b045e16d4a6286530a92445c217413782da37441d0828d08ee104c18687210e1217cc0438001047604dc34586af086628b423582ce88670ba426684f11f3e3d642198f9489e300fc93844cd806249c46a7413782da37441d08361051a11dc318830d049e0bb438e87170e4217cc189823b0b6a42fc09b801b0046538c7c6447796f647d20d5c2bf051a0aba0b6c5f30c761904acf820504ee0e8403b861d00020c4c11d834502da))) (q (q (ReplayFast.packedGroup 6 0x261a17fc0310d7d0be6018896085db00c447c42cf806224da166c0310d810b2e0188796858f00c43c442c5806216d214dc0310afd09de01884b6841700c4105425d806228da125c45d0ee5081e01881c71742072c00240a1985230bc615824b04ba2aec10f80a117fe081c13b927e814330a412e8abb043e092c61787a30142504c61240a1985a30a446085810e6a30ac38580a105622ef2148d24b1c2609de4e689c905621fe45de425f858204e407f425d856e092e6088c29185a257458242078aae3092102c0312a3a1afa101c0310f020a2a0fec21726d907d630b8938831f00c4a4f80f71d2905f6179830920f23da420d908482ef36d4608416d841e4e92076c03102da063c094830f066605f451d871d02ee07d40f781f1077a0afc076809083eb00c40b6818f02520c3c199817d1476196438e81770e4256742478957038204b4187949f13ed063e018871d061e16d439e8747031d0706198832f26ce55220c7c031061e04a41998a1d0e7a20c4793416d80620c3c0948333031e05b419881c102ee07d4102827729e20dec1bc84b70416123c34741f580621a8c8ca887083830c3c89786a9077e08148d682be82db0c3c0b683bf06c9063e1de836c82fb00c435183d282ef00c413e82a50e7905b65978a1d0d4608120a5d56f0c4a3c720a4c01705b634aa0a3c40f0b9a00aa0a2c45d092104de1848763087903fe18d80010631038e0009336817f11d414a40a78be21834213863c81430eac8a5409d8c02482204ad2970529020621c95c2809f003c14780d502ed01365848aef028a2bf2018c0ff00623a4404e8bad07660eb448c4031809a0f540278031252d013e09b85ed01fe013c0a58d5d00663d3494a91d50bda208493a80ff009a19bc3b084711e85013e1d680a3026e01341d783b30c56013c69180951a5222dc41092750101025601c84411a6e39544109275009a0ebc1d9808188e2357c6ab81dd1de6351ca418d34809f18ac09b85ed009e01340198149028e1064a308081012a0bdc0508deb08d211c405340a1809a110423884691d3635ec74981dd1d1502560508601049a2074411881f11ca1f4431480bf012a0274026879303fa47f42e0847108d2151405392c103823c0c0ee8f22814f029c6b240bf809a028411a83cb0d6a554c37088c709ae198c2388f46812b02740268deb1dfa3cacb2485c12855020620c81490066028402e86010bda0d14185824b103a2094411881f23da1f9c3f888e50fa247e412f873f0c5205b4040817902fa070433d830b074602fc6e18095031e038c09f883f108607b4a1f8328838302740268d891b2a13d428b8495246905b634883b3075a09720a3c1370066028402e85ed07660eb4183824d0faa207c07c87d127622a9209bc0ff1c4a177c0508601009a08d471581371c3e1d842348e0f0792192c2638e1528be37ec35b8828809f01340278053075e07d40fe83ad08e21dc40e98b9481ff50cc25580ff013a01342f88dd9286503fe0a48147013a080c3cc860d01fd051e09b9433095a01342f8809d23fa11a400b89ef02fe134209bc4710099029e6f081dd1ba5027602684370291025e2f093c6809b013404b80a1026e02740b680a70082051a0b6c78b0f261dac1d78293051a35ec6d594551aed051e3158da71af636ac14a83070c021adc13a853f1b8104de0268097075e0ecc09b9483051a051c0b68f4d1c56357c20d956882db025c01d816d060e025c75d8d1d104249d42ed8f150836351a0b6ce251c1e34b420d864b0b1d051e04b8137051a01341d6814701460ebc02683b11c7e05b4163810b1c4905b605a878b0f261dac0e0804502d907061d781f503fa0eb40e8831d02b105b61d883af1c7e1d8c04b83b3075e520c01d816d1a3a2c9c3258e0e82db025c2098415075e0ecc0889261248e01ac1458e090c8a4d0a0a3c78b1c5655a4a3784132976052483b859f148504de05a804d012e17ac14a8137028e052c748944d1d6d052e1d680a2828f011c0a38e79058e480c3b188db245a481c6f3944b06963a5a0a3c03b07660eb40a3876302220afc348866d11c221b41ed8413082a363c733414782221934050860100760f1411a83af07620ecc1d682bf0d2219ac7808fd911b61abc2098415240e46646c781c0826f02d414a8097007601342f5878b0f261dac1e280a1046a04dc0a3814b1aba34d476d86010c9a48b459388291a5205246a186af0d6a50ac6a6414b80760ebc1d6814b1cf21d8c92981b11729052e01d80a104aa1e7410383ad02da1a440d541478bd61e2c3c9876b075e0eb47a68d5f1cf6106c04c8b95036205a209bc03b0bd61e2c3c9876b01420ebc1d680f90296017409b8f4d19d6106c6c18a010cf61384a5d814929ae167c361413780761cb46ef8e78809b025c05082550f261e74103878b07620eb409b8147009a0a340a486ab286a110c0d595a702fe03e43b5860d02960a6c1488e5d05531d8c527429b87620eb475b8efd082e4182148c5e70142017401d83c5075e0ec404c948f13ce358c3f58115082e481c0e0c2e728963a1a0a5c03b1a6a357c76d85e72735013602681471bfe0ec41d683470296051c050825503820a442218148852305fca5941c1895a127431b808e829701340a3944d1bfd04de026862b07620eb4053809d1af604dc0008362826f) (ReplayFast.packedGroup 6 0x5894273811508d6078412d41158b0e11ac08a41e98b0e161499041e189ce00441ec81f70b3e07a4a3484f503c107a62c385830b0233fc2b78cfc83c3167c23583f3092206240f081e903d616046778b510d06126457643f38b3e147c0f081e903d61604084848f05fe1edc6778b510d062bb20fbc07700c601642f280111da61aa401d96251e4a07dca818d5883ef07dc01d962f07b63c4443280af241e1a3c77a43d98ec601620fbc41708363bd47a286ab091501de0318059002204340fb86d908e2161c7109221103a484422b807683ef01642f280630b0e11c42348e6b1e21018e02c85e50b0e1d8427084d709ca018c0048ec908d204567358f0480c713843b085e50b0e3b342348e6b1e15002602c87610a92179400880b50b0e0024031811508d2096a08ac58708d259242e0942b1cd63b9a031cebd015e11e2004c7610bca161c2c18581022a372c0048e050386158c457920f2422018c22b8ec280c704ac03195031a7d018e02f85870b0a48fc1fd8ed90c0e38f45bd86a10d4e0ffa004c76100721dfc2c381e103d616140318ed91ad23a8418092212686207441085af0b66483c93a8c7107e60fec336800900be251c0fb4063807217942c280631c7a0f64a2294f51a7d0f6601c8877058f209c915411588d2161c08a825b9cd6375208ac10d0b0e337c08a8e6b1c2104562c380391cd63c5c0318e4529ea352427788ce80b300442c385830b0a04547708f3f04b611c47a484d709ca3cb46f6964908d2337c2e08f1b1e9e50ac04d84551dfe21fc2ff887307f6511402c91e91ac1096e79f81151dc200441638eff08d23c6c12d809b0b0e160c1ec84551bda220c029889723fa130c2e09632858f0fd47a781151dc211c47a482c70b0e160c2c2858101360f6422a8ded110621fc44b88b310e6130c2b094451e5a06c4b278d6087b3026c2c3858307b10fd679f81151dc2161c2c1921d1bda11c47a484691e36026c1ecd61f0d8d0b1e2348f1a84b711c47a441159e7e17ac00881151dfe096c79684f5015e3c6c36084e128d23d22057c4f5090e102c51880af0b4a001212dc5eb09b61b042618f1b112e11ac435825b1e91045601d85eb022a3cb426d8df70985045608a84171ac204442f5801107b23d242cf83f509ce37b4b2793df008a381c0e682c687eb160c2c086c11a0614bc78d43d98b06160412d84e110d622cc2b081b1037e593c6f64115807617ac00885870b0616142c0962f26163c6c79681151e92096c270886510d6483c459868f07ea15846b08059037e04449ef8dec822b160c2c0859f0a5e33b2008c011022a3b8479f844308ee3d3a08ac4371e7d00462098011084610e421b843b0bca16147778f391aa6193ca388eb110ee209c46780fd1c3501de2348f108023004403b8011085a110c777841300761a8c432920f0022111c221868f1aa500462f284130b0e16140088ed900760f64351962f1df621944348f17241e49d41f985af049213da008c477002234fc2228ecc8023045400888cf1c090456209881d241e51c437e8ebc802300bc2f284130b0e161437e8ebd078e51c42ff864f00be21dc750883b051a0004731944b046e193404c8c751d060fdc008836f0d5e045417246fd88563b321d7c3af257911de1ec84130bd658bc01d84771e363bfc35f84e108d63d2223bc5eb2c5e00ec351886510d6483c45994711dce11acb168ef487b3104c2f5962f085611dc1ec44f788d63d1223bd64108d63c2a1ecc5eb2c5e00ec1ec886b1e7e3c2c459962708d63cca17fc2ff08ee4b0427b853104ed1b8e0888d248dc33b9c347964f1a911b1e2c185812c411b06b1192571cd91afe20a83d9251a51c2359c82711691aa627084e71bc51a8e2f383da8d1f161c2c2805f082e0fd2031c5ff0b0e161403191d5087e0fea342c0ff063a0d742c7468380fe07f49b281808ce30d1c08f898a8cdf0a1414a46218ae21882335c79f0761199e7d595691efd196e6668c8b18fe0e3465341d1851e37bc0e8463f8c7e102417c81a11979194e1c88c028c8b20d415f463f800a102a31dc07f042e22f445f880923c6061c315c1e703f9188629385168c2f2d24b2d8ba28c230acc5e0460990be181646088aa8bf7099478445ef8d8e082a2f0ccbf1691176e2f4933f23a916ee888900d20ba443c44091148b6b322c5698ca5163a1a0c63745ada51e3dcc7bb44d589aa261426b90ba8b53125420645a7983e4e1462a403180624712005c0310015021e01880868b1f00c4689422b806208aa2c5c0311d2915fe0188ae08a7b00c42c5448b8062122a29dc031103514ce0188e1689e300c44ce44cd806218421bec03106f9039e01880e6898f00c4783412d806204b2262c031195502ae01880aa896f00c4753447f80623f5a23ec03115c511de01890b4888300c45a6443d8062332221ac0310a7510ce01890e0885f00c487e44278062444a207c03122490ffe018904287a700c439e43cb80623e32030c03100c10f260188706876700c453243b180622b421d7c0311d9d0eb60188eea835f00c40d743a3806228d21d0c03119c50e7601885a886ff00c432d43798062281a1bac03114c10dce0188a2a86cb00c450d434b8062297a199c031138d00160188004865300c44d042eb80620baa190c0310ce10c6e0188992862700c44c6430d8062)) (q (ReplayFast.packedGroup 6 0x1a2035c4f90a2d01a625682b32435013e00e8bce809b04f4026404388ea01ac3b886fb05260ae435286ab01ae11cc02187bf001e17dc392835d009e39f40ac404f80d61bec14982b9051e1a9435580d7094a12a4236847508e6010c034804e80d70ad414982b9051e1aac06580d501ae1294254846d08e6010c3df84ad001e17dc78f87250e4608bc28b88f3086a48144e7806a80d31efc13b8069095a0d74134822f0ee201b49768b2b077101b60078a75003606ba027c4ad092e0ad403680cb01aa035c25484750f7e003c01580a5057209ac19a832f045e013c17687711b41029615a827280db01b405240af8d561ab4254857280d703fc8798362808711d424b846d094a010c057801f00d632dc035804309861c64390847308ea125c23684a5015e007c31981a7080e13d416687bf001e2cc43528293061a17dc2c642cd88ea11cc1db87bf0d4a278c14990bc834f130c2548d1e80d7010c26187190e4211cc23a849708da12a425280af003e003c28b8407034e01ac16141a7800217dc3df835d01fe069c35282cc834f003c33f8baa815f1efc24786490e461efc20683730816003c27a80af051e03543b880cb034e00ac0d28cbc815f10343df8373081618cc00782b901aa032c1b18771015e2cc2021c4a5092e18cc23984ad00861272261c4a5092e130a266c6a504ed130e3558a92893f128424e448f8f1a1be4266403d807a123a17ac2f50fd651aa247c8b7104a200c40e8893061620f4b348555246d122e02580d72ac511de7af8fd31f0e3f9c0ee8fe288ab17ac7b14453a0aa114c5ae838f17f9114e1ca8b9a800b044422481130212127c0028c6504150f2627d83c888a343a48bc917d204a07748b6443f95f22bd41aa8af087ff189c13743fba3ca57f2122c297048a1a2a004c009255d00a6004802887ef002484e43f580121a4a1f9c00926a10f7e004921487b3002473b43d7801221e216dc009284109c600493a084b7002440b41ed801207b20fbc0090fbd07ae004881483d3002446841e18012233208ac33304e1041e6aa8a2d09c2430a057c4f5080e069c01582db1979022e1be8ed480d701cc00f804b038e072c03040638f721d7a01fc48708f10026004803f00c601ac2388da280d70024031806b1ace36b401f84e52c7a11a46c8406b80c600240358d971b5a00fc2388d8d1b4501ae01f800900c636b42c18581011635b40358d2508e211a46d18d910ec2114c441964f116606c42b1408b80c600fc004810d086e3672035c00900c600fc6d6803308d211c46c88da30c961d842ed406388e600fe004803f00c6361477082931c0a01ac40e927c80d7484423684531d85018e035803f00c6002427084db2c823d246d18f250526388493e881d241e484434784531dea02bc788406b80c601ac01f803503d611b40458f49022a3c42045c5eb07be21ac45985830b021d942af406b80c600246c28ee101163b4a01fc063001200fc6c28ee11da601ac045d63d08da3b0a035c03f1a7e018c76980091b0a07dc27284d71d9a372c0358ec8807f07dc031808b007e138426d86a92c823564792806ba952593c0338065136500fe0458063007e3d241498e21008204541ec403f80d600fc0f08d612a063cfa035c08b03ee041c0f4825b008201aa12dc1e10d7e37b46b08f3f1b763bfa0f4cf4f04b601040f0410783ee022c083806b852638b470d8db31a5e589ca548643115e01ac6f9920f03d2382a083c04103c237b46b08f3f2956111c931810700d6395c1748eff1d7610fc0f4425b8526389a045c5eb03ee018c0048dad1b4634942708d8d2c4e07ac45788b3007e0104907886b1ada0f5c209808b1ae607a46c541f783ee043c00486e283ef018c00481f70012096c1f984e1021e368a1f9c03503d604540f083d988da3c420f0c5eb03c1096e004810f1b5907de0878d84815f10ac05741eb8bd600246d68da303c34974b13411588a6495c47b4063801211d42358dad1b22192c229921100b3236c9014011916e0c2c4ff400980b217940318009007658941ef86c110d622ccb1380111e0a11ac792401180c6002401d80590bca0f7c432920f0d8200442c185850b02078408a846b1baa3c2c2cf8d031a0215c427a86e0822b00ec2f283df10d622ccb13886f104e219490786c11e22226c08a8f3283c30164031813700110456057846b1dea388434781e91ab216c4727407790d249d443588e506121142004c06300b2004403b811508d211c40048139021a07aa004c077022a11c42348f1103c2002478541eb9c223c446ea96270d6622da0f0c11500ee018c02c81e11e0a130c44a88b12c4e11c478841e188d2045603b8ec300c601642c381151da61d84b1388b311be3bcc73181e124ca0c5422e8cf883c3593422e9644822b07ac03bc06300b2161c22b88831166589c00880771da6161c2c181150ad2125467941158b061604681856f0ec6342a03bc4710b0e115c44188b32c4e225c2618f2500ee043471040778b0e115c44388270fe600e445b922128d6378c17481b123cd018e02c80110b0e018c03b81152c823b4c08684691c420784788411580ee045402c41eb88d63b0a0f0c457110e209c2f29630822b17942c3846b1e161d8c735407780b217942c3807707b207dc08a846b1cd63b0a08ac3d903ee01642f285870076) (q (ReplayFast.packedGroup 6 0x14c2bf44f78ff24ba2277c27505290c2e1858ad689d32be41a98b96867b196432e82c484cf16f42e38267067902960528bfc89bf09f414a43038606396c7c0802f200d13660888d8085b3214416c92051c45069e04882230b15034637d82d11cc254bc1598117254102a6253906117da12b496488fd068a12ac5738af7275622e44448dd707d602a437c81d5095612b496480d1022203e40d3441590c6105c27441a78f2241845738af7275622e44448dd707d22efc1a382e922b255cc20a8419034e15f4238846b149a3f1c2918f83051a3ef20d3cfc1021a11a40d38f88815302a45f8834d182d130e37d893a89831474003449f840a1342165d48d0595127636588c688b718eca0744578b9217041378a7688a330a44ad8c2e887b29a4486413d888a011409e926088770c4497144298c1a10f212dc25b10820a72211c2b1272d0dce1b28518861b2bac5a7855116a10c160f8820123b215fa178d16101210b7606f81630d0509c628f8006811f024459b804080871fe4afe40258f0a1e343ca93f10619004613282dc800f001c7d98111004a00440038fb3011e104c02184291e5d023e003808f1f65010e00884512a9a3cba012c007134e3eca008c0071f66269c8be80071f660b24149902500224574aa680428023001c7d980250876592400840438bce00ec3518d9f051a448a003c271000e45ec17895ed00f2010c13882931e5d0bc61388293082645f414791230c9a0dcc8ae90e9006609c47608b2705d20bc41828767226e0104a91917886e7001c8bd807908ad09c6003917b00f2115c138807900863cba138d17d204a00bc003917b00f20a34021845722460dcc8ae4007800e4574138841308463cba003c61d00f211cc003427180f2010c1388423021a4572211d17d0bba00d4260886905260a3481287ed224509c630e807922fa3cbc8bd8fb31d5a43a401988cf103a483c22d842322ce0f1c02f93030a6e48fca2280e1042e059400380b5051e09c449a912288a311c4234847308a1116e0128a8908e211a422840079f6645ec81285df005e11c4234917922da45f43b0922311c21fc400344578086009435584390c8218f4238860b22f245f4a3f872728361d843b487c319de4e146694043893a45f422d869122f6177c22b8fb308d245b40219025005e4a0447087f128d611c40e1917888b745f48bd85df0e52115c22d8043204a11a48b6841308e245e43b08e6b08f612cc1bb90ae893b115c22d8043204a104c012847108d245e48b6917d0d56190431e86f7283617943b084b308f639aa22bc4131f66457420b8457093e459a021c4131f66009424e915d0836115c8bd80430d01127620980251511116e22d80d12049116e07c8fb3005e11c4234917d22f245b4090864b0fe6238c1244457804a105c20d9167172245ea125c24b096510f6218929e881b42a47bf440788d211221f3c50f13050c2e10f8cb31932318c592918301be47940fe42f5992e2b546308cb1195e2c8c06f91f3250e07f216fd54901590b1e65e82ce857b1ebc3d48d18846b12b405341338266536a0dfc2df0d8a0b8a045c2e9011646ca0dbc3bf0f9105be70c84b28217000496b40a9960e2c1457d8b0b01522bfa01ec5070a0605cc67040118876004401e8473021a401201ec47108e6042c0208011204e408c26c803c82170104008843b02222b0c08588b710462394239902709ca1d844c890172a7a133c97c82bc821711cc815401188760444561943700f2010423880110bda11a4085918122e206fc739410b80820c2c01b88b7104a1fc408589f928d613948b7410b808222dc4109275103a484418585ed006e02d40df81b720523ad488a916f0c02192c291853f08ae4a0492886b1249e1a541fa87f4802311c421d8011021a43ba008c43b021a11a4008843b016a044402090eb13b24394272876101360f9c2e0919909a21484b0c961d0ac90046085843b02222b0ca1b847108d20434020816f22ea1394008416f808200dc05a81190d6a137c0b7830b08b616ec0df90290c0214fc8b7416fa1d643b486790e5046a2e2a008c0b510a60044873410b808245dc26f8037016a11c4234902b22e245dc8c08119037e0bd2020c041021611c4844410ba12e010408584751fe9042e020810b08d64232085c16f0c96414c8d9810a82df00ec1638f6b134e05bc84a42c780760f5403c840d058e42542f986ab0c7a18348458417080d0b1e01d816f893a101a020c0411fea05bc844803b212e179c163416fa12e05bc84a85dd00823fd421e8f6b005e0b1e0208ff521260b1c7b8876724a60a34833416f82de0b1e84982c72112414c22ac4e128dd0b1e0208ff520a6424c84b81dd08d24232020c47321120a4c82980412126425c22a82c710dd127620d84151ed60b24845448fa9ee29f221ed09708e2424c234908d087607740869052881b104c8448d87080f0a4c14690971fea419c1b9c5e724610cd6306892e828b1834167814519790c0e01d803500823d5217dc30305f63e5a181cf7f06063d92144c5cf03f20804498858f05120e1a192ca0f001e324a176c165042e01fc29542cd92820c82139c61d0222175a135c7af064909a65e984ed17bd06be2da8c94834f3f547f585231ec104f603280670879032e52d84b2814b2c041a68be680db54cc4b640698932) (ReplayFast.packedGroup 6 0x1c7c0db44e59b5228a427384e51e6e29e451440978c02025a2dacaa7158a156c5654579877a08ba29cc0d7012112deb2481d888533ca425b85392ac10b865598bdb15fa2d5c5f291970af22f7a108c2110b722a020d7d5c514161dc43a3857528fe05fc1588475019611c419a84290b6a17cc14a82a1069e2a0c17084b7012214ac32381ae8b3309f47254597984a2afc03f8b0886530ca47d08fa68653105c20d914683f707ec0f9832888db11b4248452f97aa45ac61243f3807a02aa0b5c2b9001105960b183f28013002462081650db22f820b2c16516d600242ed816b183a0e34605852f09f60afa297c00902d6307462092c90a5e1df4629452f801205ac60e838d181605948b48b6a862b1b440c2416b988205945b59605030a1b4400441658012176c5638b11042e31041cc8393183a302c18a82b10ad6314c5e48bf719b6037c45f88c507b2478c0d985de8013002460e8c5b2b8a2dac0b2839517c105960048c1d18b657145b58c410bb60594629838b02d6302c1a2853f259105960048c5b2b8a4dccabf40099622310462d95c516d604fc2ed8ac7042e0c5462985590bda07bc2fd852f030a3b142cc85eb117a20240b68bf7278a302c1d3819105622f2406f917302ca312438281b90d761b3c00492a50ce62ea474f452fab8a2dac620831518a615642ed8ac71622085c1b0869f1856165c8f2852e8bf7316cae28b6b17c20e3c60587471416316cae28091162231045b5813f030a2cfc2f580408bdb316cae28b6b18820c5462985590f7a2c4409f923d068a17ac0c2835f11162fda2f5c34518b657145b58c41062a314c2ac8b11027e343c0b18bf706b61b5c5f045df8bb62b1c158943b17910c5618a931917c20ddc1cd8c5a862b176c56382b11792037c1d58835068a06142ef8be12cae2fdc588816318821b444518c5b062a313a2efc2e906ee180c5f045db8bb60adc60e45db8bb64e141da959b0bd6164462984a70a2e126461a88ab117249341da82b31792177c759938504aa4be496445eb876a44141a292c90df651cc62d83b5000e0d4c964838d17c2034460545df89560d149c28c528bb712ac62945d58dea1b222e6c013003a099449d45bb8cf21ec49ee45b589ea58a4a1445b18986280a2d7c7c322590b8679a82e088170ba464e44098812102c2e496288b4f082415f458f82524faa0b6c35102d90b2e165849e8b1b0d5c0c245878f362c3a2c2c3bf0145160e48093c90539160643181e712b115e610a87a7260222f44048e8902ca01fc0de818089df210427792828ae723f41b5800681db03b48e5456595d23efa2b1c28d0639158617380fe8abf0f1c54e427b85e609ea2aec74f13f500c60fc80308a671e0c299419d83f206720f1c2fd153d04be09781e284cf173413342bd8f660af2027c013009d0526011814881031a8404044318b8217520aac00102a90bfe76b81890ee20bfc28c850b08621dac2fb89668aab003c50244c58586131219bc3c70f9d095e12b8dce8093012419b4551835a47721fac69507e914ee10f8cd48a6f0c0467d45338f1e14ea0cec19f033914ae1a28a468023000400845018a663ba2271c00f0e9512de17491f084bb12dc12e41e38a022964af9419b962a2b2c61c82ed189506160318c5503360ae462c82b705622b245e584a3185a037c58981e318ba066c0318c550d221e940c28f9a83c7018c1bb8c548337018c62a819b0af22db460f838b26e630320cdc06318aa14ac8b48e6e80c7018c0cd8c5d16da36dc031819b18ba2db429b81e31796018c2c8819b0aba27b44f482b7159213dc15c8c5883c7066c03182b10a55066e0318b6d0b22078c2aa8c1f033638e413e84e309da0e545f195ad11f9066e2aa819b0aa20afa2aac5511592078c3a3819b18b227b44f482b117961fe497485492515154615b8c1f0336018c5b682150b22078c2a8860911b9154615b8345131623f429fced72559078e0318b6d181a078c0318b6d042a310c2ac8c0d0336316429f8ac925d222fc47591e311724934462859103223b1458982b11796037c35c8e81284625640fe83d90bba027229fcc0d00c62db415b81e38716307a0cdc06316da0ae460f838b0d3630320b5c7b525b62314430859102d504760ba85fa80c727b44f495c518ba018c62c81e3056e0ac45648bcb043e0eac06f867b256231442a694151a962564a4d93d711721fe401785dd249a229c60692831d02066ca7480990fda01740fb811d0fa5078eae28c5d183e078c1cb8be283c7018c0f182bf183e571462e8c430aae13b473784fb11f9078e60f95c50b2227ac11185a7068a262c47e83f1168e0684730954b06662e82031c2b9183e571462e85911886155c03141c5917a22ec40488110306078c0e2406380c631741da8c55072e0e647378be316da14fc0a784ed068a23f4168954b1c62544229fc3b509da0d1447e82d11f920a344c4406398aa1ed41d284ad1592087c0318c51260213b445f88c523c6125c61b80e1249e57145b6819303d605ec58940638ade018a29bc399183d14ae62e8c1f07322db20c2c52b00fe189441a85370fee20241a2852b00fe575473a818517f2050c1ad8e4c8a6f085c9278495186d14be0fe80df05622f22295cb11162618945824503ac2e2f5225dc7a7281d0fbe25d83ee89f70684168891089f3))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4c64341d18c4a0612005c00b06d9065e38f836327d63a3a0b3c07f04c105160a9920523a6146209bc64b0bfe0f1c2ee88c700be0f1c90887cb097e065cb0c4135895a002208fcab91eea3042085c4e7026d03b699993db25d1025658a839715f9000e39486350c621e1c88b8003012a076a001c007000625bc36787c3068d000e003872901da000c1a340ed820e445c394863128fe1e1c48d86fb14aa047c77689df03e20c4c23a9290812b041c88b8b2102ea298c2478a150ab9012e5ec8b0906a63052022c0450586490200fc2b1057203b43e1923d03e202541a7860f04de007c952811f000607cc1068daf106a012c30e817f133e2dec009831d23660b94259810b061655cc339895f08da0b82085ccaf23160bd204ac0ed0572000c41a8daf09661c0c98887c3247a07cc0f881ef0096003c30e810b028a0c7418c8f310be6569c127933d02ce255409a8094828b187402580ed1b5e000c15c8835021612cc38187c3247a07cc00781d10be6569cad48167066a094c24894cd08d605120e8c04b01da36bc15c91b309d1042e15c88350ac60a348d9843e800703b400187c3247a07bc520804b03c603fc34f8cb51e81000e0e880ed0c6e36bc0258003021651744258511099d074607686350c621f0c91e81ef1b5e012c001800f14e60e1c0e8828529ed074631b810b88860b3a076c2b701da124c0e882dd052a042c00b80ed0096000c1af872106c20ac431b82e70a92187410282e323120cf2097c2f3025d0cf6559800917ae1af42518bde85bb000c025872101da18dc23a82e6840b1f0c10282ce83a3000c0768637001e0cf44b2804b0e420ac44a1836106be0ef417381d105b90b9e083821085bb084488b94a103b6595426480aa859f445c10840ed856e0d841af87210096000c07681db222e0ae410840ed856e4c441b087210096000c38483b5057203b41088a212312140c7d185e50ec61adc36e88fb10aa0e7c1b88f98825f0c2483c40ed80961c8400182b705720844083911705620ef43e180ed096615a416540ed856e0d84025828d1daa4c44001872105720844083911705622f541de870303a203b4101812f009a42aa076d655197612542be404b80060b3c025872106be0d844d38091136e035c07686ab056e084416e870302fe0ac414a828b2caa4b042b28f130a050b76025836101220d7c07680d7136e0b3c1588295067a0a2c6f78a4080970b3c3e18cb5247a02440f783170252012c22186310c6a212c3c385b70635012e1678cb501220c5c0948daf0d56084441a80030f8605fc025884b0f0e25bc03882e70dca10bc2a8857c80970b7419086ab02fe32d416780912b2e012c18b81290f8648f40f882c305624d2c1a782e705c30dec14a42dd906a145c38a86ab1b5e12cc65a82cf01220c5c3e1923d03e2083416181390c3a19cc3468de92b22142c1a78d7d0012166cab98bc7158a30a416e8bf4828b1dc40a242cf8be6244c355828d0f8648f40f88cb51b5e20d40288003001e4814108809528fe1e1c0b38cd102df11ac330409588860cd428b870322fd020618984d480070adca1b809508e2020407e929700aa0ae414680a70632000c158884b28fe484c2b6945d02dd020615c808082df13541084081814e11c404a87c3056e17c421c847308d2020431e829503b20b3c3b882e1106a05bc91e42e18e061c841b08d33096612441008b3d2be24cec1bd8ed505c22f5204ac4710c060d8429c80948c0748743e185f1001e0ae436f8166812b0d8404a833d05620ef48b180908bf7197c2e1443f887e0022274c0090c3a20d421fcbb515661ae45ef435796ee10fc1ab84e88bdb2efcab945eb95f61ae45504143aa6204fc0a18b7e8b4f2bdc0048bbf0f22526c57380211835168610b93b2825700041b640bf8cf21eac34e4071a3ee3344095810680271dc42f980bf0b4217cc03895c52696004cacb45a180e2169c3b885a10be616fc35580bf269654ec39c40719dae06242d085f30b8216fc03885eb26960074355828b0e7102fe15080be8bd717cc150829508ff11d43b840718c1e57141588ba92696484c23f801f00e20ef49e945a785620d6c90945a18e8e282c34d86410ee232ec2f98475094e169a0d7c2b3035d15362d08578813b027448042118bda17ec1b0860300121f0c58485e10a9a2afc10882b11781084610880df2bfa1ae445f861d23c625a42f54603957e153400482b117822d8c06f83ab0f622c244ea89d3187657f474c81910ff2300a2fdc5e1187e15345b18abf001217ec1588bc117b20e3c60189d513a637242a484f68bf74364622454d957e00242f6960505622f045ec854d2b8a31122a6c9d313aa4ac461e854d09ee194a2f6cc3f0bc31784b0284a30b2e2afc1588bc1045a2c2410b80df020a2f0400487f5249a4a0c13a857701ae53148b08051052917ae2cb81048bc34c641bb90dc890752848dd4261843e48bc6ba8a22845701a40848611182a1aac30e826116822d2c5a1892901ca23bc460888f11564cb45a4822b1689098661286ab0012305410c86110c3a24a433d88ef11ce0084ab9888f249a0d141a68c3101ca120c242932d27163acc1f48261105e2214a3684ab0a4217842938d0084571f0437c850f007a08ac13b45df843655ca2edc7750ef21a722dcc30f07a5102627a8408836f) (ReplayFast.packedGroup 6 0x12ac07c8083084e2a5450f8b2b142201cc05d8093028d020e0668223011500f603680cd04460acc005808b022201b404684a701065714005914f0272003c066805502120adc11184ab084e07240538283174224cc0398b2b0079029e2a4828d056e0acc053834b06720c5a053c15d05d2002c2558111095a03e400486c31f8622442ca821b117a12644048df922b20604595911d2aed0236253806d010657140058111229e0a3409c800f019a042415b8223056606c425584ad01f206e4045842708fa057414186c31f862244a0f9061143e4bc4508408ba30e4612041c111001e002c06680550212088c27982b300321e7c073918480db129c09c800f0222002c066805502120adc11184f3056612ac04095c500da147c00c85170a021e7c073894501060c44521927b0f42023400584ab095a00244df8dc71f86022c9ed922e811b067c00788f3150a525c099408b87d2101427a8479177e456c225848117d9020e15b84ad0e710206000829480db0adc15984ad0e720adc25580010e52001c6888d1500c61b44886406b895a00245df806c80ab093c54d4049894e0adc01084ab172a0acc0248edf0a2d01262558499095a002405480891996583444890a2807b418454a40218042295c01e897f0312002c25681130566283c007800125da1c641b2839d0e721d0c3a3820309fa02aa010c7b70e42044c08484430956008428b403d807a062411e84ad0c1e004c29e403d807a144452b8a0f0226043c0c4800106ca1d0c3a382b301560a5201ec11314ae1edc2558517056610d2010c1891dae09dc3a387452b8a008497c96430a4d0086541840f049e15fc18c40198932053c2558517126205d40fc81390226043c00c81d72b8a15242358c8d05060d140ae82b7095612b44e189bf011a3f0a00cc4ab029e145c28f811302120a6c0878111003201a4190871b004205d41828a8308d62a346464021829e12b418895a7051a571448f89af058d00662558517029e043c00c830508d60a3464640198956147c28b817503f2282400c81130696045415085c927e23cd200cc4ab0a3e28240108a432486075428b817509fa053c0ae81390226043c15b800b095a186c00489bf060a0c5c2a482890bee176416c82b3177e535c7e182a92915002e25584a7093211cc23880190016014cb24851f0bea145c084811309f2033cae28305034e17142e085bf095a082c0d1819f02661d4c47986331bfa3cd4159953906c900860349560801746bc15982b700420ba400c84730212044c01e800b06c61c7c76a82950382022a01ed1b3004100ce30a81751cb2082a010c02108e611c415981130212076415b823f02223fbc00c80bd08d2126425384ab095a03e43b891e1181e2e542b180ff27f622b41418345248a5704096899b06f201ac49884eb0f22169c46b804918f61b6c29191aa804311cc14a40198932129c02a82b7003201a466f8235244a0b1438b8021007a391c1b18a2501fd00862538055056e12ac00c81f315ee1f34af5801719be01a430e834508e212b41d984d50c22002433d80212ae6335a00cc4a700aa0adc04083630032014c0058709021a029c4ed8033065e020a075d233152205d42f740818032014c23984a7021a015423881d901fe002c1ae8ddb0ed2005c00a8469052a0acc0988e010a8a379409084d109a9002e25382b7001500660408205094e47f402a810d017a11c42398469093212ac07c8ddb0ed2006417480eb0df253fca538791208903ae08884a7093211a4238805523fa08146ed801905d2170408680bd08e603e491a8a5d1dc6441c82284d71fb500662e085bd056e0d8c37d820d14ba1354a4f8019034e03ac137420da4662a4472894fe81030154253810d056e0d142398469095612b407c808106d9081602a82b7068a12ac7514121856e0222041c055056e0d8c18f80bd2af211c42398469022203e423b802f0106440c88490d30c024f9441787f10241020eae38593103a470488c911e806702f4abc84a700aa0adc238847308d2126408880f91ebe402c82380330106094c31990110c020d8c18f93e523da497a053c055056e0d142558e7081030ba459c4055800e11c404082b704c2014ca6282b3093212b402a80a7015108062f6800880ab020415b847102221dc425584a720c20acc05e847308d21264256805500a6531423b82530832169a040c47108d2126425384ad254e08146d7820d0be2499c31c81f903e20804a3f854504c2014c040822a84c3083425395ea84a740ec8d491b503ba43ea106c729040b0adc25384ad0c82129c2398469095a03e4acd95b11316074417491af220d02f605e820d08e611a425384ab01f2043428f910b23a2470c82485e30b2502f61028345017a083439440bd84a608141a2820d0956129c28b8a0907ca17d42e0847108d212640848113017a0a6c27c81572692033c268925b1e69094e2539649017b11c423981d9056e126425584ad15ee3a74238847301790836253861d040a0d1425584ad00120adc9338699041a23bc97c88c115ce1ec491788ab1605083625680090d3223bc46088e910f6126425383d509563cf44558c291866311c1f5841c840b0adc2568009093212ac10682051e7a4cacab5867910be1814619420d961e5834581420584323cf20f9c5f1094e11c423984b683b7)) (q (ReplayFast.packedGroup 6 0xeba066cd2715dd00c601880ad041502f605a80fb03a6062c0f640bb8756096a054c0b509dd029e4db818e814b201ca9a841b1e6d023628c8006802b008c00a827f1395022e0af81610fb5020e00182be806700cc045905f0572028cac2869120a2453c04186010c52234c8f691f9063e0d8a045cd69222d020e15c870906d900ce15c947b014656141a283b70066018e1799667025d00ce256854904d212bc2814021aa06561200cc3bf077a0972005cb791f7d001635592448007000c25584a70a3e00642538021095600cc58f8003000a020c08480190122002c087891f00c60a548ce8479084e13f415b803306c6044c2538499011604442eb8a6d0e361d8c21480a681070adc00c80050212044c2538499011600842558083168e12f49c2872a81070adc00c803306c600140848113094e126404580828067000c0028019056e042408984a70932043c010800b095612b40ba8033041606dc04680a502b206b40d48df52a0902960108003095a12ac00c81130212001424c84a7006606dc159810f168e077c9fc83a1093e2e3a046c20b136e0a6c04884270346065a045c34500660d1a002c4a70452000e15982b70032000c04580a506da0d8c6ed86fb011a02ec0fc817506620e140548921000a171c93540bb822604241a180bb28ca1e7c0a8408d8152044c08482b3014a00c415b80192c860444005808b16561124001810f004224841dc879f084e4612002c2b7003202941b1808b011a044c00584ab022200141ba8b2b152902ee15981130212043c00c820b0686279449094f10b9e080a054c0190212018c00140a580320adc04580a4811b0d14394898a81170acc15b8019095a129c320808b011a0d141a3852b0df6045a046c08b00320acc15b808d12f60d8c00340a7804200645f2408d811612b425386410e120444087800b0032000c971830305660adc255800706c61c5c5cc81db228a47bc8dc86b705ee1d8c638408b895a129c0bf801900064b8c0898109021e3e441d889e504160cc400381130032000c971810f095a129c0bf8109076227947c8820b02ea0eb400592290c3a0adc25581111a7626948f78a490602126415982b7003212b407c820104264bc2001c08b0566044c08482b70032002c256808d014e001c052898b068e000c0dc817f0745029e04581130212043c01082b700320d8c253849901d60c4c2679290814b1ca4047c98b000d0236089810f00420adc00c865b25e60362045c021056e0064005911701162d1c32d408b856e002c88b80190042036201ec03d09da2cda041c4ab00924e14047406ba07a141a010c06b056e00641a38ed700d60d1400c84ab00421edc50681d50e4e250c28b849904f100860358019004101ce88b872120a101aeae280190ee2152403582b709da023c1b6806d941a114a035c0190956571402482b709560064ae2836d141a2e32031c051034d01260488041007b050c30b4021856e262a00cc03d021e006408981090566000414a8ed70ee2062425684a70042190438184c7248a0d743a3853309320fca010c4a7007a043c00c82b700923b5c000834500c60084648406385d212ac25680f90a3e2ce2024c01908d61dc201ec4a7007a0064acc800b022212b43208049000e23f4ad88b2b09321852024c4ab0a3e00f600c80210dc9006601e81350f62006400584ab0222018c15b8af700d62d74036804905662d54253849916be2d84595867d270a590c5b2834525f202a2036c01900d600f409a861d05662bbc7fd8b5480d701ac30e806c80d70adc00c8b9500c6006402482b700d6308401e9385068a0344527406d856e01ac00c84ab15ee04d401e82b307762f32035c399094e00f415b8b031822492c45c8889117a2264462855b003212ac57b8499182601ac5f483a902c60acc5dd8ec72b6a0394225949d07b230640c88bfd26aa305425a813f082901ae03182b70932304401e924b117222240358d3105663b1a035cedf2b95018e01e806b00da0adc54c806280db0adc610406b89560ed4886803d00c600641cc895d15dd00f615b84ab183612ac62b80190956331a00cc0cd003207642a48b47056e0acc25584ad093257143618fc3112248bc45c924d007a0d1404084ed04ea2eec9c58c12807b044415b84a72b8a033400c8b471b8e12b425586c311223f0c91788b91112493411182b3093200245df821b03b21524a4d8ee90346002c02a811b1af200f403580e904aa01b41f880690dfe188437d8cf080db2eec7598c1280d70fa430a8ec700d3293c1c680a4807b002c25595a509da09cc1f48ec6803304e400781110016033402a8109056e088c15984ab095a129c01e861d0c82006403491870f3e15240368283126626fc24c806a80db0204a3f93f080d3129c01e95c5019a0acc03491d90a92187415b8499095601ac3614069895a1c0c088800b019a015415b822305661404101819d2b4e1ce200cc4a7095a00f4381817f2b8a1904034800f021203341118019064214043cf8b3a807b129c0078109019a088c15984ab00da00f4039851f0032490c38f85010f3e0b7a039c03d068a002c088806d229e0a34253800f019a042415b8223056606c417484ab01f201cc045854908fa024cad28a1f01762842039c345001604448a7828d019a015408482b7044613cc15981b105d2) (q (ReplayFast.packedGroup 6 0x3d5c7bf95c7104249d441287f11eae3dfc06c859f114901d61ea866707aa01d2039c3d500e501d6146806280e701047d584e700ee48e2036cfab2346139c27080412b023ed2031cf9300da0104031829480db3d5c0858faa80c72e7413d8f9c80af043421b8006807b0d6c36782d30d7605d43828225029e2b74105819f034601d474f8212805f00bc03d9490806719ec06f83ab043e4eac2928c890d720e1c45c88c500f601f492692831202193404c8035013e00cc4b8403587b207dc8fc808b105d00ce06f8191031a160a011c02f010a1fb43f240218c4a1eac01088f1120a583cab640218ffa203c0fe81e727c500660018be280271edc955400380060c9434f8a0f003e06bc04140038006000490b8013128617dc76b8c910ee21edc174842b0aaa1c242528475015a0a52009c77114161d0c3a08003141a00040aa921705d21c243aa95c50042376c16282df0026008c59e828f0606006417a8575067a14cc87a8d5123924d0c2d98c708033485c001836102aa282c3b88a0d0e821d0c01082c505be376c009800100460a3c1d9847b167a48a4ae28549068a1d542ba846b067a14cc00c8a4a8047392c1d940218006571450587430e822834000835d004211fc15a80230529008600187710aea145c3db8001242e1c8407895c50682282c3a08a0d05be008434483b28043082415380d50afe1a12001c00312863b5c64884370ee211acae280031dae250c6488a0b04523bdc01e82b9042200cc0488020806700cc01e82b90006084450582291dee250c50484130f6e00d414980f10bf2015c937809080af1c2403981ff1de100d60198003128600f44d584f10572084450582291dee3b5c6488a0908261d54ae2809116ae28cc03981bd085600d493990792132426c11c86b70c96157a01ac4db2166430432583cc8067000c5058943007a26ac1148ef709e20ae4108811300c500667ae8a971cd63f447dd4003ab8a282c3b88ed703121d1c3a0874306ee4c4400c947f1bb60b1419e801f06c6020c009801508e2080423a800301ea0ec4048805705b100660198019003e0ee40414019807a26ac27895c50ee2282c504803301224c443db895106ee1d0c3a381890e120804238846b145e084400c812f02fa4ad41798f69210a416c01a809680334c441ba9585003210cc59e8bd507a2285c13d810e807b5714036403383120c9415c836301f20d1416687712b8a024498887b712a20ddc2a48a0b0e8e11c401e8a29171a083c219803317250ee639081ae876715d410043af82f645ca055c65901550e563fc930087130e241ca835315e5083e3b896030649034e12885f680ab034c02a411d81e604720e2c20f038909de1e482768643173c19043ad9eda1032135c35904d50e8e1a2867087432e742c4439f80fe26021cec6ad09990776239810d08e211a4823910923a247340ee91c0870f0fec9f4438586f22c3a1bfc6cf162d0dee48b81e52769097e91d88bd109e1eb41a881632776097ca0f41eb8ae2531208dc3ab01be07aa001c0030235045e0018116815b000c0564031800600c2068c00301a1029e00180a6823f000c08f400f801e150a167c003059d0de600185ea86eb000c28141fb800607ea1b8c0030bc1084600182108683000c2a6433d800615e219cc0030b690b2e00182ca866b000c8cf4331801e10f2194c00314f5066e001819a8643003c22b430b80061912065c0030195092e001824a859b003c1664305801e330a17ac0030b2d0b9e0078ba0840f003c10341ab800606aa043c003010d0b8600188f485bf000c6e842dd801e4a8a16cc00f21e50b1e0078340858b003c31742bf800642fa15bc00f11e50ace00184c4855b003c61342a9800647aa145c00309a50a26001880a850b000c44e4283801e110213cc003143109ce0018a5080c3003c030426d800632a2134c0031fbd09860018e0284bb003c22f425b801e27ca129c00f1b2508fe0078a72847b000c53f4235801e284a117c00f12c9006e007801a8457003c4a24229801e3372111c00f1279084e00794e2841b000ca1e4205801e24ca101c00f126103de00180f68403000c25941f3800608ba0f6c0031255077e001892683b7000c56741d580062b62015c00f0055074e0018ac08383000c55841a980062aca0d3c003156906760018aa6832f000c55c418f80062ada0c5c003159906060018abc82f3000c555416b80062afa0b2c003158905660018aa082a3000c554414780062b2a0a1c00315b5004e009899e826b4a94293413395de45a47e141318b623452096c37f092a119a090c09b28d606c4325886510d2484493a84591cd21484a5f411b851a431208bc031052902b6150803104da0afc5f183bd0f860d7c1a58613015900c6150826d057e0d6c1de83bf055a184c01841158d2205aa089d5c5012104461aa8184821f0ca48a0913908323e7a07cc0f905723042084c003157503e607c84a9185103e69c280f9076a0d14ad886ab1fed03e61da80f92b624e1207ccc2f0b220ed437d80f9068a26943558f0f0a2e0e34a438bfe81f31ed461784ed0aae1a4424b810919ca03e448784ed0aae165a084c009095a2b7a05ec13902f202f2075c3a902c9008e145802324021582074d09f0639039e504838681cb198c24e40d9807651ac1cd8e6881a30f0c25940cf8006) (ReplayFast.packedGroup 6 0x22e492681a9250608dc4d6803315f900660398be300062f9479d81a906de2f7c2ac80190012085493f88bf11d6478c45c924d0f624a0ca1d942318ea1934903805880332ed400c82b117a60e645f24019803201ce0d48bdf0012156407180730daa0342071c61f0cee528a039cbdf042a00242ac927f135a26a40d8839300e62f4415887f9176903465ef800901a226b44d485590d9a1c4448194a30cea20a2068c1a900122f7c10a80d10b56052c4d689a90f7a2f7c004895117ba00d41588bb481a32f4c2948bde815315c40d181d90a82245423c40a393560c6a005c83506ee0d841af81b7001634cc8dd95030a1e1c6439084950146412c054823112c603f476a80d106ea11cc2d6840901c503f61bb80fd2492038e0ff8b3281a33b541ba92d316ad02a6118809081471254699822d0f8e028c05480d7136e04b4068805322c102a611691c7096211cc18983b6814734cca81822d0f8e0ddc04880a306ea16b41e582ab033d028e36c807680170ddc2b4857709061f1c00580a3092a02a437c801f1c39028e1bb85690aee120c287946880170ddc2b4857709064c441b08091036e167c238800b26220d8400f8c8f06ea2d7c1cd8c2e811f01440a94087803e1d5a007c00f262101e61a2837e80cf0d5c717838907162c62032c27d0105011e33d892c808b02d40d9829504ea02ea007c445008e01940fd80870ca2003c0d5878702f9003e02391df059211140328651051a0114033831907c6096c12881fb010e0a4c03c800f011e04c4251808c811f20d4584808d030a2fbc12f91bc801f002416382531276171c32b85fb0f0a3b5c0be81891782215c91e846b03de2c6c0078ba302f22d9c4b5406789b2477c3288045008e019404393370b82019c171893b1dae3d2a033c1e317b10196043828d008a0a4c93c804701c600042e080a323be49042c283bd00ce0194047844523122f62047c3b10cd60df47c28cbb29421222043c04524f2011c2228107222e023c07185c109b23834043408f851a01142229279222e0e0c02381150ca2477c6be808e822b49e403c803905fa445c4e780ff264e390c690871117c501165ce829324f2011c22286510592136406780451a0a49048ec91d7000209448af8115106a32d442b815b044a1e14284808d0626334481f4115821e04546cd8572841f0bdc89a420181e6020a0ffc59f09c9046e14085c281530be4b2e8dda81330a5c041405b8152399201ac7b116ea22fc47591e31172493446281930a9e087c1d5867b01be046c7409283287625aca11949500b6026405c85dd006a008a0fac7b108b5070e2dd8679089649640f0407397a60e645ab406d80e601b2031c07300c5045e0398116806301cc01840d180e603420dec073059d06de0398370835f01cc0db41ab80e60842004c0730011067e03982ca833701cc19a418d80e60af20c4c0730615032e03980ca82ff01cc12540a180e602820bec073035505de03982e082ab01cc16f412f80e6095a08ac07313f9043e03982be821701cc762410580e605da07cc073137d03c6039817e81b301cc31c40d580e656a2056c073040102960398b52812f01cc660408380e6020a02bc07300ad023e102833a8117566c039c4a500e502160c2828503a501ce355808500e6022c15c88fc810b021404584a904e101ce25480ad00e6021404584a90982125c9534073a62201cc04284970c2a023c04584a9057256c468895c50a3a03345958d1508e21564a9f408f80e6125c04286150e0a0e743a2852680e7021404584a900e6125c30a808f0a3e4a9a047c0850f8a022cad884a91a224c4428e8b2b08e23454856953e80e74c4406a808b011e01cc15c95b1011612a4238809680e7023c0428fcf010a1c1429380731da1023e98880850952023c5b380a525f2128429340a581160ae4ad884a9014a03560428fce814b1454a9f408f892e021430a80f901aa023c23488ad05722e52047c08f05d21a447c180a5142e1d9c12340d58952125c07c80850c2a022c08695ae8183093c12881f51ad50216045808505720daa057c76321f102b6045851e810b12a4047835b01f20d1404590590002027c24b82e90d2202143aa851f1f0e091c7f3409f830a047c9c2858702c9025e28a8b2a811f0ae404584a906da147c047408b822a000c2548497015e0d1454a80859f9a02149c287a918662c3c7198164810b306c581839f032d01de0cd8c2e80eb037408240738a620e72036c0830542174a031ce390105015e00f80828073009c9888445000d009e7dc80271f5600e402b8f7e8073090c03182fb00da3d5c01c80271f5611c42348beb1ae23eba031c0271f56014c1218cf500c63edc0368f57250a208493a80271f5617a43b1846924463eba036c02708e63eaa031c2e9241a0eb2013cfb900ee3ed4270806d1eae00ec03b8fb511ee21a493a886b1166239443787f300e6021402883d500c6179c5f58249004e488c2d986911f5e25cc43e80b105d20bcc384807503863e7420986250182159c0948fb72aa22dec3ae86e712760b8a042c0771f6a11547bf406d85263dfca3783d500d901de23a846b1f5e192c03b8f57148a38ec43440779f6201cc2f383c508ea3d5c23580071f5e192c03b8b9d1f3a08e435b80750ec6104c735882908f60fb42048fac80ef11d42358faf000e)))) (q (q (ReplayFast.packedGroup 6 0x241c2807f02ca3fec0e0402b8eae4c444bb4021830a104c3ab8115001e4c4404f8976802301eca4c400f8042003c017811100260d140a6814f11fa004428f851b044e1cbc38292f902ea149c027861904560182008c08b001e56c40e8875703ba003c3ab802f262256c413088fd2b8a063409c83451656185404180bf092a34440b38fc2801f00bc088801311fa00840a6814f001e071c06381cb060a0814100820a801f00ac0178111002600840a78d1511fa00441a2805b23b2475ca798083001e082408d824107c201c2007c00f173a09441468331067e4ddc097826504ba101a02dc02b005e0444009802111fa00441a280cf0106053c0a680ef084e05c4102827f052a02cc5ce825104ce172c23791da805700bc0888013004223f4008851901ae167c0a78083044e345c222826508562a12010c0d703b215dc0178111002623f404184fb2b8a0fc46884011868a022c47e82610d9e004428684451a2257f445f805b0056008202dd1e311fa0d1436782d325f20984045802f00b60524182811d236100aea9e8b9d03d5004636782d325f248cc72381b908020c141048b9d049e00440ec802b142a2e2206dc3a90de607a2069c13f01b902fe13e85990706141205ccb87010501d633c91f2806f18d4117824526b500be0178c1b094601d2017c02f006e30842ab8c14806f1744017c02f006e3082017c02f2b8a2d72017c1b101722e540178c190ade1dc2017c0b917fa00240cb92e91172229c9a794e9072622fc4758075005e1eac4e089c501c6124c60a8c1329ce12e4a02844d129102e60048197005e034c0718f8518324ba445f88eb1382271405c87790e661cdc39d85db12924f5a05cc009032e00bc06980e31f0a30644e289c109ee4ba445f88eb23c622f4427821f00ea104c3d5852d04b212d42498c1301c219e471a80bf2822493c227844d07d2017c31180b903760fbc3f08c1723fe5294768940317d1034e13a8197001209f40a58bba80eb01d4009802f0dae305203ac037184257145ae8075182e00240178709020a304401b8c2106ee306c0cb86b917762dcc45c88a7117a21ec3ab80ad02a60fa42018487182a1074343855907aa034c3b88d6b0ade557460c8bfd09b653a203ac02f0e12041401b8c2106ee1d5c27593110a2a047c7f24037953200be0cb8b03042e061400480ed005e128c1f384951822047c6098d311c6d00be60a8c1b01da06c4004811918421e940cb8b03042e27044e28cdb117e478c0178c11023e059c69e8e8900ea050409d80db292100be60d8b030232308466d88bf23c6065c10b802f249e0542017c009032e27144e08b03006e2ff407681b10232308466d802f0722004c46288b9026e03840a841378012046461087a5006e2ff41d381971606085c0c283d903ee3a645f4817b182e0d742888006805f07940ca8199070e00bc29240ed806e04645ca40dd842e18acb32403780c6065c00480dd18361ec4076811f29f600dc60940ed8232308406e80ec8233000c0c240ed960600240cb8c1b182a1ec491788b9114e222460c854b042e27042498c1301da4a64a7d86bd1a8a113c2ee807d1e3204dc46940dd81ba45a45ae40dd983230542518b0306ee30843998185023e4c442a98c170a1e08ea01bc00902a6047c1f48009032e304458187b1281e22f443d841f07aa3a2405a8d3d01b6037410f842102ce06140018c21138227142c8803f006e30642b88b5d027e305201bc0370a76046499483dc82a730440cb87b10b22054c0c2800318422c0c25d8d3d1172079406f88a717761dcc0bf844b057630620a9c11f1822065c2c88709022a1d5c35c8bbb02fe032c60c8153182a152ca8191cc82a73fa42a58c1482a3124c609414ba4da57f20a4c209010504c60488b9d01d217da096c43708f104563128008820f2c1461185a1021103fe7ad85371edd00fe01f80ac81cf078c07340fd8be2592406840f3862e435c00940e781fe004a06cc58d0025028e3e19479014503468d9831d002502660d080e680e703cc1828aac80b30d544844021a46649dc768401397b20024009807317a6002c1bb8be3035220d41a280590da2339c0108b2880e701641da801306ee03440399169036901ce009807317c603441f3849501322f540d4838d01b20bb48b48c8081b3004c8b48c7c81a3004c1da837723c101ee07086790f6608741d2885f10b221743fd888f11d6493c242940500f617fc3328663119218b439888d303c2483c37783f88133004c1bb8be480e72f540d4879b00260ddc04a40598946004a00cc3ab2bfa1ae41fa88b880272f645ef801900e62f4c009898b09d9006600c807317a6004c02c8bdf000603440c581d509da0e3404c81da81a301645da801317be00240398bd3044249fc4628861101a00640018cad01330d14aaf827d068e1e340a485cd060a0a541d08a091af208fc5c285f301b1006600c8b5680e70ac402c8bb480cf035c11293d9298a458402880530562461414a401380322f7c2a485570a96004c07e807280272f7c2a5855700b200640048bd3013205445b88b8116fa24243a280131c72019a04ccbdf001257140ea8ca101ae02a4225845d0b76327a02cc01917be01642a4854b0132034407ed28b0e8a57145be40d181322f7c02c8557003201ce5c092b1194101660048bdf1f96) (ReplayFast.packedGroup 6 0x7240e68053027200f4007808a807b00741288b9d051a05340a7808301de1444ab08a09270e05f42ea833305060b9c13382ad08ca35aa006c5770af6003401e801d2c0a14645ce86cf0a9204e41588009030a017c03c86d117822c2461f89d302d62754019405f803a58140c2903f0da219a201ec01d0aee581428c800d0ae20a6401e857b0a9204e402f866900f100f6b0292f91da2186401e405f803a053c2389605039a07242bb8519001a48f43c2801b092615c414c818509d606c415882950696532c215806b00be024c101405f80a6006c209813d003a0ba48a7830314ce01c403d400d803a58141ad82b10aee15ec0d7801d00020d1428c84eb0ae206c4029801b082604f42a482e90272045c14a84932996017c2e786590cba09dc238914f0606299c03c8009030a01ec68e83db00e2219401d800d241e1f7487f91010c3e039203dc009015e08cc3688bc1161230fc019816a80f32fec58a888b18ad017e2b885770af606bc0e680530036007400081170926067c14a94cb08e20074187800109d615dc0a781b1082604f4174914f060617dc21582dd14ce024c038805f01861fac3f8920f104a093487890f728823e0202fc303203240b481890071eb2017c091894c80e334741ed816910ca00ec3ec900880a7110c00d402781aa0a345c282ae8037006c041859f003a009c11184270a2e13f406540278036167c0138029000615f40318b948037167c01380290036145c04385ae804f006c2cf80270a2e021c2d7851e807f30bc00480a10ec6240a013c0830036167c2a4801d0a2e009c97c86cf05420c442458294804f00bc83095a28037167c28f801d02aa000c28b8001015a03d4346836508e2032c97684fd0806006c213857c804b0c54612401d803a167c012842b003a0244012851709fa109c24680ac803b014c012801d0a7200fa00ec0250856009400e80910a3613d427e949f1bd2168c0298e4901ae11e48b4849500ce22841e9841100f20d9c013915b05e9014e01284252c9216f4029949f0b51014e2388025065610942c7805308e63924009846902ee12342c58091044a571405490d71efa35041a28451051201fc5758a3f270a0c32037c02902110096048802500f60ac41b68719022601bc25181af06c600bc06b834500e204e414a8209054a09f42dc834302ba022a03dc07b004a035c0418225136e01c40378295012e1444461949f013e0684175849301ed027e9c080ab06e5025e012836900f6035c04189b7077e01c414a949f0a3205d4768809716620c841ff92c10ea24e0204bc083256254f203dc4a300dd009603784a3022600940488083196a3d2a012c01300e201bc089809100f60ac40178443027217dc86b8129004a0a54104828104fa38fc120815d01160d4c0da408b80124e141e78b0e804b0a3c18281bf004a173203dc43700df02440378473122a4fac0938125285e15dc11381d680df4c44038801300f601bc00280d7109a0a543b88c2f072e11e4017865f01624a4a037c07b262201c4009808b0eae03c465a8083012e01bca78827d0ba5025eae28c2f012e3f82045d31100f601c40098bb30116025e6418cb5134901ee98880710026073c03d8295109a03c4002808700ca102a03dd5c50a5d01c6028939300f601c40ab81250b3e50ba038c07105fa004a045c7711fc2175c6174071a52e0a4c028807b00e2022c24a939308f2118415b8516811702b42d282f080e31dc403d93ad0b8201449c98071185e3f8409583bd06d20ac40458b8f0a35022e14990a128c901ee028809100f6020c1128493014d01ee0288157024a0a341d08b9d0122004c15884a3074600bc9c295c5198901be1d680ff082e01bc180820e80df438c17790da80774354868803b2005009e0138cd919d100fe215803e803b143c00e403b90de1fcc01d8120803b01ec3e0851300de022c1bb801d0586089c10380968117144c3e0949f284e3a34392406f8a2601bc3e083770b4a022c04bca53092a18fa045c2c300f501be14780d700de0554048407b892a4322014c02b06ee104c04581850052051c36882f4805300ac038808b001207440c28029005e0ddc3cd8b1500f6003c1cc80cc80f7526403d402980121eac1bb82b1106a595c1a28097028e069c0e086ed0cf600a43ad8696812f00243d5807f162a2bec57f83ab0cf61bb43ac83de811706140388413262200ac3ab81150116009c0008fed1f16025c041802f06d60a5c04f8763005e05641bb8e7f0149027e18f87af004e09ac10c88b71706207442d91ed108a202447f89bb030e1c4c7d381610dd20cbc1318f8e812f045420987572622022c0138fed00e200ac1bb835b0ec60ac458a8097042e051a04bc115012e03143d58008812f025c0a1894b18cd022e0158345011620d4017408b805604541da835901160984986807b892a2c1a038c41326221d5c0098071030a0454183830905e63e2c7bc8b9d1f4d01c60c2801300560ddc038807f0da6051a038c18506ee1b4c58a402b88261d5c0c28115262225dc0158021030a045400482b105160e1403f8165150e0702015c4130042061408a80611a22027c209802a80c300bc4ae95d3068a262c47e80cd07320e2c886853f1601016e1588bcc809f1e440048bc1187e423c0b589d513a613da010c021030a045420982b10056)) (q (ReplayFast.packedGroup 6 0x10e5b4825f16b100b600780090086000c0c2802d033a57f446288612a8e00bc020c037009d00b6021800f000606141bb802d000e01543de801b07824a6c028827103e2156409f8d6f0082071400692010eda02d4966928b07fa27740964055801200bc029c9090a5205aa016c043001e06141ac802f005a014201ac035009d014600489d313aa05ac019804f85620052016c017001e06141ac802f06ee006c02182b1001e06141ac802f00121ec400a83ab009a15ac0248c07005a0212026c00f030a0d44004823d009726d44d880328087005c1bb800f00122da4001810b030a30fc09f80431a2246dc00d82b10ad63134add8015181219ec26e8c47009304d435d4043800e01040068770802f005c017800f000606144ae800f0026005c017835300060db41bb95c50091005e1bb80170006061400986d7187d005e65d95c5002e1dc201bc009033a25e44ba8032802f1524001804d00121ec4009800f030a036468782a9151e079c0b188b9249a0ac400a867b1d020a7400b818f071e067200bc67b1a96525403e93d70c4647e43f6882c801f003c01b82b1002d00de007800902b2013c5878953129e012c0018b15006e2bbc925839316020ac43fc8014806f003c0258003009e58141588015006e019a007c04f161e0564004802f00a22c1402181851cfe003c030404380a200bc0278b0f02b2254c4a7800900062c541cc8aef12120d147e180950086005413e955f034a1e3c03982af00da2e1404c4051805e00240ac804f161e254c4a7805100062c547e1809507322bbc42881a1278608bc584855709da13dc1a2801504fa0262028c185005e013c587815900122c2402c89090da2004c1a2800f11fa2c54577853f07162c02027c04f00160ac400b804a809f00bc1bb8b15073204ca025c029160900f63d8867b27ae25ac974949b0cca22e4460924d01b6027201dc7910729008e3c892e8802f128c209801502b2037c0048b0f0cf6005c1bc95fd0a4a0e1c0a593250bba22e49268e8100ba008a01bc013162a00240ac8b0f12a6253c2a484f707222c02016d5fd117620442ac93b70b0203ec1d7401b8ade249200bc21f0436056200ac083002a2f1c2518015178e002c0148bbc802b020c5e08afb005a2d5400a8013071e2ee41cd8cbb179900560e0802d16aa156400487b1027e0dec2c080fb043e4c0445f91e3117a20240698bbd1172164400a8bb706b615ac5dc83a7072606445e681f71d321ef40ae817b1786001c00d8040802b07040168b550ab200242c087b1027e0dec07d821f260222fc8f188bd1012034c5de884f113e231445c83a902c605b41ec9529030a06445e28003002a005c634402d978200b4ae28bcc805b2bec66d88bd10120c5457d96051186004c1a48bb6802b2d541cc802f07262ee400f924b117a213c44f88b9178200545e28017003b0e6c0094017acaa0b040d6801f0f86104c00487b103820d842b593b905ae25a4a2c8bb725522f0c1d486f326a60cb40e1874c802b0e6401787c30736397c0098bc306c225a2002c4a3003e020c00a82a7000a005c0f9829b2a02023c1044015803e110ca3f8787002a00140018b94802b020c90580b8800b00b400b801f08861e1c01b800509fe004a002c01f0106110ca3f955f005a1e1c00280150006111c02a84c3003900de041829325c62ab40be402d802e007c04180030c6218d415080d704124b8c028843b09c6110c00e86fb121a49ec23591d8803b001c034802e802f03441498017000a007c073802f0106093c221947f085a128c00e8b21187e00b423c80370a920b5450184ec805b000c23581d901110076b308ebf1d7205cc14340178886039c002842d12ae133c59081bd0096001a002c439003a04340028cdf005a004c4ed802d0eae04342f8805701e257b48fe801709be0b92016c0870eae17c4086847306ba03c414a808304fa2cd48fe401d821a03f2002c10d19be00140684015802a020a006c4750019006e00e80030d9e4be418880e905fd003600d84a3001a007401d802d00a20a34128842b240a1444900814505ba1e343ca816e805b006c01d8511001a00b42518549003a04e401e801b005a128c00681390a9200ec2888185009e0ac41619201003a108c2e385cf04de4be479a404f810600bc10492f901f24b64276403d852a09d40c2926904fa020c65d859b007a01e4368804e807b061400491bd047a0d440a58bb68077006c01684a3001a014c00e85190d3e15f401d80f3025204c401e80630cde1f0c11a403d81462e5201dc01b0946007434f857d00a601445ce82511c0e481450496550a8e118c11a87c3172900b62cf800d007a0efc00e9201000200b465d876b0e86108a016c01d001a00f41b0851909d60efc1ad82c324020d041878001068a014c00d84130a920ba409c857d22ca10c41588117052a520c9c09545092609e413b82b309f2299c016914f00f2061403d8d1d07b6219401d920f0fba1d8c880403d85860d0400e830f0002006c0418149052a128c48e82a3054a000c288835d06ca15f429a82ea801b152400e81390aee0034017803d068a0004187814909da24741ae80f8807b00740a6814f001a020c077842702ba00bc2bb857b027200f414a827d04fe022c1028068807b00740a6814f001a020c077842702ba006c2bb802f0ae2) (q (ReplayFast.packedGroup 6 0x1c3416d4013a9720612006c009031e26f44dc803280170074007800500020102003c35f196a0102001c01d002e00040078011041a002c20980050006002400380210e121f0c00682b12c0a0d8400f8015033a2d6c4b487350f2200f45b2400d8042007400b8001000a003c0278013006e32d41a2800d02c6008a006c00d0011008600b8185297200740078185000a013c004825f001b012c0d34007803a00040078005056200540108185009a00dc11280d725624f6400689a30a92001c09c83691a1e2144786815d28b24b049be4021800a0ac400a801d0012005c3d28001001e00441068003004258140ce897512f200ea010c0050562005400e8009002e1e94000800f002208340018021033a25d44bc83950a9229ac5b340218026001400580250a220082012c005196a0d1400b800f003a5164011d4df0355008600f87c32c71007600b8001002200145b4801d2c0a004c36c8c3e803b004400b8315187d006e1ad8048801b089406b93d9001a268a00bc0030022005a000c0110006000400bcc57028e00244f889f5001e0014019805a800306c40078011041a002c209800500060024000816506720e4c0c782b1002a0eac33d949b263600243328663249622e40f681df0f4a0e6c3ad801303c215ac2fe81a704be1bc4464400180121e940d8800f0022083400580050006005c00c80150cf6037c00d801d189a1ccc1c98c0918f215ac5fa816307ae328c1fb8045030a311c00087c3003e25a200ec01d0726302200ec0df001219ec0d8820d1f0a09d405d816317ea15ac63c401b81be0044007820d0012064c0c88c4d18123e1400d88430ff606cc08140198562001200bc41300120e4c027924b117e23ac8f188b9249a156c3d2867b008e25aca1d80df2506508c14f85dd0c0231d4419882b0fa247e431686ed00310046251800b800a002c00880050006007400b802a803b00246148109185e0a445af40178006002400b8c570f62007200bc011000a000c00487a5003a005c1b08c78802f004400487a5003a2da40078017000a1f0c1068021056248f400a839303e2037c604890703fa2fd43fb81ab02c6202409f9664804300440018c78803b005c002800f00a234f200bc005001e00440018009028e05940ce87a5245e0e4c45e818f113e0ac400a80870cf6177c00b801d0ad6069c0b181ab10c610649a985af03a5005e1b0801c80230014001800f0012004400b814702ca04243d2922f117a202401096051186004c0d383490355005e00280110006003c00480170562581465a88c3002a0d14011802503ea315a012c0df001219ec0fe87f5249a0a7413a801307220e7c60481a12512035c26540238022000c58f4017800600a46148c2f0eca00fa008c0050017000c0058029185e00140058024800b0014251802f00460e340028011002e45a45ff4017805e008c1c680050022009c00b800f092a0f9c8b48c0505da3002011c011000a005c00184a3092a0f9c03b4011804e005c002802f0006003c004808323c22e5413e802300222dbc5fd8a4f02c602dc24a8c388023005c00191e1172a020c13e8023004e1c24007802f043200241cc897912ea2d641a6956b005a104c249801116c100b600b802f001e0864004800323c22e54041827d00460e645ac834d2ad6217c3fd80270652040401c80b50101009e0018005004e45a41344027805e000c0a383990339005e00b806f0946001200bc0050946005c0028227030a003c01780092a8e2174475885f111e1fec42d880910b21e6c1ac82190f660e9400189c9185e15dc8b48bff092a041c611867926663514927807505b6026c03e80bd0dd60cdc0af8182802f0614001801716de1b445b14017805e0e640c2800f005e0024aa3885f111e1e6c0028003185e2a8c286849b0ae630e432a93f4800b000c0078005199600bc00b835306b20d34009818504da00bc10c80090f661e4498088b9172a493400d802317f60e645ac402385a2241c0fc8380802f00bc10c80092ad6217c4608023028e336c0b54005805e000c0078009000a05944e886c301ae005c406885b10b2213c926801b13124fc414a81a505820b443c7824f021e2fd412a8326802f06849e18851068a00b45734005805e003c9c2800506a6004a002c00f000a00bc4ae818501ae4e1400b834500ca0a5404c81a50106093c0cd8026800b001400bc00304d200bc007895d030a035c10c80090f664e142ce834506a601a445c80130df6493400b8083155a173401a40178df609d494180150b9a005a002c02f001e25740c2849300121ecc00181a1278600140a38181072e004c428822f245e4e1445c83450062493404c93bf0029001601782190f664e142ce834511720014926801b013100d606b8009052a093c38080c90166112c2dd8c39071a3002018c00f005e0d4c009800304d213ec139402daa963984060806c803709d413e92830029005e150827f069e0b9c6bc4003ab8a000c00d802f005a0d1400b8377001e00240c2836b00622da4484819c806300bc1a2800900a600bc1bb8c3f0646311c1bb957d15160b4401892e0803700b41a28017001e0ddc106801b06c20d6c0c28043006a05946268c3f17ea064c09f80eb00a3037c027403586c206141ad8345001248ec12f88bd136a26c45f98bef034e202409f8e530069) (ReplayFast.packedGroup 1 0x9001e0014008820d0002005c3d2801d0006001c0c2800b0032005433d92b1002615ac1ad801b011a003491d95731172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33722 : (runProg 6 (evenMask 217) (s33722,get4 s33722 0) p33722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h30 h44 h58 h76 h84 h86 h88 h94 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33722 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R Z6899 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4352,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,(R (R Z5250 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2598 49),Z6188,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3665,(R Z7102 u44 44),(R Z162 u20 20)⟩,⟨(R u86 Z1053 86),Z4676,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1998 u40 40),Z5526,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2837 127),Z6410,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3861,(R Z7263 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨(R u58 Z1303 58),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2230,(R Z5839 u106 106),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z6596 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4140,(R Z7683 u118 118),(R Z587 u44 44)⟩,⟨(R Z1494 u94 94),Z5114,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6056,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6754,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R Z6969 u118 118),(R u65 Z27 65)⟩,⟨(R u15 Z768 15),(R Z4444 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5267 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2655,Z6219,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z212 1),Z3721,Z7133,(R u1 Z212 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2064 104),(R Z5567 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u104 Z2891 104),Z6455,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3976 u76 76),(R Z7418 u44 44),(R u1 Z424 1)⟩,⟨Z1343,(R Z4974 u76 76),Z1343,Z1343⟩,⟨Z2295,(R Z5935 u44 44),Z2295,Z2295⟩,⟨Z3117,(R Z6656 u44 44),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R (R Z7761 u44 44) u118 118),(R u79 Z647 79)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5173 u106 106),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨Z2493,Z6086,Z2493,Z2493⟩,⟨Z3264,Z6809,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,Z7013,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4504,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1860,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1860,Z1860⟩,⟨(R Z2698 u84 84),Z6260,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3762,(R Z7161 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R (R Z4778 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2102,Z5651,Z2102,Z2102⟩,⟨(R u113 Z2953 113),Z6538,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z474,Z4032,Z7594,Z474⟩,⟨Z1392,(R (R Z5014 u76 76) u106 106),Z1392,Z1392⟩,⟨Z2343,Z5992,Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4209 u20 20) u84 84),(R Z7809 u44 44),(R u30 Z690 30)⟩,⟨(R Z1655 u94 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2527 113),Z6118,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z6844,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,Z7062,(R u1 Z103 1)⟩,⟨(R Z941 u20 20),Z4584,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u102 Z1901 102),Z5427,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2750 u118 118),Z6310,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,Z7228,(R u15 Z309 15)⟩,⟨Z1283,(R Z4884 u106 106),Z1283,Z1283⟩,⟨(R u58 Z2153 58),Z5749,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z2989 58),(R Z6563 u118 118),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4092 u76 76),Z7649,(R u15 Z517 15)⟩,⟨Z1433,(R (R Z5065 u20 20) u84 84),Z1433,Z1433⟩,⟨(R Z2370 u38 38),(R Z6023 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u58 Z3194 58),Z6727,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4238 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1750 102),(R (R Z5232 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2544 49),Z6154,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R Z6872 u118 118),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3434,Z6908,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4378,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1812,(R (R Z5254 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z6198,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3680,Z7108,(R Z189 u76 76)⟩,⟨Z1069,Z4689,Z1069,Z1069⟩,⟨(R u104 Z2006 104),Z5534,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),Z6416,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3868,(R Z7284 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u58 (R u30 Z1307 30) 58),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u58 (R u30 Z1307 30) 58),(R u58 (R u30 Z1307 30) 58)⟩,⟨Z2240,(R Z5848 u106 106),Z2240,Z2240⟩,⟨Z3071,(R Z6610 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z591 u44 44),Z4152,Z7737,(R Z591 u44 44)⟩,⟨(R u30 Z1501 30),Z5128,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6066,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z6760,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,Z6979,(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4458,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1848,(R (R Z5273 u20 20) u84 84),Z1848,Z1848⟩,⟨(R Z2669 u20 20),Z6224,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z7139,(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),Z4754,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5576,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u88 Z2903 88),Z6470,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3982 u20 20) u84 84),(R Z7448 u44 44),(R u65 Z440 65)⟩,⟨Z1364,(R Z4978 u76 76),Z1364,Z1364⟩,⟨Z2312,Z5958,Z2312,Z2312⟩,⟨(R Z3121 u122 122),Z6664,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4197 u20 20) u84 84),(R Z7771 u44 44),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5183,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6092,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R Z6816 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R (R Z7029 u44 44) u118 118),(R u65 Z65 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4526 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1868,(R (R Z5300 u20 20) u84 84),Z1868,Z1868⟩,⟨(R u49 Z2705 49),Z6272,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3767,Z7167,(R u102 Z282 102)⟩,⟨Z1256,(R (R Z4782 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2121,Z5671,Z2121,Z2121⟩,⟨(R Z2961 u122 122),Z6547,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z483,Z4044,(R Z7603 u118 118),Z483⟩,⟨Z1397,(R (R Z5038 u76 76) u106 106),Z1397,Z1397⟩,⟨Z2348,Z5999,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z6695 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z704,(R (R Z4213 u20 20) u84 84),(R (R Z7835 u44 44) u118 118),Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5219 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),Z6130,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z6850,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7072,(R u65 Z117 65)⟩,⟨Z963,Z4636,Z963,Z963⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5453,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2775 u22 22),Z6316,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3828,(R Z7233 u44 44),(R u79 Z331 79)⟩,⟨Z1288,Z4894,Z1288,Z1288⟩,⟨(R Z2158 u44 44),(R Z5773 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3023 63),Z6572,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4104 u76 76),Z7657,(R u15 Z525 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5069 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u102 Z2376 102),Z6032,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R (R Z3224 u118 118) u122 122),Z6735,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4245 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R (R Z5236 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z6160,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,Z6878,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R Z6927 u44 44),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),Z4408,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R (R Z5258 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6203,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3688,(R Z7113 u44 44),(R (R Z193 u76 76) u84 84)⟩,⟨(R u86 Z1108 86),Z4704,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2029,Z5540,Z2029,Z2029⟩,⟨Z2859,(R Z6432 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3882,Z7337,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1322,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1322,Z1322⟩,⟨Z2276,Z5865,Z2276,Z2276⟩,⟨(R u58 Z3086 58),Z6615,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4164 u106 106),Z7744,(R u15 Z621 15)⟩,⟨(R u30 Z1507 30),Z5138,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2454,Z6071,Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R Z6777 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z6995,(R u1 Z37 1)⟩,⟨Z811,Z4470,Z811,Z811⟩,⟨Z1852,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1852,Z1852⟩,⟨Z2681,Z6234,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3745,(R Z7143 u118 118),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4769 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u104 Z2076 104),Z5583,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u58 (R u49 Z2914 49) 58),(R Z6475 u44 44),(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4000,(R Z7480 u44 44),(R u65 Z449 65)⟩,⟨Z1370,(R Z4990 u76 76),Z1370,Z1370⟩,⟨Z2327,Z5964,Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z6674 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,(R (R Z4201 u20 20) u84 84),Z7783,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5191,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6102,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z6823,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,Z7040,(R u65 Z69 65)⟩,⟨(R u86 Z908 86),Z4546,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1887,(R (R Z5305 u20 20) u84 84),Z1887,Z1887⟩,⟨(R u49 Z2717 49),Z6280,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3774,Z7180,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1262,Z4815,Z1262,Z1262⟩,⟨(R Z2134 u106 106),Z5704,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z2977 58),Z6554,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7625 u44 44) u118 118),(R Z506 u76 76)⟩,⟨Z1404,(R Z5053 u76 76),Z1404,Z1404⟩,⟨Z2354,(R Z6010 u44 44),Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z6704 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4224 u20 20) u84 84),(R (R Z7846 u44 44) u118 118),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5223 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6136,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z6857,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z7078,(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R Z4654 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5517,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6330 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,Z7248,(R u79 Z341 79)⟩,⟨(R u30 Z1293 30),(R Z4907 u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R Z2212 u44 44),Z5788,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3031 63),(R Z6584 u44 44),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4116 u76 76),(R Z7665 u118 118),(R u79 Z555 79)⟩,⟨(R u30 Z1452 30),Z5088,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u102 Z2383 102),Z6038,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R (R (R Z3228 u94 94) u118 118) u122 122),Z6740,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R (R Z3228 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4249 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5241 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u113 Z2570 113),Z6170,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,Z6886,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z6961,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),Z4424,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,(R (R Z5263 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2636 113),(R Z6214 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,Z7128,(R u1 Z200 1)⟩,⟨Z1141,Z4722,Z1141,Z1141⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5548,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6440,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3907 u20 20) u84 84),(R Z7357 u44 44),(R u1 Z415 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4967 u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5872,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3107,(R Z6622 u118 118),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z632 15),Z4174,Z7756,(R u15 Z632 15)⟩,⟨(R u30 Z1516 30),Z5147,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2477 u44 44),Z6080,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3259 127),(R Z6788 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z6999 u118 118),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1856 104),(R (R Z5291 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2694,Z6248,Z2694,Z2694⟩⟩,⟨⟨Z258,Z3758,(R Z7150 u118 118),Z258⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4773 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2089,(R Z5601 u106 106),Z2089,Z2089⟩,⟨(R u49 Z2927 49),(R Z6488 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z4012,Z7588,Z459⟩,⟨Z1381,(R Z5008 u76 76),Z1381,Z1381⟩,⟨Z2339,Z5982,Z2339,Z2339⟩,⟨(R u63 Z3137 63),(R Z6679 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u30 Z685 30),(R (R Z4205 u20 20) u84 84),(R (R Z7789 u44 44) u118 118),(R u30 Z685 30)⟩,⟨(R u30 Z1619 30),(R (R Z5210 u20 20) u84 84),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R u49 Z2522 49),Z6108,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3292 127),(R Z6827 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3614,(R Z7048 u44 44),Z88⟩,⟨Z935,Z4568,Z935,Z935⟩,⟨(R Z1896 u38 38),(R (R Z5310 u20 20) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6288 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3800,Z7217,Z300⟩,⟨Z1268,Z4825,Z1268,Z1268⟩,⟨Z2143,(R Z5737 u106 106),Z2143,Z2143⟩,⟨(R u58 Z2984 58),Z6559,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4072 u76 76),Z7643,(R Z510 u106 106)⟩,⟨Z1413,(R (R Z5060 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2361,Z6015,Z2361,Z2361⟩,⟨(R u58 (R u30 Z3184 30) 58),Z6721,(R u58 (R u30 Z3184 30) 58),(R u58 (R u30 Z3184 30) 58)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4230 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1734 u38 38),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2540 113),Z6146,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z6861 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z7097,Z141⟩,⟨(R Z1046 u22 22),(R Z4664 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5521,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2814 63),Z6338,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z353,Z3848,(R Z7255 u118 118),Z353⟩,⟨(R u58 Z1298 58),(R Z4919 u76 76),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2219,(R Z5822 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3050 127),Z6590,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,(R (R Z4123 u20 20) u84 84),(R Z7678 u44 44),Z567⟩,⟨Z1490,Z5105,Z1490,Z1490⟩,⟨Z2390,Z6044,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z6745,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4320,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R (R Z5245 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2594,Z6176,Z2594,Z2594⟩,⟨Z3395,Z6893,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,Z6901,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4356,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2607 49),Z6194,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3666,Z7103,(R Z164 u20 20)⟩,⟨(R u86 Z1057 86),Z4680,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2001 u40 40),Z5528,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),Z6411,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3863,(R Z7267 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨(R u58 Z1304 58),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2236,(R Z5843 u106 106),Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z6606,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4142,Z7733,(R Z588 u44 44)⟩,⟨(R Z1495 u94 94),Z5115,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6062,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6755,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z6976,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),Z4452,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1845 104),(R (R Z5269 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2658,Z6220,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z213 1),Z3722,Z7134,(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R Z4740 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5568 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u88 Z2892 88),Z6456,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,(R Z7429 u44 44),(R u1 Z426 1)⟩,⟨Z1349,(R Z4975 u76 76),Z1349,Z1349⟩,⟨Z2300,Z5954,Z2300,Z2300⟩,⟨(R Z3118 u122 122),Z6658,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,Z7763,(R u79 Z648 79)⟩,⟨Z1553,(R Z5174 u106 106),Z1553,Z1553⟩,⟨(R u104 Z2497 104),Z6087,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3265 63),(R Z6813 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R Z7022 u44 44),(R u65 Z62 65)⟩,⟨Z864,Z4508,Z864,Z864⟩,⟨(R u104 Z1861 104),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2699 u84 84),Z6262,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3763,(R Z7163 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨Z1247,(R (R Z4779 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2104,(R Z5656 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2955 113),Z6539,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z475,Z4036,(R Z7595 u118 118),Z475⟩,⟨Z1393,(R (R Z5029 u76 76) u106 106),Z1393,Z1393⟩,⟨Z2344,Z5994,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6690,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z4210 u20 20) u84 84),(R (R Z7810 u44 44) u118 118),(R u30 Z691 30)⟩,⟨Z1659,(R (R Z5216 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2528 113),Z6120,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z6845,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z7066 u118 118),(R u1 Z104 1)⟩,⟨Z943,(R Z4624 u106 106),Z943,Z943⟩,⟨(R u102 Z1905 102),Z5428,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,Z6311,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z314 15),Z3817,Z7229,(R u15 Z314 15)⟩,⟨Z1285,(R Z4885 u106 106),Z1285,Z1285⟩,⟨Z2154,Z5751,Z2154,Z2154⟩,⟨(R u58 Z2990 58),(R Z6564 u118 118),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4096 u76 76) u106 106),(R Z7650 u118 118),(R u15 Z518 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5066 u20 20) u84 84) u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2372 u38 38),(R Z6024 u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u58 (R u30 Z3195 30) 58),Z6728,(R u58 (R u30 Z3195 30) 58),(R u58 (R u30 Z3195 30) 58)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4240 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1751 102),(R (R Z5233 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2545 49),Z6155,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z6874 u44 44),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3436,(R Z6912 u44 44),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4400,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,(R (R Z5255 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u113 Z2622 113),Z6199,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3683,Z7109,(R Z190 u84 84)⟩,⟨Z1075,Z4694,Z1075,Z1075⟩,⟨(R u104 Z2009 104),(R Z5535 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),Z6418,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3875,(R (R Z7285 u44 44) u118 118),(R u88 Z391 88)⟩,⟨(R u58 Z1308 58),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2241,(R Z5849 u106 106),Z2241,Z2241⟩,⟨(R u58 Z3073 58),(R Z6611 u44 44),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨Z618,Z4158,Z7738,Z618⟩,⟨(R u30 Z1503 30),(R Z5131 u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6067,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6761,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z6980 u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4460,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1849 104),(R (R Z5274 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2670 u20 20),(R Z6226 u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,(R Z7140 u44 44),(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),(R Z4761 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5577,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6472,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3983 u20 20) u84 84),Z7449,(R u65 Z441 65)⟩,⟨Z1366,(R Z4980 u76 76),Z1366,Z1366⟩,⟨Z2318,Z5960,Z2318,Z2318⟩,⟨Z3122,(R Z6666 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4198 u20 20) u84 84),Z7772,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5186,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6094 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z6819,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,Z7031,(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4530,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,(R (R Z5302 u20 20) u84 84),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R Z6276 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3769,(R Z7168 u118 118),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1257,(R (R Z4783 u20 20) u84 84),Z1257,Z1257⟩,⟨(R Z2130 u106 106),(R Z5689 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 Z2966 58),Z6548,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z484,Z4048,(R Z7618 u44 44),Z484⟩,⟨Z1398,(R (R Z5039 u76 76) u106 106),Z1398,Z1398⟩,⟨Z2349,Z6000,Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z6696 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R (R Z4214 u20 20) u84 84),Z7837,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5220 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),Z6131,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z6851 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7073,(R u65 Z118 65)⟩,⟨(R Z964 u84 84),Z4640,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5509,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6318,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3829,Z7234,(R u79 Z334 79)⟩,⟨(R u30 Z1289 30),Z4897,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2189,Z5774,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4108 u76 76),(R Z7658 u118 118),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5070 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2377,Z6034,Z2377,Z2377⟩,⟨(R (R (R Z3225 u94 94) u118 118) u122 122),Z6736,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R (R Z3225 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4246 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1770,(R (R Z5237 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6162 u118 118),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3372,(R Z6879 u118 118),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,Z6936,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4410,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1818,(R (R Z5260 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z6204,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z194,Z3697,Z7114,Z194⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4705,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5541,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2860,Z6434,Z2860,Z2860⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3883,(R Z7338 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1328,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1328,Z1328⟩,⟨Z2285,Z5869,Z2285,Z2285⟩,⟨(R Z3096 u44 44),Z6616,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),Z4168,(R Z7746 u118 118),(R u15 Z622 15)⟩,⟨(R u30 Z1510 30),(R Z5141 u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2470,Z6072,Z2470,Z2470⟩,⟨(R u127 Z3256 127),Z6781,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z6996 u44 44),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4476,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1853,(R (R Z5288 u20 20) u84 84),Z1853,Z1853⟩,⟨Z2684,Z6242,Z2684,Z2684⟩⟩,⟨⟨Z244,Z3746,Z7146,Z244⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4770 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u104 Z2081 104),Z5585,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u58 (R u49 Z2917 49) 58),(R Z6476 u44 44),(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4002,Z7568,(R u65 Z450 65)⟩,⟨Z1371,(R Z4991 u76 76),Z1371,Z1371⟩,⟨Z2328,Z5968,Z2328,Z2328⟩,⟨(R u63 Z3127 63),(R Z6675 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4202 u20 20) u84 84),Z7784,(R u30 Z679 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5192,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6103,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z6824 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,Z7041,(R u65 Z70 65)⟩,⟨(R Z914 u84 84),Z4550,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z5307 u20 20) u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2718 49),Z6282,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3793,(R Z7183 u44 44),(R u86 Z290 86)⟩,⟨Z1264,(R Z4819 u106 106),Z1264,Z1264⟩,⟨Z2135,Z5716,Z2135,Z2135⟩,⟨(R u58 Z2978 58),Z6555,(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4055 u20 20) u76 76) u84 84),Z7627,(R (R Z507 u76 76) u106 106)⟩,⟨Z1406,(R Z5055 u76 76),Z1406,Z1406⟩,⟨Z2355,(R Z6011 u44 44),Z2355,Z2355⟩,⟨Z3175,Z6713,Z3175,Z3175⟩⟩,⟨⟨Z719,(R (R (R Z4225 u20 20) u84 84) u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5224 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6138,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z6858 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7079,(R u65 Z129 65)⟩,⟨Z969,(R Z4656 u106 106),Z969,Z969⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5518,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,(R Z6332 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7251,(R u79 Z343 79)⟩,⟨(R u58 (R u30 Z1295 30) 58),(R Z4909 u76 76),(R u58 (R u30 Z1295 30) 58),(R u58 (R u30 Z1295 30) 58)⟩,⟨(R Z2214 u44 44),(R Z5818 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),Z6586,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),(R Z7673 u44 44),(R u79 Z556 79)⟩,⟨(R u30 Z1453 30),Z5102,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2384,Z6039,Z2384,Z2384⟩,⟨(R (R (R Z3229 u94 94) u118 118) u122 122),Z6742,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R (R Z3229 u94 94) u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4250 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,(R (R Z5242 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2571 113),Z6171,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3380,Z6888,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z6963,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4426,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1834,(R (R Z5264 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2645,(R Z6215 u44 44),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z201 1),Z3716,Z7129,(R u1 Z201 1)⟩,⟨Z1142,Z4724,Z1142,Z1142⟩,⟨(R u104 Z2061 104),Z5550,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6442 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3950,(R Z7360 u118 118),(R u1 Z420 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4968 u76 76),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5879,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3114,(R Z6623 u118 118),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z634 15),Z4176,(R Z7757 u118 118),(R u15 Z634 15)⟩,⟨(R u30 Z1519 30),Z5156,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2478 u40 40),(R Z6082 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3260 127),Z6790,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R Z7004 u44 44),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4498,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1857 104),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2695 u84 84),Z6254,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z268 u22 22),Z3759,(R Z7158 u44 44),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4774 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2095,Z5605,Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z6534,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z463,Z4020,Z7589,Z463⟩,⟨Z1388,(R Z5009 u76 76),Z1388,Z1388⟩,⟨Z2340,Z5984,Z2340,Z2340⟩,⟨(R u63 Z3138 63),(R Z6680 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z686,(R (R Z4206 u20 20) u84 84),Z7791,Z686⟩,⟨(R Z1631 u24 24),(R (R Z5211 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),Z6110,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3293 127),Z6840,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,Z7055,(R u1 Z90 1)⟩,⟨Z936,Z4572,Z936,Z936⟩,⟨Z1897,(R (R Z5311 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u113 Z2743 113),Z6298,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3810,Z7218,(R u15 Z302 15)⟩,⟨Z1273,Z4837,Z1273,Z1273⟩,⟨(R u58 Z2144 58),Z5743,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z2986 58),Z6560,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4076 u76 76),Z7646,(R (R Z511 u76 76) u106 106)⟩,⟨Z1421,(R (R Z5061 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2364,Z6016,Z2364,Z2364⟩,⟨(R u30 Z3186 30),Z6722,(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4232 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1735 u38 38),(R (R Z5229 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨Z3325,(R Z6869 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3654,Z7098,Z146⟩,⟨(R Z1048 u22 22),(R Z4668 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,Z5522,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R Z6342 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z354,Z3849,(R Z7260 u44 44),Z354⟩,⟨(R u30 Z1299 30),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2223,Z5824,Z2223,Z2223⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z573,(R (R Z4124 u20 20) u84 84),(R Z7679 u44 44),Z573⟩,⟨Z1491,(R Z5108 u106 106),Z1491,Z1491⟩,⟨(R u102 Z2394 102),Z6050,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),(R Z6746 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4340,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R (R Z5246 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2595 49),Z6182,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,Z6895,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3420,Z6905,(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4364,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1809,(R (R Z5252 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2609 49),Z6195,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3668,Z7104,(R Z165 u20 20)⟩,⟨(R u86 Z1058 86),Z4684,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2002 u40 40),Z5531,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),Z6412,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3864,(R Z7278 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1305 30),(R (R (R Z4927 u20 20) u76 76) u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2237,(R Z5846 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3063 127),Z6607,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4144,Z7735,(R Z589 u44 44)⟩,⟨(R Z1496 u94 94),Z5126,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6063,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6756,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R Z6977 u44 44),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),Z4454,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1846,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1846,Z1846⟩,⟨Z2664,Z6222,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3724,(R Z7135 u118 118),(R u65 Z221 65)⟩,⟨(R u88 Z1159 88),(R Z4747 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5569 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6458,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3980,Z7444,(R u65 Z434 65)⟩,⟨Z1350,(R Z4976 u76 76),Z1350,Z1350⟩,⟨Z2303,Z5955,Z2303,Z2303⟩,⟨(R Z3119 u122 122),Z6659,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4194 u20 20) u84 84),(R Z7764 u118 118),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u104 Z2498 104),Z6088,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3266 63),Z6814,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,(R Z7027 u44 44),(R u65 Z63 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4510,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u104 Z1862 104),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2700,Z6263,Z2700,Z2700⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3764,(R Z7164 u44 44),(R (R Z273 u22 22) u38 38)⟩,⟨Z1248,(R (R Z4780 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2107,Z5659,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6540,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z478,Z4038,(R Z7600 u44 44),Z478⟩,⟨Z1394,(R (R Z5036 u76 76) u106 106),Z1394,Z1394⟩,⟨Z2345,Z5996,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6691,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z693,(R (R Z4211 u20 20) u84 84),(R Z7833 u44 44),Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5217 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),Z6122,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R Z6846 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7069,(R u65 Z115 65)⟩,⟨Z960,Z4628,Z960,Z960⟩,⟨(R u102 Z1907 102),Z5430,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2764,Z6312,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3823,Z7230,(R u15 Z320 15)⟩,⟨Z1286,(R Z4887 u106 106),Z1286,Z1286⟩,⟨(R u58 Z2155 58),(R Z5761 u106 106),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z2991 58),Z6570,(R u58 Z2991 58),(R u58 Z2991 58)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4098 u76 76),Z7654,(R u15 Z519 15)⟩,⟨(R Z1442 u84 84),(R (R Z5067 u20 20) u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2373 u38 38),Z6030,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u58 (R u30 Z3196 30) 58),Z6731,(R u58 (R u30 Z3196 30) 58),(R u58 (R u30 Z3196 30) 58)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4242 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1757 102),(R (R Z5234 u20 20) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6156,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3353,(R Z6875 u44 44),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3437,Z6920,(R u1 Z13 1)⟩,⟨Z758,Z4404,Z758,Z758⟩,⟨Z1814,(R (R Z5256 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z6200,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3684,Z7110,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4696,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2010 104),Z5538,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2852 127),Z6428,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,Z7287,(R u104 Z392 104)⟩,⟨Z1316,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1316,Z1316⟩,⟨Z2273,(R Z5850 u106 106),Z2273,Z2273⟩,⟨Z3080,(R Z6612 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z619 15),Z4160,(R Z7739 u118 118),(R u15 Z619 15)⟩,⟨(R u30 Z1504 30),Z5134,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6068,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6762 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z6992,Z35⟩,⟨(R u79 Z794 79),Z4464,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z1850 104),(R (R Z5275 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2671 u20 20),(R Z6227 u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,Z7141,(R u65 Z237 65)⟩,⟨Z1167,Z4764,Z1167,Z1167⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5580,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6473 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3984 u20 20) u84 84),Z7450,(R u65 Z446 65)⟩,⟨Z1367,(R Z4988 u76 76),Z1367,Z1367⟩,⟨Z2319,Z5962,Z2319,Z2319⟩,⟨(R Z3123 u122 122),(R Z6667 u118 118),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4199 u20 20) u84 84),Z7773,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5188,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6095 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),Z6820,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R Z7032 u118 118),(R u65 Z67 65)⟩,⟨(R Z889 u22 22),Z4538,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1885,(R (R Z5303 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6278,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3771,(R Z7170 u118 118),(R u86 Z287 86)⟩,⟨Z1259,Z4799,Z1259,Z1259⟩,⟨(R Z2131 u106 106),(R Z5692 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z2968 58),(R Z6551 u44 44),(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨Z491,(R Z4052 u76 76),(R Z7621 u118 118),Z491⟩,⟨Z1400,(R (R Z5041 u76 76) u106 106),Z1400,Z1400⟩,⟨Z2351,Z6006,Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z6702 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,(R (R Z4215 u20 20) u84 84),(R Z7843 u44 44),Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),Z6132,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z6852,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7074,(R u65 Z126 65)⟩,⟨(R Z965 u84 84),Z4644,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5510,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6320,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3830,Z7235,(R u79 Z335 79)⟩,⟨Z1290,Z4900,Z1290,Z1290⟩,⟨(R Z2210 u44 44),Z5779,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6582 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4110 u76 76),(R Z7662 u44 44),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5071 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2378,Z6035,Z2378,Z2378⟩,⟨(R (R Z3226 u94 94) u122 122),Z6738,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4247 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1771,(R (R Z5239 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6163 u118 118),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3375,(R Z6881 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z6943,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4419,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z6210,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3701,Z7115,(R u1 Z195 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z4712,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5544 u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2870,Z6436,Z2870,Z2870⟩⟩,⟨⟨Z406,Z3885,Z7339,Z406⟩,⟨(R Z1335 u94 94),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2289 u106 106),Z5870,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3105,Z6618,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z630 15),Z4170,(R Z7754 u44 44),(R u15 Z630 15)⟩,⟨(R u30 Z1512 30),Z5144,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6078,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z6783,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,Z6997,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4488 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1854,(R (R Z5289 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2687,Z6244,Z2687,Z2687⟩⟩,⟨⟨Z247,Z3749,(R Z7147 u44 44),Z247⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4771 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2083,Z5587,Z2083,Z2083⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6477,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z452 65),Z4004,Z7569,(R u65 Z452 65)⟩,⟨Z1375,(R Z5001 u76 76),Z1375,Z1375⟩,⟨Z2331,Z5970,Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R Z6676 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z680,(R (R Z4203 u20 20) u84 84),(R Z7787 u44 44),Z680⟩,⟨Z1606,(R (R Z5208 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2520 49),Z6104,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3274 63),Z6825,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3604,Z7043,(R u65 Z71 65)⟩,⟨Z917,Z4560,Z917,Z917⟩,⟨(R Z1893 u38 38),(R (R Z5308 u20 20) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6286 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3794,(R Z7186 u118 118),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1265,Z4822,Z1265,Z1265⟩,⟨Z2141,(R Z5732 u106 106),Z2141,Z2141⟩,⟨(R u58 Z2979 58),Z6556,(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7628 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨Z1407,(R (R Z5058 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2358,(R Z6012 u44 44),Z2358,Z2358⟩,⟨Z3177,Z6714,Z3177,Z3177⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4227 u20 20) u84 84) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1712,(R (R Z5225 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z6139,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3322,Z6859,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R Z7080 u118 118),(R u65 Z130 65)⟩,⟨Z1023,(R Z4658 u106 106),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5519,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2808 63),Z6334,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3845,(R Z7252 u44 44),(R u79 Z346 79)⟩,⟨Z1296,(R Z4910 u76 76),Z1296,Z1296⟩,⟨Z2217,(R Z5819 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3045 127),Z6587,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4121 u20 20) u84 84),Z7674,(R u79 Z557 79)⟩,⟨(R u30 Z1454 30),Z5103,(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u102 Z2388 102),Z6040,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3232 63),(R Z6743 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4251 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,(R (R Z5243 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2577 113),Z6172,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3392,Z6889,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z6966 u44 44),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4432,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5265 u20 20) u84 84),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2647,(R Z6216 u44 44),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z207 1),Z3718,Z7131,(R u1 Z207 1)⟩,⟨(R Z1153 u24 24),Z4732,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2062 104),Z5562,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6444 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),Z3954,(R Z7365 u44 44),(R u1 Z421 1)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z4972 u76 76) u106 106),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2293 u76 76),Z5882,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3115,(R Z6624 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),Z4178,(R Z7759 u44 44),(R u79 Z645 79)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5166,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6083 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),Z6806,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,Z7005,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4500,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1858,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1858,Z1858⟩,⟨(R Z2696 u84 84),Z6255,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3760,Z7159,(R Z269 u38 38)⟩,⟨(R u88 Z1228 88),(R (R Z4776 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2096,Z5606,Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z6535,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z471,(R Z4024 u106 106),(R Z7592 u44 44),Z471⟩,⟨Z1389,(R Z5010 u76 76),Z1389,Z1389⟩,⟨Z2341,Z5990,Z2341,Z2341⟩,⟨(R u63 Z3139 63),(R (R Z6682 u44 44) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4207 u20 20) u84 84),(R Z7794 u118 118),(R u30 Z688 30)⟩,⟨(R u88 Z1649 88),(R (R Z5212 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),Z6111,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z6842,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,Z7056,(R u1 Z91 1)⟩,⟨Z937,Z4576,Z937,Z937⟩,⟨(R u102 Z1899 102),(R (R Z5312 u20 20) u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z6302,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3813,(R Z7222 u44 44),(R u15 Z305 15)⟩,⟨Z1277,Z4855,Z1277,Z1277⟩,⟨Z2145,Z5746,Z2145,Z2145⟩,⟨(R u58 Z2987 58),(R Z6561 u118 118),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨Z512,(R Z4078 u76 76),(R Z7647 u44 44),Z512⟩,⟨Z1424,(R (R Z5062 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2367,Z6018,Z2367,Z2367⟩,⟨(R u58 Z3188 58),Z6725,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4234 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,(R (R Z5230 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2542 49),(R Z6150 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z6870,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z152,Z3661,Z7099,Z152⟩,⟨(R u86 Z1051 86),(R Z4669 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1989,Z5524,Z1989,Z1989⟩,⟨(R u63 Z2826 63),(R Z6344 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3854,Z7261,Z364⟩,⟨(R u58 (R u30 Z1301 30) 58),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u58 (R u30 Z1301 30) 58),(R u58 (R u30 Z1301 30) 58)⟩,⟨Z2224,Z5828,Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R Z6594 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,Z4132,(R (R Z7680 u44 44) u118 118),Z576⟩,⟨Z1492,Z5110,Z1492,Z1492⟩,⟨(R Z2397 u106 106),Z6052,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),Z6751,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4344 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,(R (R Z5247 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u49 Z2596 49),Z6184,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3399,(R Z6896 u44 44),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3432,Z6907,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),Z4372,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1811,(R (R Z5253 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2610 49),Z6196,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3670,(R Z7105 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1063,Z4688,Z1063,Z1063⟩,⟨(R u104 Z2004 104),Z5532,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),Z6414,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3866,(R Z7283 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨(R u58 (R u30 Z1306 30) 58),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u58 (R u30 Z1306 30) 58),(R u58 (R u30 Z1306 30) 58)⟩,⟨Z2238,(R Z5847 u106 106),Z2238,Z2238⟩,⟨Z3068,Z6608,Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),Z4146,(R Z7736 u44 44),(R Z590 u44 44)⟩,⟨(R Z1497 u94 94),Z5127,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6064,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6759 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,Z6978,(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4456,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1847,(R (R Z5272 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2668,Z6223,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7137,(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R (R Z4751 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5571 u106 106),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u104 Z2902 104),Z6460,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3981 u20 20) u84 84),Z7445,(R u65 Z437 65)⟩,⟨Z1362,(R Z4977 u76 76),Z1362,Z1362⟩,⟨Z2304,Z5956,Z2304,Z2304⟩,⟨(R Z3120 u122 122),Z6660,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4196 u20 20) u84 84),(R Z7766 u118 118),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6090,Z2503,Z2503⟩,⟨(R u63 Z3267 63),Z6815,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R Z7028 u44 44),(R u65 Z64 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4522,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R u104 Z1863 104),(R (R Z5299 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2701 49),Z6264,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3765,(R (R Z7165 u44 44) u118 118),(R u86 Z281 86)⟩,⟨Z1254,(R (R Z4781 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2108,Z5662,Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6546,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z480,Z4040,Z7602,Z480⟩,⟨Z1395,(R (R Z5037 u76 76) u106 106),Z1395,Z1395⟩,⟨Z2347,Z5998,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6694 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R (R Z4212 u20 20) u84 84),(R Z7834 u44 44),Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5218 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6124,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),Z6848,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7070,(R u65 Z116 65)⟩,⟨Z961,Z4632,Z961,Z961⟩,⟨Z1923,Z5442,Z1923,Z1923⟩,⟨(R Z2774 u38 38),Z6314,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3826,Z7232,(R u79 Z328 79)⟩,⟨Z1287,(R Z4888 u106 106),Z1287,Z1287⟩,⟨(R u58 Z2156 58),(R Z5772 u106 106),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),(R Z4100 u76 76),(R Z7655 u44 44),(R u15 Z524 15)⟩,⟨(R Z1443 u76 76),(R (R Z5068 u20 20) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2374 u38 38),Z6031,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u30 Z3197 30),Z6733,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4244 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1762 u106 106),(R (R Z5235 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),Z6158,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R (R Z6876 u44 44) u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3439,Z6922,(R u1 Z15 1)⟩,⟨(R u15 Z759 15),Z4406,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1815,(R (R Z5257 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z6202,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3686,Z7112,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4700,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2013 104),Z5539,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2855,(R Z6430 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3881,Z7335,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1317,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1317,Z1317⟩,⟨Z2274,(R Z5852 u106 106),Z2274,Z2274⟩,⟨(R u58 Z3082 58),Z6614,(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4162 u106 106),(R Z7743 u44 44),(R u15 Z620 15)⟩,⟨(R u30 Z1506 30),Z5137,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6070,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,Z6993,(R u1 Z36 1)⟩,⟨(R Z810 u76 76),Z4468,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z1851 104),(R (R Z5276 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2678,(R Z6228 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z238 65),Z3742,Z7142,(R u65 Z238 65)⟩,⟨Z1181,Z4767,Z1181,Z1181⟩,⟨(R u104 Z2073 104),Z5581,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2912,(R Z6474 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3992,Z7458,(R u65 Z447 65)⟩,⟨Z1369,(R Z4989 u76 76),Z1369,Z1369⟩,⟨Z2326,Z5963,Z2326,Z2326⟩,⟨Z3124,(R Z6668 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z669,(R (R Z4200 u20 20) u84 84),(R Z7782 u44 44),Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5189,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6096 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z6821,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7034 u118 118),(R u65 Z68 65)⟩,⟨(R u86 Z907 86),Z4542,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1886,(R (R Z5304 u20 20) u84 84),Z1886,Z1886⟩,⟨(R u49 Z2712 49),Z6279,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3773,Z7176,(R u102 Z288 102)⟩,⟨Z1260,Z4814,Z1260,Z1260⟩,⟨(R Z2133 u106 106),Z5701,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z2972 58),(R Z6552 u44 44),(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨Z502,(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7624 u44 44),Z502⟩,⟨Z1401,(R Z5047 u76 76),Z1401,Z1401⟩,⟨Z2352,(R Z6009 u44 44),Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R Z6703 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,(R (R Z4216 u20 20) u84 84),(R (R Z7844 u44 44) u118 118),Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5222 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6134,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z6854 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7077 u44 44),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R Z4652 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1955 102),(R Z5514 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6328,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R Z7236 u118 118),(R u79 Z340 79)⟩,⟨(R u58 Z1292 58),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R Z2211 u44 44),Z5785,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3030 63),(R Z6583 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4112 u76 76),Z7663,(R u79 Z551 79)⟩,⟨Z1447,(R (R Z5072 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z6036,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6739,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4248 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1782,Z1782⟩,⟨(R u49 Z2551 49),(R Z6164 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z6959,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4420,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R (R Z5262 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z6212,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3703,(R Z7116 u118 118),(R u1 Z199 1)⟩,⟨Z1129,Z4716,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5547,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2880 u40 40),Z6438,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,Z7356,(R u1 Z414 1)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z4966 u76 76),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5871,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3106,Z6619,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z631 15),Z4172,Z7755,(R u15 Z631 15)⟩,⟨(R u30 Z1513 30),Z5146,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6079,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z6784,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z6998,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4492,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1855 104),(R (R Z5290 u20 20) u84 84),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2690,Z6246,Z2690,Z2690⟩⟩,⟨⟨Z249,Z3756,Z7149,Z249⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4772 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2084,Z5597,Z2084,Z2084⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6486 u118 118),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z455,Z4006,(R Z7573 u44 44),Z455⟩,⟨Z1376,(R (R Z5005 u76 76) u106 106),Z1376,Z1376⟩,⟨Z2338,Z5978,Z2338,Z2338⟩,⟨(R u63 Z3136 63),(R Z6678 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z682,(R (R Z4204 u20 20) u84 84),(R Z7788 u44 44),Z682⟩,⟨(R u30 Z1618 30),(R (R Z5209 u20 20) u84 84),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R u49 Z2521 49),Z6106,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3291 127),Z6826,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z87,Z3613,Z7047,Z87⟩,⟨Z934,(R Z4564 u106 106),Z934,Z934⟩,⟨(R Z1894 u38 38),(R (R Z5309 u20 20) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6287 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3799,Z7215,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1267,Z4823,Z1267,Z1267⟩,⟨(R u58 Z2142 58),(R Z5734 u106 106),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z2981 58),Z6558,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4064 u76 76),(R Z7630 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1410,(R (R Z5059 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2360,Z6014,Z2360,Z2360⟩,⟨(R u58 Z3182 58),Z6719,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1733 u38 38),(R (R Z5227 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2539 113),Z6140,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3323,Z6860,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7095,Z139⟩,⟨(R Z1044 u22 22),(R Z4660 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u102 Z1968 102),Z5520,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2811 63),Z6336,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z349,Z3847,Z7254,Z349⟩,⟨(R u58 Z1297 58),(R Z4917 u76 76),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2218,(R Z5821 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4122 u20 20) u84 84),(R Z7676 u118 118),(R Z562 u76 76)⟩,⟨(R u30 Z1455 30),Z5104,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u102 Z2389 102),Z6042,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3234 63),Z6744,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4252 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R (R Z5244 u20 20) u84 84),Z1788,Z1788⟩,⟨(R (R Z2593 u118 118) u122 122),Z6174,(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩,⟨Z3394,Z6891,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z6968,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4440,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5266 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2652,Z6218,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R Z7132 u44 44),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),(R Z4733 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2063 104),Z5565,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6454,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z3966,(R Z7372 u44 44),(R u1 Z423 1)⟩,⟨Z1341,(R Z4973 u76 76),Z1341,Z1341⟩,⟨(R (R Z2294 u76 76) u106 106),Z5915,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3116,(R Z6654 u44 44),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R Z7760 u44 44),(R u79 Z646 79)⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5171,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u104 Z2491 104),(R Z6084 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3263 127),Z6808,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z7006,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4502,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1859,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1859,Z1859⟩,⟨(R Z2697 u84 84),Z6256,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3761,Z7160,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2099,(R Z5634 u106 106),Z2099,Z2099⟩,⟨(R u113 Z2952 113),Z6536,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z472,Z4028,Z7593,Z472⟩,⟨Z1390,(R Z5011 u76 76),Z1390,Z1390⟩,⟨Z2342,Z5991,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R (R Z4208 u20 20) u84 84),(R Z7808 u44 44),Z689⟩,⟨(R u88 Z1650 88),(R (R Z5214 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),Z6112,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),(R Z6843 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,Z7058,(R u1 Z92 1)⟩,⟨(R Z940 u20 20),Z4580,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1900 102),Z5418,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),Z6304,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3814,Z7223,(R u15 Z308 15)⟩,⟨Z1282,(R Z4861 u106 106),Z1282,Z1282⟩,⟨(R u58 Z2146 58),Z5747,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z2988 58),(R Z6562 u118 118),(R u58 Z2988 58),(R u58 Z2988 58)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4084 u76 76),Z7648,(R u15 Z513 15)⟩,⟨Z1427,(R (R Z5063 u20 20) u84 84),Z1427,Z1427⟩,⟨(R Z2369 u38 38),(R Z6022 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u58 (R u30 Z3190 30) 58),(R Z6726 u44 44),(R u58 (R u30 Z3190 30) 58),(R u58 (R u30 Z3190 30) 58)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4236 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R (R Z5231 u20 20) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6152 u44 44),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3327,Z6871,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3663,Z7101,Z159⟩,⟨(R u86 Z1052 86),(R Z4672 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1990,(R Z5525 u106 106),Z1990,Z1990⟩,⟨(R u127 Z2834 127),Z6402,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3860,Z7262,(R Z375 u40 40)⟩,⟨Z1302,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1302,Z1302⟩,⟨Z2229,Z5834,Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R Z6595 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4136,Z7682,Z579⟩,⟨Z1493,Z5111,Z1493,Z1493⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨(R u63 Z3244 63),Z6752,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4348,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,(R (R Z5248 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z6186,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z6897,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33722 ok33722)
