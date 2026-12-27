import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s34852 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326245) (lf 990907372917112840) (lf 155653)) (node (lf 57727112241161) (lf 1135007172595253302) (lf 945870276460675120) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 9298113870836938735660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 122606552743972) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3424597) (lf 8560027921910960783380) (lf 42334217805837)) (node (lf 26941189349415) (lf 1135043458626453624) (lf 9003002003250161090620) (lf 26941189349415)) (node (lf 120410953392339) (lf 138546787237940) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161131920359472) (lf 122609103093808) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 801730896981262372) (lf 12282159239)) (node (lf 31339772796951) (lf 9298140883638609985564) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843413) (lf 1008923970718318670) (lf 1843413) (lf 1843413)) (node (lf 2039929) (lf 1099000917779185732) (lf 2039929) (lf 2039929))) (node (node (lf 1564815) (lf 1008900885470511148) (lf 8560172046994641551398) (lf 1564815)) (node (lf 8389107771) (lf 9298122875837170237480) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 860278797688422412) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 846766893925957640) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3244337) (lf 8560036924712169029644) (lf 1597579)) (node (lf 101166412513444) (lf 1135009371618508858) (lf 9003056040948131495986) (lf 101166412513444)) (node (lf 58829979623499) (lf 954858784151732270) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117020816129425576) (lf 990896932388569124) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745222795) (lf 3514795) (lf 990873288056373268) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 774704902915325980) (lf 8117513256112264724548) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 1117024657037197364) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 945860937054306354) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 6936804524210208047140) (lf 12550627475)) (node (lf 7010591510958326464662) (lf 783718697629237288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 9150666042126304673878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114361) (lf 1044957722653294666) (lf 16712114361) (lf 16712114361))) (node (node (lf 88253503491431971867082756) (lf 95668451000366) (lf 9002839863767970807850) (lf 88253503491431971867082756)) (node (lf 139100906021021) (lf 8855220876281263800364) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1004413776973873164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 882798990016725000) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 7453313345080875483148) (lf 11074117765)) (node (lf 129204361732267) (lf 119859854393422) (lf 8560181064089500958776) (lf 129204361732267)) (node (lf 44535388872717) (lf 1116988373153185838) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517099) (lf 1004418176765280294) (lf 16980517099) (lf 16980517099))) (node (node (lf 14161191059) (lf 3277173) (lf 7453367392674450538516) (lf 14161191059)) (node (lf 133603213631667) (lf 85767007666204) (lf 8560280150977884684358) (lf 133603213631667)) (node (lf 121510330785941) (lf 8043735281518988918842) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528305913909) (lf 1044957721445335096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127537679366701088780) (lf 107213658636328) (lf 9002893903664964468772) (lf 85837127537679366701088780)) (node (lf 136901614297257) (lf 1008898681950601256) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057749) (lf 122606686879752) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 1099005865245966440) (lf 16846315707) (lf 16846315707))) (node (node (lf 56627600613383) (lf 107214597963828) (lf 9003001993354556440618) (lf 56627600613383)) (node (lf 1441222253529727008) (lf 819749695416352812) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8929278100447367282850) (lf 860278798225293332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1098976173398310920) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2751537159) (lf 3293515) (lf 9002893890470824935436) (lf 2751537159)) (node (lf 26941055082509) (lf 1008923977362178134) (lf 7674737350748855124028) (lf 26941055082509)) (node (lf 6510223439) (lf 1008908577555300404) (lf 6510223439) (lf 6510223439)) (node (lf 7449960495) (lf 1004413778987139114) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182981059645553156100) (lf 3506557) (lf 9003001981259928535060) (lf 10182981059645553156100)) (node (lf 64324987412517) (lf 981870486714155036) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 981902372551442508) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1135043461982748884) (lf 1004411581708681284) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 990895282651824268) (lf 94562496708652) (lf 846767993437683750) (lf 990895282651824268)) (node (lf 103916399583387) (lf 981877083783921704) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 114362027737096) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 801722100888010760) (lf 17249050845) (lf 17249050845))) (node (node (lf 127005875298439) (lf 136352529055796) (lf 1044938474622779440) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 981879282807177260) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 909832138022010900) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 909834881834975240) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 1099005860212703240) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 102265520767034) (lf 1098993765584617520) (lf 31338833158153)) (node (lf 7047094343) (lf 9298122878036193493036) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 1004403882979688484) (lf 8121098345) (lf 8121098345))) (node (node (lf 10537246859) (lf 3490135) (lf 7748380189865518874644) (lf 10537246859)) (node (lf 25841409253391) (lf 6715371533333206204444) (lf 7748524331441874059332) (lf 25841409253391)) (node (lf 133605361377491) (lf 1117009263874179124) (lf 133605361377491) (lf 133605361377491)) (node (lf 17248952553) (lf 134153237332016) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237141) (lf 89620667269148) (lf 891802890870849572) (lf 1237141)) (node (lf 65424633258023) (lf 774711498374479912) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 1008926169741606990) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 945864786217418822) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509830173) (lf 1116987276527599660) (lf 9002947947960004640806) (lf 6509830173)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095471648) (lf 860285394758287372) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 936838887815544840) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1089541) (lf 3309875) (lf 7305676342096147333132) (lf 1089541)) (node (lf 127555698237604) (lf 117660831105100) (lf 7674692312553558081592) (lf 127555698237604)) (node (lf 99740291233317385788735498) (lf 1135002771930906670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 105014500917286) (lf 8255266891) (lf 8255266891))) (node (node (lf 13959807116) (lf 3309923) (lf 7305712375291212873748) (lf 13959807116)) (node (lf 7583703087) (lf 8264916049926136627228) (lf 9003002007648207601732) (lf 7583703087)) (node (lf 51132995510293) (lf 981884780365316150) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 1044957721042681906) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 774711505823563816) (lf 8560118002699601379364) (lf 14698373275)) (node (lf 9076653868811560468630) (lf 7822203205952626606120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 107764958093380) (lf 1810525) (lf 1810525)) (node (lf 16712016057) (lf 1044957723055947856) (lf 16712016057) (lf 16712016057))) (node (node (lf 88255274414894044026257412) (lf 963865988708352046) (lf 7674692304856976687146) (lf 88255274414894044026257412)) (node (lf 138551150198940) (lf 837764092583641132) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 1004418175020449804) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1044928579017981960) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 7231970430594467725324) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 136352529055822) (lf 8117504242315940200504) (lf 8633913991695816810658)) (node (lf 12249052440094493458444) (lf 9150539919346505515054) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175112365) (lf 1098983323579875366) (lf 16175112365) (lf 16175112365))) (node (node (lf 14161240211) (lf 3408249) (lf 8560172037099036901396) (lf 14161240211)) (node (lf 1089973376620322978) (lf 1008892084880834588) (lf 8117504252211544850506) (lf 1089973376620322978)) (node (lf 16443482325) (lf 117653516173388) (lf 16443482325) (lf 16443482325)) (node (lf 112434676543674628493180980) (lf 1004410481660166204) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85837127663781805736230924) (lf 981891932425502760) (lf 8117477209723059650596) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 819747496258879528) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 105015306240008) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 738667307118723080) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88858040197222780681601030) (lf 13086851124) (lf 846777889042399280) (lf 88858040197222780681601030)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 105013292957716) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 936849882931986440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 3408207) (lf 9002920912068589207564) (lf 5033271307)) (node (lf 103915460059301) (lf 1008926174237950042) (lf 7674755365147364638780) (lf 103915460059301)) (node (lf 7583965261) (lf 5235114036) (lf 7583965261) (lf 7583965261)) (node (lf 16175194347) (lf 1044957720505810986) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295474325) (lf 3408255) (lf 6936723459416915230756) (lf 14295474325)) (node (lf 64325524332597) (lf 1134992876326453276) (lf 64325524332597) (lf 64325524332597)) (node (lf 14430134471) (lf 1008926169741606988) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 936856487451033668) (lf 8121147447) (lf 8121147447))) (node (node (lf 778273) (lf 837764099630121004) (lf 6936777503711955402790) (lf 778273)) (node (lf 138001260109995) (lf 1134999473396219944) (lf 138001260109995) (lf 138001260109995)) (node (lf 9298167940976811344028) (lf 120959097602056) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 891794094777597960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486322021408760414342) (lf 100066497495094) (lf 936856480001851440) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 1135001672419475500) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 945860935041040404) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1044942872669356040) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 6272631652368769122316) (lf 1335429)) (node (lf 57728186064937) (lf 963877535123947578) (lf 8117414167024857743410) (lf 57728186064937)) (node (lf 5436383241) (lf 9150593961442522431532) (lf 5436383241) (lf 5436383241)) (node (lf 136905372803303) (lf 1004410480049553444) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11611119757) (lf 3490139) (lf 7453250299084138692628) (lf 11611119757)) (node (lf 11142328842320922066958) (lf 8264898035527627112476) (lf 7674755369545411149892) (lf 11142328842320922066958)) (node (lf 8043744303020015894674) (lf 1080981565829988404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731804368) (lf 1004406082942500914) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1269787) (lf 963877533110681628) (lf 1098968476816900132) (lf 1269787)) (node (lf 11437512780695877238806) (lf 774711500119310376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 1117024657037197390) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199416) (lf 1044943978019749958) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 352291) (lf 95668450787374) (lf 936842186350526506) (lf 352291)) (node (lf 8389107765) (lf 6715398563727063498796) (lf 8389107765) (lf 8389107765)) (node (lf 17248821457) (lf 860290892316508172) (lf 17248821457) (lf 17248821457)) (node (lf 2023663) (lf 91262686642184) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 846753699786522636) (lf 4630585349)) (node (lf 58827831877675) (lf 123158389325900) (lf 7453367412465659838520) (lf 58827831877675)) (node (lf 1053962173196812426) (lf 7822257252446690033710) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056427) (lf 1004403883113906214) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 3375473) (lf 7231952420594004721684) (lf 1204243)) (node (lf 11216124826914795126824) (lf 6862972507520915324956) (lf 8560199086184591867974) (lf 11216124826914795126824)) (node (lf 12544200348022960848916) (lf 8855392018564662329398) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16309182643) (lf 882810542673657912) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537051025429) (lf 878297596123529256) (lf 7674692301558441803812) (lf 33537051025429)) (node (lf 66524279136309) (lf 9297942731852075089960) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 76972189384712) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1044957723190165586) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026915284316102818) (lf 1008901984982138926) (lf 7674728333653995716650) (lf 1026915284316102818)) (node (lf 1564859) (lf 963864884029063212) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 1044940126306500620) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 107756703318024) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 8117414146134136815628) (lf 4764803079)) (node (lf 1417261) (lf 1008922875703066708) (lf 9002956965054864048184) (lf 1417261)) (node (lf 61028197556295) (lf 9298167915131978907694) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063198040236) (lf 1004400584847409194) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 46731190509587) (lf 3539321) (lf 9002902902068126203924) (lf 46731190509587)) (node (lf 33538930286643) (lf 8855256896282189807644) (lf 8560280153176907939914) (lf 33538930286643)) (node (lf 16443416725) (lf 136347495546956) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 945860937725395004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914386137229) (lf 1080971124227833896) (lf 9002947946860493013028) (lf 103914386137229)) (node (lf 32439015923739) (lf 9150404808059149271080) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 122608163454984) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020102025499227619388) (lf 882782497342062600) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 100617059377319) (lf 117660831105076) (lf 936849882931986480) (lf 100617059377319)) (node (lf 1614019) (lf 7822257251347178405932) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 860288693830090772) (lf 1908965) (lf 1908965)) (node (lf 3482023) (lf 882808885621522440) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 3211601) (lf 9003001976861882023948) (lf 11476770955)) (node (lf 12684992683) (lf 1135026965952036954) (lf 7748569363040101335100) (lf 12684992683)) (node (lf 16175079633) (lf 123151745384500) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 105015708942384) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 119859854393379) (lf 8560036937906308562980) (lf 1237015)) (node (lf 33538661720085) (lf 8043735265026314502172) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 1080987063388209228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 990899682979577924) (lf 16712130775) (lf 16712130775))) (node (node (lf 10551960966120767406094) (lf 94568939372588) (lf 7674674288259443916838) (lf 10551960966120767406094)) (node (lf 9224227824150620029098) (lf 1134999473396236328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 127558314950664) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 990873288056143880) (lf 1056879) (lf 1056879))) (node (node (lf 31338833174565) (lf 963877534855512118) (lf 1098986069003108400) (lf 31338833174565)) (node (lf 6912860231) (lf 1080958476085739564) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 1044957719029415956) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 945864778902454280) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 7231862344203410636812) (lf 1335431)) (node (lf 101716168335525) (lf 1008913531397734458) (lf 9002893911361545863218) (lf 101716168335525)) (node (lf 1663051) (lf 819750793317351470) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1004413778584485924) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301985295) (lf 3408225) (lf 828743699055116308) (lf 5301985295)) (node (lf 855780147877691534) (lf 6420241642551826022428) (lf 9002920942854914785348) (lf 855780147877691534)) (node (lf 1744981) (lf 1135026961187029044) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 7305712384087305895972) (lf 10537361555)) (node (lf 135802102669479) (lf 8264916056523206393896) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 8265123247394833252438) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 1099000917913403462) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 837765199141748782) (lf 6936777505910978658346) (lf 1400995)) (node (lf 33538661785629) (lf 7822203208151649861676) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 1004410478438940684) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1044926379994693640) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 990868890009862156) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 138551552344140) (lf 8560172056890246201400) (lf 90068884532267570048622626)) (node (lf 51132458688581) (lf 963865983540887598) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943787) (lf 1004410480183771174) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 3482023) (lf 7231970434992514236436) (lf 5570453523)) (node (lf 63225878470707) (lf 8855220867485170778140) (lf 9002947965552190685254) (lf 63225878470707)) (node (lf 14295916741) (lf 981886979388571706) (lf 14295916741) (lf 14295916741)) (node (lf 66528306159701) (lf 1004413779926663224) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 51129237020685) (lf 878301994170105896) (lf 7305793448880598712356) (lf 51129237020685)) (node (lf 8120639541) (lf 92364211650600) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605901) (lf 122605478772744) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 1044956072647655516) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368103) (lf 1116988376039227438) (lf 7674737340853250474026) (lf 1368103)) (node (lf 3825606689) (lf 1116987273641361452) (lf 3825606689) (lf 3825606689)) (node (lf 1925283) (lf 1098955282677751820) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 127550328537096) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 7453367388276404027404) (lf 11208417415)) (node (lf 33538124898341) (lf 1135023667417153620) (lf 7748515319844572790844) (lf 33538124898341)) (node (lf 1712209) (lf 1080963973643681844) (lf 1712209) (lf 1712209)) (node (lf 138554573095084) (lf 882810541734133802) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 10182981046450943836164) (lf 3375485) (lf 9002947938064399990804) (lf 10182981046450943836164)) (node (lf 33538661834789) (lf 9297996768450533867548) (lf 9003056057440805912656) (lf 33538661834789)) (node (lf 134704470204565) (lf 1008922871206674508) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135043461982863588) (lf 1098983325056270396) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 846763051944411276) (lf 783720904101576748) (lf 765703199339659302) (lf 846763051944411276)) (node (lf 11585104750433446215706) (lf 8264979106917989695528) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103053766869) (lf 108864469516296) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599029) (lf 738671705165299720) (lf 16980599029) (lf 16980599029))) (node (node (lf 127005875314855) (lf 123158389325876) (lf 882808885621522480) (lf 127005875314855)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 882810540257738772) (lf 2007269) (lf 2007269)) (node (lf 3178765) (lf 990895278289027080) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11476885643) (lf 3277139) (lf 7231862348601457147924) (lf 11476885643)) (node (lf 11611185293) (lf 1117015865977405536) (lf 8117513251714218213436) (lf 11611185293)) (node (lf 102158438020456222141603906) (lf 116553870327860) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323209296) (lf 107764957872176) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1499287) (lf 783715955829489692) (lf 7231889378995314442276) (lf 1499287)) (node (lf 93091568025196665124454420) (lf 8043744272225569259548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711950551) (lf 1135043453861691468) (lf 16711950551) (lf 16711950551)) (node (lf 16577781975) (lf 1044942872669577284) (lf 16577781975) (lf 16577781975))) (node (node (lf 1826971) (lf 963864889196724268) (lf 7674692302657953431590) (lf 1826971)) (node (lf 1548349) (lf 9150539916047970631720) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 860268902083624972) (lf 778319) (lf 778319)) (node (lf 974959) (lf 765702099425329160) (lf 974959) (lf 974959))) (node (node (lf 26940786663433) (lf 1008913531129298998) (lf 936859778536783920) (lf 26940786663433)) (node (lf 56630687883271) (lf 8043735273822407524396) (lf 56630687883271) (lf 56630687883271)) (node (lf 16577781959) (lf 860278799299035172) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1044946171204288520) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 1098993765584617480) (lf 155655)) (node (lf 31339370061861) (lf 1135014320695902262) (lf 990906273405468720) (lf 31339370061861)) (node (lf 5436399685) (lf 8265105209906579554348) (lf 5436399685) (lf 5436399685)) (node (lf 66528037642343) (lf 860285396368900132) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 9002749779680795328532) (lf 9887652997285959254020)) (node (lf 26941189349391) (lf 6346436651858344083484) (lf 9003056046445689634876) (lf 26941189349391)) (node (lf 133605361361107) (lf 981901273039798324) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194345) (lf 122609640030256) (lf 16175194345) (lf 16175194345))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 828752495148138532) (lf 14429642887)) (node (lf 65424767508531) (lf 9150593952646429409308) (lf 65424767508531) (lf 65424767508531)) (node (lf 2040021) (lf 1080981565829988430) (lf 2040021) (lf 2040021)) (node (lf 70926621122665) (lf 909835989198389318) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1826959) (lf 1008913530458210348) (lf 9002893904764476096550) (lf 1826959)) (node (lf 33539064504365) (lf 8265123222106065813544) (lf 33539064504365) (lf 33539064504365)) (node (lf 12987084341976450695248) (lf 1004393985764278284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 882795691481792520) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3162419) (lf 765688905688498188) (lf 1335443)) (node (lf 1044936279962468516) (lf 1135014320964337722) (lf 7231970454783723536440) (lf 1044936279962468516)) (node (lf 50032947060747) (lf 1008901980485484590) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117024664621465768) (lf 1044957720103157796) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11745222791) (lf 3539297) (lf 1098959680723877908) (lf 11745222791)) (node (lf 3288719405) (lf 7822194192156302082076) (lf 8560235113882099269700) (lf 3288719405)) (node (lf 46734814781461) (lf 1135043453861691444) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 1004418177570586674) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 7231952429390097743908) (lf 14698111123)) (node (lf 9076653869361651925158) (lf 6862972514117985091624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 9298167939321234718810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018089) (lf 1098989372571549770) (lf 17249018089) (lf 17249018089))) (node (node (lf 88255274414894044227608610) (lf 107214061289518) (lf 7231970447087142141994) (lf 88255274414894044227608610)) (node (lf 139100905906333) (lf 9150368781461153497132) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892581) (lf 1004417075508805644) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 891806189405683720) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 7674674273965792755724) (lf 13221601413)) (node (lf 102815948431499) (lf 123156241842254) (lf 9002902921859335503928) (lf 102815948431499)) (node (lf 51132727140365) (lf 8043735274921919152174) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175161517) (lf 1004423674323501094) (lf 16175161517) (lf 16175161517))) (node (node (lf 12013723795) (lf 3309941) (lf 7674728321559367811092) (lf 12013723795)) (node (lf 133602945163411) (lf 85767141883932) (lf 9003002008747719229510) (lf 133602945163411)) (node (lf 117112149942421) (lf 9150593969139103825978) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 1098983324787834936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 954870334661230632) (lf 7674737337554715590692) (lf 85837127663781805736280084)) (node (lf 16711622839) (lf 1080956277062271016) (lf 16711622839) (lf 16711622839)) (node (lf 53332555767837) (lf 105014769303560) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 1099005860212703327) (lf 16846250203) (lf 16846250203))) (node (node (lf 30239724199943) (lf 102265520603188) (lf 828760191729549360) (lf 30239724199943)) (node (lf 1441222253529661472) (lf 7822239236948668891180) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1876069) (lf 1004393986301149204) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 846777889042399240) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1188972292462395396) (lf 3391821) (lf 8560181039900245147660) (lf 1188972292462395396)) (node (lf 33538393350157) (lf 1080981571400237142) (lf 7748524327043827548220) (lf 33538393350157)) (node (lf 7583965263) (lf 1080966172666970164) (lf 7583965263) (lf 7583965263)) (node (lf 7449927759) (lf 945860936517435434) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537312403) (lf 3539325) (lf 9003056024455457079316) (lf 10537312403)) (node (lf 64324987412501) (lf 1008892084881031196) (lf 64324987412501) (lf 64324987412501)) (node (lf 12617996332616565440534) (lf 1008923970718318668) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2023543) (lf 909834889686761540) (lf 2023543) (lf 2023543))) (node (node (lf 270363) (lf 107213926858796) (lf 936839987327270950) (lf 270363)) (node (lf 138001394393259) (lf 1008898681950797864) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053717661) (lf 115461539381256) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050813) (lf 828743699054886920) (lf 17249050813) (lf 17249050813))) (node (node (lf 6715398561535624495238) (lf 138549404860468) (lf 1098981670956531760) (lf 6715398561535624495238)) (node (lf 125358554259650) (lf 1008900880974053420) (lf 125358554259650) (lf 125358554259650)) (node (lf 15369543845) (lf 1004413777510744084) (lf 15369543845) (lf 15369543845)) (node (lf 3178773) (lf 936856480001851400) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 6051198665889813790732) (lf 1106053)) (node (lf 57728185999397) (lf 107214866595898) (lf 1098999263142838320) (lf 57728185999397)) (node (lf 5436399625) (lf 8265123224305089069100) (lf 5436399625) (lf 5436399625)) (node (lf 7584161833) (lf 860290893927120932) (lf 7584161833) (lf 7584161833))) (node (node (lf 11610988683) (lf 3359067) (lf 9002758786880050085908) (lf 11610988683)) (node (lf 61026049810471) (lf 6862945485923151052828) (lf 8117459212916736180292) (lf 61026049810471)) (node (lf 120410953375891) (lf 1135023662652096564) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175145169) (lf 134155384815664) (lf 16175145169) (lf 16175145169))) (node (node (lf 1515671) (lf 107212853313564) (lf 936838887815643172) (lf 1515671)) (node (lf 11437512781245968695334) (lf 6715389554328785485864) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 51133398278219) (lf 1080987063388209230) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 1004418178912763974) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 794657) (lf 1116999921515298860) (lf 9002956955159259398182) (lf 794657)) (node (lf 68723570860061) (lf 9150666016837537234984) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450596896) (lf 1004400582834143244) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 990882084149297160) (lf 2056431) (lf 2056431)))) (node (node (node (lf 872488965) (lf 3375413) (lf 7674611223571009454092) (lf 872488965)) (node (lf 1400875) (lf 119857706909772) (lf 8560136028093227171896) (lf 1400875)) (node (lf 128657491845314) (lf 6863008546213539004462) (lf 128657491845314) (lf 128657491845314)) (node (lf 8255266859) (lf 860285396503117862) (lf 8255266859) (lf 8255266859))) (node (node (lf 13959807116) (lf 3342691) (lf 7674647256766074994708) (lf 13959807116)) (node (lf 3288703017) (lf 9150359765465805717532) (lf 9003056050843736145988) (lf 3288703017)) (node (lf 64327672045589) (lf 1008906378532192310) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 774711499381112872) (lf 9002839860469435924516) (lf 8043618171440365453450)) (node (lf 1515577) (lf 8264925063722461151272) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 127556167467103) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 1098992671106433104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 95119098552453) (lf 963877534318641198) (lf 8560136020396645777450) (lf 95119098552453)) (node (lf 1135011022429847708) (lf 94563100688428) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 990896930777956364) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 1098971775351734280) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 882795696851353733) (lf 3506497) (lf 7305757406889440149516) (lf 882795696851353733)) (node (lf 8633859947400709554314) (lf 138551552344142) (lf 8560226100085774745656) (lf 8633859947400709554314)) (node (lf 12249052440094493409292) (lf 9298113871936450363438) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517037) (lf 1099000915765919782) (lf 16980517037) (lf 16980517037))) (node (node (lf 14161436819) (lf 3424633) (lf 9002893894868871446548) (lf 14161436819)) (node (lf 1089971177395601554) (lf 1080949679992504348) (lf 9002947967751213940810) (lf 1089971177395601554)) (node (lf 14832803989) (lf 119852807864396) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028083) (lf 1004411581171810364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86322065875085) (lf 1008898686447255592) (lf 8560199067492894195748) (lf 86322065875085)) (node (lf 33539064487979) (lf 7896026211044618059816) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 122607492284424) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072701) (lf 765688905285599240) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952419553314) (lf 10939383860) (lf 882806686598234160) (lf 88859811120685952419553314)) (node (lf 581699) (lf 8855256905078282829868) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 122605479002132) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 945857082320945160) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033517067) (lf 3440975) (lf 7748569336651822268428) (lf 5033517067)) (node (lf 95119232770189) (lf 1008926176385433690) (lf 7748542341442337062972) (lf 95119232770189)) (node (lf 62128917192781) (lf 116553870311476) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1098983323848310826) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 3506559) (lf 7231871364596804927524) (lf 14295408773)) (node (lf 31339638464533) (lf 954848888547295260) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577650899) (lf 1080983764853276748) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 1004417079266902084) (lf 7986667575) (lf 7986667575))) (node (node (lf 221207) (lf 878304193461829676) (lf 6936804525309719674918) (lf 221207)) (node (lf 138001260109979) (lf 954855485617061928) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520860) (lf 122610311200776) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980353213) (lf 909808493555515400) (lf 16980353213) (lf 16980353213))) (node (node (lf 8486322024707295297670) (lf 107214598144054) (lf 945863679390810160) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 954857684640317484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1098986069003108360) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 738667307924226060) (lf 1597573)) (node (lf 57727649128457) (lf 981886984287633466) (lf 8560136024794692288562) (lf 57727649128457)) (node (lf 7046995977) (lf 9298167914032467279916) (lf 7046995977) (lf 7046995977)) (node (lf 132506789404841) (lf 891817740586237988) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 774704907278172292) (lf 3539291) (lf 8117333085738890510356) (lf 774704907278172292)) (node (lf 96218744414351) (lf 8855193845887406506012) (lf 7748542345840383574084) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1117010363385823284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 981870486713819164) (lf 6789203550022498926628) (lf 3959660571)) (node (lf 101717107957927) (lf 7822194198753371848744) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 8043744303011894837332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130805) (lf 1044957722384859206) (lf 16712130805) (lf 16712130805))) (node (node (lf 417827) (lf 107214061076526) (lf 990885382684278826) (lf 417827)) (node (lf 4094009373) (lf 6862972516317008347180) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 1004406080392364044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023647) (lf 828753594659684360) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 882782497342357516) (lf 1409392645)) (node (lf 32438747488267) (lf 131952334995532) (lf 7674728341350577111096) (lf 32438747488267)) (node (lf 44535388921925) (lf 8855274920576303972398) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925323) (lf 860290894061338662) (lf 1925323) (lf 1925323))) (node (node (lf 3422724115) (lf 3408241) (lf 7305739396888977145876) (lf 3422724115)) (node (lf 1466419) (lf 783712102170083356) (lf 9002920943954426413126) (lf 1466419)) (node (lf 12544308438262509879316) (lf 9150539923744552026166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 1004410481391730744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 33537319477269) (lf 92369915904040) (lf 8117414159328276348964) (lf 33537319477269)) (node (lf 3825655849) (lf 819747494782468136) (lf 3825655849) (lf 3825655849)) (node (lf 51133398294605) (lf 122604941836296) (lf 51133398294605) (lf 51133398294605)) (node (lf 8255135803) (lf 1098993770618060882) (lf 8255135803) (lf 8255135803))) (node (node (lf 8412490009117514285188) (lf 1008913530592428078) (lf 8117450191423830261802) (lf 8412490009117514285188)) (node (lf 1564855) (lf 981879282806980652) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1044912086343999500) (lf 1892515) (lf 1892515)) (node (lf 1056865) (lf 108856349163528) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 8560136003903971360780) (lf 4765048839)) (node (lf 26941055131685) (lf 1008922877850550356) (lf 7305793462074738245692) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 837769590141796404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957100675244) (lf 1004403883382341674) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 46731190509573) (lf 3187075) (lf 7748542319452104507412) (lf 46731190509573)) (node (lf 31339638579237) (lf 837755297698627612) (lf 9003002010946742485066) (lf 31339638579237)) (node (lf 134705007206597) (lf 138546787237964) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 1004418178241675324) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572181645) (lf 1116999921246863400) (lf 8560235096289913225252) (lf 121506572181645)) (node (lf 67623924949035) (lf 9297978760649094119464) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890978005) (lf 107764957872136) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 891789696731021320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96218610196615) (lf 119857706909748) (lf 945857082320945200) (lf 96218610196615)) (node (lf 1630403) (lf 8043618180232095678508) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1004403881905946644) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 891816085010481160) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3162451) (lf 738671705970737172) (lf 13624254603)) (node (lf 11611234445) (lf 1080987066810892384) (lf 8117504244514963456060) (lf 11611234445)) (node (lf 16107962577) (lf 131948912148532) (lf 16107962577) (lf 16107962577)) (node (lf 1080995317913796782) (lf 105015977410608) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838921751) (lf 756694358065217564) (lf 765702099828031524) (lf 5838921751)) (node (lf 64325524299813) (lf 8265096193911231774748) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101255893) (lf 1117015860944044108) (lf 15101255893) (lf 15101255893)) (node (lf 16712130743) (lf 990899676537126980) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269911) (lf 107213927071788) (lf 8560118003799113007142) (lf 1269911)) (node (lf 9224227824150620029082) (lf 7896161319033439420456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 134153237331976) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1044916484389896200) (lf 1056863) (lf 1056863))) (node (node (lf 22542605918217) (lf 981884785264377910) (lf 936857579513495600) (lf 22542605918217)) (node (lf 5302181895) (lf 1116987273641574444) (lf 5302181895) (lf 5302181895)) (node (lf 15638257831) (lf 1098983322371915796) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 990900775847247880) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 7305649320498383061004) (lf 1597575)) (node (lf 128104447402149) (lf 1080966176089964602) (lf 9002902918560800620594) (lf 128104447402149)) (node (lf 50033081294923) (lf 837765192095268910) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 1004417077119418404) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1171595) (lf 3440993) (lf 846758097833033748) (lf 1171595)) (node (lf 1071961176664260774) (lf 774704901304713244) (lf 8117504248913009967172) (lf 1071961176664260774)) (node (lf 51132995625029) (lf 1080987063388209204) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896979) (lf 909832140035276850) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 7674647265562168016932) (lf 10537361547)) (node (lf 100617327796375) (lf 8855211866882985787432) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 9298140915524447191126) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 1004417079669555274) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1466531) (lf 878304193596047406) (lf 6936804527508742930474) (lf 1466531)) (node (lf 68723570810909) (lf 7895990184446622285868) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 891817738975625228) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 1098969576328445960) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 6936777489418304241676) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 116561319460942) (lf 9002893914660080746552) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 981880382318805038) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 1004411579695415334) (lf 16846250187) (lf 16846250187))) (node (node (lf 10134659219) (lf 3506545) (lf 8560136008302017871892) (lf 10134659219)) (node (lf 92487031301390908245950482) (lf 9297942725255005323292) (lf 8117513257211776352326) (lf 92487031301390908245950482)) (node (lf 16443416787) (lf 1008908577555447866) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867109) (lf 945860937456959544) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 51131384569877) (lf 837761900606865448) (lf 7674728330355460833316) (lf 51131384569877)) (node (lf 8120639529) (lf 954855485616848936) (lf 8120639529) (lf 8120639529)) (node (lf 51133398229021) (lf 105014366601224) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 1044957723861254236) (lf 16980599003) (lf 16980599003))) (node (node (lf 30239724216359) (lf 1116999921649516590) (lf 8560181056392919564330) (lf 30239724216359)) (node (lf 8657510449) (lf 1135001672419278892) (lf 8657510449) (lf 8657510449)) (node (lf 1990851) (lf 1099000914021089292) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 134148203610120) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 7674728317161321299980) (lf 13355901063)) (node (lf 24741897609229) (lf 981902372551442467) (lf 8117450201319434911804) (lf 24741897609229)) (node (lf 5436465229) (lf 1116992771199516724) (lf 5436465229) (lf 5436465229)) (node (lf 1957999) (lf 1004410480452206634) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553156114) (lf 3391869) (lf 8117513229723985657876) (lf 10182981059645553156114)) (node (lf 33538661834773) (lf 85767142080540) (lf 9003002015344788996178) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 1080980466318344268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863572) (lf 1099000917242314812) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 990878240020267148) (lf 878297596391964716) (lf 6936741474914936373286) (lf 990878240020267148)) (node (lf 103916399648939) (lf 8855274917277769089064) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 122608834625544) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599005) (lf 747678904554258440) (lf 16980599005) (lf 16980599005))) (node (node (lf 127004935774343) (lf 131952334995508) (lf 909830483788398640) (lf 127004935774343)) (node (lf 5704884293) (lf 9297996777246626889772) (lf 5704884293) (lf 5704884293)) (node (lf 1876165) (lf 1004410478975811604) (lf 1876165) (lf 1876165)) (node (lf 3244301) (lf 1044938474622779400) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624500363) (lf 3293523) (lf 7305649324896429572116) (lf 13624500363)) (node (lf 12684992653) (lf 1135030264486920288) (lf 8560235109484052758588) (lf 12684992653)) (node (lf 102157552558725185994768402) (lf 123151745400884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488242360368) (lf 122608700391472) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1761431) (lf 878297595318222876) (lf 7305676355290286866468) (lf 1761431)) (node (lf 93091568025198314593222676) (lf 8265105201110486532124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843415) (lf 963886874261880910) (lf 1843415) (lf 1843415)) (node (lf 16577781943) (lf 1044957722250641476) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237135) (lf 963877534184423468) (lf 8560136018197622521894) (lf 1237135)) (node (lf 4094124085) (lf 9298113868637915480104) (lf 4094124085) (lf 4094124085)) (node (lf 1843423) (lf 1004384090159480844) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 90163174998024) (lf 974943) (lf 974943))) (node (node (lf 57727649128487) (lf 1080963977066709046) (lf 945866977925742640) (lf 57727649128487)) (node (lf 126458200121538) (lf 8265096202707324796972) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781927) (lf 1004393987374891044) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 1098989367538040840) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 1044956066809085960) (lf 155659)) (node (lf 26940786647049) (lf 102265520750650) (lf 1044949469739221040) (lf 26940786647049)) (node (lf 7047012421) (lf 8855401020266358947884) (lf 7047012421) (lf 7047012421)) (node (lf 8121032807) (lf 1004400584444756004) (lf 8121032807) (lf 8121032807))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 6936723450620822208532) (lf 9887797121270128132100)) (node (lf 61026184060971) (lf 6420223628153316507676) (lf 7453376426261984362564) (lf 61026184060971)) (node (lf 120410819158163) (lf 1008922871206674484) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194321) (lf 127556167467056) (lf 16175194321) (lf 16175194321))) (node (node (lf 14429905047) (lf 837759151358033948) (lf 846766893926055972) (lf 14429905047)) (node (lf 65424767508519) (lf 9298167905236374257692) (lf 65424767508519) (lf 65424767508519)) (node (lf 2040033) (lf 1117010363385823310) (lf 2040033) (lf 2040033)) (node (lf 66528306077753) (lf 1004413780866187334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 999903581216882830) (lf 1080958479508570156) (lf 8560199068592405823526) (lf 999903581216882830)) (node (lf 33539064504349) (lf 8855446054063609479208) (lf 33539064504349) (lf 33539064504349)) (node (lf 12986944728738600452128) (lf 860280996711710732) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 891802890870751240) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3195187) (lf 6936741460621285212172) (lf 1597587)) (node (lf 127554691580068) (lf 13086867532) (lf 7305757431078695960632) (lf 127554691580068)) (node (lf 99739700883462732043010058) (lf 1080959575597154350) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621449384) (lf 1098983323445657636) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 14026924173) (lf 3162467) (lf 6936777493816350752788) (lf 14026924173)) (node (lf 3288719401) (lf 7895981168451274506268) (lf 9002956971651933814852) (lf 3288719401)) (node (lf 64327135158293) (lf 7822257256844736544822) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 990896933328093234) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 7674674287159932289060) (lf 12550627467)) (node (lf 9076653869361651925142) (lf 783718699239850024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 9150666047623862812768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185273) (lf 1099000918181838922) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274378863047984037892) (lf 954858789453594670) (lf 7305757423382114566186) (lf 88255274378863047984037892)) (node (lf 103916332482716) (lf 9297942734051098345516) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925349) (lf 945860934504169484) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 936842186350477320) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 8117396131735627300876) (lf 11074183301)) (node (lf 102816082649227) (lf 123158389325902) (lf 7674755362948341383224) (lf 102816082649227)) (node (lf 51132458639373) (lf 8265096203806836424750) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980467885) (lf 1044940128051331110) (lf 16980467885) (lf 16980467885))) (node (node (lf 14161207443) (lf 3252619) (lf 7748515297854340235284) (lf 14161207443)) (node (lf 133603213598867) (lf 954848888547082268) (lf 9003056051943247773766) (lf 133603213598867)) (node (lf 134704470319253) (lf 9298167921729048674362) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187077582389300) (lf 1099000916973879352) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85837127663781805736280076) (lf 963877533915988008) (lf 8560181053094384680996) (lf 85837127663781805736280076)) (node (lf 16711622825) (lf 1116985074618105896) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057741) (lf 12818186248) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 1099005867393450088) (lf 16846250171) (lf 16846250171))) (node (node (lf 56628540203047) (lf 107214866432052) (lf 846774590507466800) (lf 56628540203047)) (node (lf 1441222253261226016) (lf 7896026213243641315372) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7852597349) (lf 860280997248581652) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 882806686598234120) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1138699) (lf 3539277) (lf 9002902897670079692812) (lf 1138699)) (node (lf 33538124849165) (lf 1117010368419266646) (lf 8560181066288524214332) (lf 33538124849165)) (node (lf 62128917192783) (lf 1116994970222805044) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 1004418177033715754) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408787) (lf 3359103) (lf 747687701318516772) (lf 14295408787)) (node (lf 33538930286629) (lf 1080949679992700956) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248672278) (lf 1080981565829988428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 909834883244310596) (lf 8121147495) (lf 8121147495))) (node (node (lf 270359) (lf 819749701120606252) (lf 1044926379994775590) (lf 270359)) (node (lf 138001394393243) (lf 1080956277062467624) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 115455096930312) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549853) (lf 846758097832804360) (lf 16980549853) (lf 16980549853))) (node (node (lf 8486322024707362447522) (lf 138551552344116) (lf 891820483057057840) (lf 8486322024707362447522)) (node (lf 116561454579844) (lf 1080958476085723180) (lf 116561454579844) (lf 116561454579844)) (node (lf 1892455) (lf 936853735786283028) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 945863679390810120) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 6936642381429482881036) (lf 1138821)) (node (lf 57727112224777) (lf 954865386523361338) (lf 6936804531906789441586) (lf 57727112224777)) (node (lf 7047012361) (lf 9150566939844758159404) (lf 7047012361) (lf 7047012361)) (node (lf 8121032745) (lf 1004406082002976804) (lf 8121032745) (lf 8121032745))) (node (node (lf 10537246853) (lf 3391835) (lf 6936741465019331723284) (lf 10537246853)) (node (lf 11142328842871013457934) (lf 756690504405811228) (lf 8560181070686570725444) (lf 11142328842871013457934)) (node (lf 133605361344659) (lf 981902372551442484) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952529) (lf 1004403883919212594) (lf 17248952529) (lf 17248952529))) (node (node (lf 1515669) (lf 107212853329948) (lf 990882084149395492) (lf 1515669)) (node (lf 11437512781245968695318) (lf 6862963506918730334248) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 67626206978123) (lf 1117015860944044110) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872496543863466164280) (lf 990900782491205702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 303139) (lf 1135001675037114412) (lf 846770192460939306) (lf 303139)) (node (lf 4094074925) (lf 9298275998224501112872) (lf 4094074925) (lf 4094074925)) (node (lf 15101305041) (lf 860288693293219852) (lf 15101305041) (lf 15101305041)) (node (lf 2056415) (lf 1044925280483049480) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 8117333081340843999244) (lf 1409359877)) (node (lf 32438747504683) (lf 119859854393420) (lf 9002857885863061717048) (lf 32438747504683)) (node (lf 119860392116362) (lf 7822239238048180518958) (lf 119860392116362) (lf 119860392116362)) (node (lf 7181262891) (lf 1004400584578973734) (lf 7181262891) (lf 7181262891))) (node (node (lf 1704078) (lf 3211625) (lf 8560090972305744085012) (lf 1704078)) (node (lf 7583703085) (lf 9297933718055750565916) (lf 7748542346939895201862) (lf 7583703085)) (node (lf 64327135043605) (lf 1116992771199696950) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 878296496611885096) (lf 7231970443788607258660) (lf 1286173)) (node (lf 3825655861) (lf 8855220874082240544808) (lf 3825655861) (lf 3825655861)) (node (lf 53332555817037) (lf 134153237332063) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056315) (lf 990907379560972370) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 981880387217866798) (lf 9002857878166480322602) (lf 125905692598437)) (node (lf 1135011022429847708) (lf 94563234906156) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925351) (lf 990868890211549196) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 101158828245000) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1105927) (lf 3522881) (lf 7674692288364302270476) (lf 1105927)) (node (lf 8633913990596238000266) (lf 963886881576763476) (lf 9002947957855609290808) (lf 8633913990596238000266)) (node (lf 44535523139655) (lf 8855446057362144362542) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980418733) (lf 105014769352746) (lf 16980418733) (lf 16980418733))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7674737328758622568468) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 1116978477548339228) (lf 8117513259410799607882) (lf 1089973376418857106)) (node (lf 16443416773) (lf 123151745400908) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320661) (lf 1004413780195098684) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 103914386186381) (lf 1008913530189774888) (lf 8117504231320823922724) (lf 103914386186381)) (node (lf 67624059232307) (lf 8264961092519480180776) (lf 67624059232307) (lf 67624059232307)) (node (lf 51132995575837) (lf 105015708942344) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329235005) (lf 828739301008310280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88859811084653856798556166) (lf 13086867508) (lf 891813885987192880) (lf 88859811084653856798556166)) (node (lf 614467) (lf 9150404810258172526636) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 860285395295158292) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1044936275599491080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597722763) (lf 3457359) (lf 9002947933666353479692) (lf 9597722763)) (node (lf 11611234469) (lf 1080983770423492698) (lf 8117477222917199183932) (lf 11611234469)) (node (lf 7584096337) (lf 117653516156980) (lf 7584096337) (lf 7584096337)) (node (lf 16175194287) (lf 1099000916034355242) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 3539327) (lf 7453232293481722200100) (lf 117108525670533)) (node (lf 64325255864357) (lf 981870486714171420) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650887) (lf 1117012562409111628) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 945863686705791044) (lf 16712130803) (lf 16712130803))) (node (node (lf 188431) (lf 94568939356204) (lf 7231952430489609371686) (lf 188431)) (node (lf 138001260044443) (lf 1008898681950814248) (lf 138001260044443) (lf 138001260044443)) (node (lf 1135028616763703452) (lf 127556167467016) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345000124) (lf 936830091722391560) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 107214598160438) (lf 990899676335603760) (lf 1384489)) (node (lf 1630279) (lf 963864884029276204) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 990896931314827284) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 909835981346619400) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 6789140486433576091660) (lf 1138823)) (node (lf 57728185999369) (lf 981891933633462330) (lf 9002857882564526833714) (lf 57728185999369)) (node (lf 7047094281) (lf 9150666019036560490540) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803301) (lf 1004411579561197604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3318163) (lf 9002776801278559600660) (lf 1171471)) (node (lf 131403384971431) (lf 9150341751067296202780) (lf 8117477227315245695044) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 1008926169741606964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 1004410480989077554) (lf 8255348851) (lf 8255348851))) (node (node (lf 6107144219) (lf 981891931620196380) (lf 6936777502612443775012) (lf 6107144219)) (node (lf 135802102669491) (lf 7895981175048344272936) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 8265123246295321624660) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554745) (lf 1098987173548294214) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351843) (lf 819750800632234030) (lf 1044928579018031146) (lf 1351843)) (node (lf 8389107757) (lf 783720898263105580) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 882810539720867852) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 846767993437601800) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 909804095509233676) (lf 2483134469)) (node (lf 58827831894059) (lf 131954482479180) (lf 7748515317645549535288) (lf 58827831894059)) (node (lf 51132727140427) (lf 9297996778346138517550) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925291) (lf 1004406082137194534) (lf 1925291) (lf 1925291))) (node (node (lf 5570207763) (lf 3441009) (lf 7748461254658811691028) (lf 5570207763)) (node (lf 32439284441139) (lf 783712102304301084) (lf 7748569368537659473990) (lf 32439284441139)) (node (lf 12544308438262509764628) (lf 9150593966940080570422) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 891817741928415288) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521685) (lf 107213658423336) (lf 8560136017098110894116) (lf 51129505521685)) (node (lf 8120639543) (lf 837761893560385576) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605909) (lf 105013292728328) (lf 68725718605909) (lf 68725718605909)) (node (lf 114248065300118170422165562) (lf 1098993765584724050) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1026913085091496068) (lf 1080959579020197934) (lf 8560172049193664806954) (lf 1026913085091496068)) (node (lf 1564847) (lf 1008900880973856812) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1044957718492545036) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 114354578391048) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9002857861673805905932) (lf 11208351879)) (node (lf 33538393350187) (lf 1080980471888609364) (lf 7453367414664683094076) (lf 33538393350187)) (node (lf 100949364644900102929465358) (lf 954863182198259764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573144236) (lf 860290894329774122) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 46732801187861) (lf 3219847) (lf 9002920916466635718676) (lf 46732801187861)) (node (lf 31339638579221) (lf 8264979100320919928860) (lf 9002956978249003581520) (lf 31339638579221)) (node (lf 121510330671253) (lf 963886874261880908) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 990896933999181884) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121508719730837) (lf 1134999476013858856) (lf 9003001990056021557284) (lf 121508719730837)) (node (lf 11584825526706189451290) (lf 837761894768394280) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103322218715) (lf 107758515421192) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227422780) (lf 990868890009567240) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 127005338443943) (lf 119859854393396) (lf 1044936275599491120) (lf 127005338443943)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 860290892853379092) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 936852081955274760) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11476787339) (lf 3195219) (lf 6567779561946705330196) (lf 11476787339)) (node (lf 103915460010125) (lf 1080987068958376032) (lf 8560226102284798001212) (lf 103915460010125)) (node (lf 1728595) (lf 136347495530548) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 103360468844592) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 774708756574732316) (lf 6789167521225479897124) (lf 1237139)) (node (lf 64325524299797) (lf 8855392004271011168284) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711868629) (lf 1135030259721961548) (lf 16711868629) (lf 16711868629)) (node (lf 16577880279) (lf 1004423676336767044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269903) (lf 954857689941966892) (lf 9002839861568947552294) (lf 1269903)) (node (lf 9224227824150619963546) (lf 8265096200508301541416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 134148203995144) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 1098959680723648520) (lf 1007735) (lf 1007735))) (node (node (lf 57727112241189) (lf 981891933365026870) (lf 990900775847247920) (lf 57727112241189)) (node (lf 6912925767) (lf 1135001672419491884) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 1098959680724262932) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 1044943972181000200) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 8117306059743079727116) (lf 1204363)) (node (lf 128105521160359) (lf 1080971125435793466) (lf 8117477217419641045042) (lf 128105521160359)) (node (lf 58829174317131) (lf 95662612316206) (lf 58829174317131) (lf 58829174317131)) (node (lf 9150666052579048063144) (lf 945860936114782244) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171591) (lf 3473761) (lf 882786895388868628) (lf 1171591)) (node (lf 1071961176664260750) (lf 6715389547731715719196) (lf 8560226106682844512324) (lf 1071961176664260750)) (node (lf 64327672045651) (lf 1117015860944044084) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 1004413779524010034) (lf 8255332435) (lf 8255332435))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 8560090981101837107236) (lf 12550643867)) (node (lf 135801968418983) (lf 9150359772062875484200) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 8855446079352376918102) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114409) (lf 1004418179181199434) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 95668450983982) (lf 7305739408983605051434) (lf 1351717)) (node (lf 103916399599773) (lf 8043564137036567134252) (lf 103916399599773) (lf 103916399599773)) (node (lf 942183) (lf 1004411577950584844) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 93461709930504) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 6936804511016068513804) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 117653516173347) (lf 7674737348549831868472) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 1008901980485681198) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1004413778718703654) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3539313) (lf 9002857866071852417044) (lf 10403094675)) (node (lf 92487031319405306755432466) (lf 819740897712701468) (lf 8560235114981610897478) (lf 92487031319405306755432466)) (node (lf 14295916693) (lf 1008908577555464250) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867093) (lf 1004418177973239864) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 51131384569869) (lf 878304193193394216) (lf 8117450188125295378468) (lf 51131384569869)) (node (lf 11511308765289750364200) (lf 963862685005807656) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718605853) (lf 122606552645640) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 1098999268176199772) (lf 16980598971) (lf 16980598971))) (node (node (lf 30239321546759) (lf 1135002774548742190) (lf 8560226092389193351210) (lf 30239321546759)) (node (lf 1441184869865881632) (lf 6863008545114027376684) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1990819) (lf 860277698713649172) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 990889780730806280) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 7748515293456293724172) (lf 13356032135)) (node (lf 33538124898317) (lf 981902379597906006) (lf 8560172059089269456956) (lf 33538124898317)) (node (lf 53331750412365) (lf 102259682132020) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211023) (lf 891817740988891178) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 9002956945263654748180) (lf 10182981059645083369476)) (node (lf 64325524299827) (lf 954848888547278876) (lf 9003056058540317540434) (lf 64325524299827)) (node (lf 1761367) (lf 1117009263874179148) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498644) (lf 891820491177246788) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 990895282651873428) (lf 94561490010147) (lf 801731996492890150) (lf 990895282651873428)) (node (lf 103916399648923) (lf 9297996775047603634216) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 111063492804616) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598973) (lf 765693303332175880) (lf 16980598973) (lf 16980598973))) (node (node (lf 100617059360903) (lf 131954482479156) (lf 936852081955274800) (lf 100617059360903)) (node (lf 6778626117) (lf 94563235102764) (lf 6778626117) (lf 6778626117)) (node (lf 1876133) (lf 891817739512496148) (lf 1876133) (lf 1876133)) (node (lf 3260685) (lf 1098981670956531720) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155085) (lf 3342675) (lf 7674584206371291693076) (lf 1155085)) (node (lf 846771849111306380) (lf 1117024662070427760) (lf 9002956967253887303740) (lf 846771849111306380)) (node (lf 102158438002440724053245970) (lf 131948912164916) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323012656) (lf 108864469516336) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 12282159251) (lf 89620667072540) (lf 7674611236765148987428) (lf 12282159251)) (node (lf 1499191) (lf 9298122869240100470812) (lf 1499191) (lf 1499191)) (node (lf 2040023) (lf 1008922871206674510) (lf 2040023) (lf 2040023)) (node (lf 16577650871) (lf 1098986074036666436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564823) (lf 981879287706239020) (lf 9002857875967457067046) (lf 1564823)) (node (lf 4094124077) (lf 8265105207707556298792) (lf 4094124077) (lf 4094124077)) (node (lf 1827035) (lf 860277698176778252) (lf 1827035) (lf 1827035)) (node (lf 14093889000144529899614) (lf 801730896981164040) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 31338833174537) (lf 1080971125167358006) (lf 990902974870536240) (lf 31338833174537)) (node (lf 117661100425350) (lf 8855392013067104190508) (lf 117661100425350) (lf 117661100425350)) (node (lf 15503777959) (lf 860280998322323492) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 1044949469739221000) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 1098999263142838280) (lf 286739)) (node (lf 57727649128485) (lf 107214866579514) (lf 990907372917112880) (lf 57727649128485)) (node (lf 4765294601) (lf 9150548925446248644652) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642341) (lf 860288694903832612) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81000834017453136196747268) (lf 3424599) (lf 7231871355800711905300) (lf 81000834017453136196747268)) (node (lf 26941189316623) (lf 756690502795198492) (lf 7674737355146901635140) (lf 26941189316623)) (node (lf 133604958691475) (lf 1080980466318344244) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192074449) (lf 127558314950704) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416376981) (lf 878304192388087836) (lf 882795691481890852) (lf 12416376981)) (node (lf 30239992635415) (lf 6420241649148895789096) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475983060) (lf 1135024762163740750) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 936857586962661446) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 270365) (lf 1080971124496269356) (lf 8560226090190170095654) (lf 270365)) (node (lf 68723570860085) (lf 9150593959243499175976) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 105012756086796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 909817289648668680) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7158066364012550996100) (lf 3227955) (lf 7231889365801174908940) (lf 7158066364012550996100)) (node (lf 127555698237606) (lf 116561319460940) (lf 7453331383668640809016) (lf 127555698237606)) (node (lf 99740291233316286277107722) (lf 1116988373152989230) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925227) (lf 1099000915631702052) (lf 1925227) (lf 1925227))) (node (node (lf 1163404) (lf 3228003) (lf 7231925398996240449556) (lf 1163404)) (node (lf 62125695688745) (lf 8043555121041219354652) (lf 8560280149878373056580) (lf 62125695688745)) (node (lf 64327672045637) (lf 954863182198439990) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 1044940128856637490) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111115) (lf 774711497837576227) (lf 7748461263454904713252) (lf 14698111115)) (node (lf 9076653869361651826838) (lf 783718699374067752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 105012756471820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018041) (lf 1004418179583852624) (lf 17249018041) (lf 17249018041))) (node (node (lf 88255274414891845003001860) (lf 954870335063883822) (lf 7453331375972059414570) (lf 88255274414891845003001860)) (node (lf 138551150198956) (lf 819749693805723692) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990885) (lf 945832893937762316) (lf 1990885) (lf 1990885)) (node (lf 1056893) (lf 990885382684229640) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 8560117989505461846028) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 131954482479182) (lf 8117477220718175928376) (lf 6862972516324592599178)) (node (lf 12249052440094493458500) (lf 8855392014166615818286) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980517093) (lf 1044957720237375526) (lf 16980517093) (lf 16980517093))) (node (node (lf 12013756563) (lf 3375481) (lf 8117450179329202356244) (lf 12013756563)) (node (lf 837769598262853778) (lf 963856087936040988) (lf 7748569370736682729546) (lf 837769598262853778)) (node (lf 14832804037) (lf 116553870327884) (lf 14832804037) (lf 14832804037)) (node (lf 112434528969722038816768052) (lf 882810542942093372) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127663780156267462668) (lf 981877088682983464) (lf 9002902910864219226148) (lf 85837127663780156267462668)) (node (lf 136351858475176) (lf 1134999473396023336) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555702301) (lf 14965669896) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 666609712007053320) (lf 16846119099) (lf 16846119099))) (node (node (lf 56628003266567) (lf 10939367476) (lf 1098976173398310960) (lf 56628003266567)) (node (lf 1597507) (lf 8043600165833586163756) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1004396185324437524) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 891813885987192840) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885787659) (lf 3359055) (lf 7748542315054057996300) (lf 2885787659)) (node (lf 11068316686594672508940) (lf 1135024766928781398) (lf 9002902924058358759484) (lf 11068316686594672508940)) (node (lf 6510223437) (lf 1135009369000722484) (lf 6510223437) (lf 6510223437)) (node (lf 7449731119) (lf 990896932791222314) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312389) (lf 3383707) (lf 6789149506826970382372) (lf 10537312389)) (node (lf 33538930286613) (lf 1116978477548535836) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248573974) (lf 1135024762163740748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 270351) (lf 878301994438541356) (lf 6789203551122010554406) (lf 270351)) (node (lf 102816351084699) (lf 1116985074618302504) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197329564) (lf 122609640030216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549821) (lf 882786895388639240) (lf 16980549821) (lf 16980549821))) (node (node (lf 8486285992611741450374) (lf 878304194132918326) (lf 909834881834975280) (lf 8486285992611741450374)) (node (lf 125357547602052) (lf 1116987273641558060) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 1004417076045676564) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 990899676335603720) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 6125057699778824273932) (lf 1204357)) (node (lf 31339370061833) (lf 954870335869190202) (lf 9002839868166017318962) (lf 31339370061833)) (node (lf 7047094341) (lf 8855446056262632734764) (lf 7047094341) (lf 7047094341)) (node (lf 108807751488355205487820840) (lf 882810541331480612) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11610988677) (lf 3473755) (lf 7231889370199221420052) (lf 11610988677)) (node (lf 11142328842871013425166) (lf 7822176177757792567324) (lf 9002902928456405270596) (lf 11142328842871013425166)) (node (lf 8929206034056162730178) (lf 1008923970718318644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141303419314385) (lf 860290894866645042) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12349259924) (lf 954870333855924252) (lf 1044925280483147812) (lf 12349259924)) (node (lf 11437512781245968597014) (lf 774711499985092648) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 67626072694859) (lf 1135030259721961550) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259417144) (lf 1004423676470984774) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 319523) (lf 1135014320024813612) (lf 882798990016774186) (lf 319523)) (node (lf 4094074909) (lf 783720896652492844) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 1004403881369075724) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 1098968476816801800) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 8560054939110678544396) (lf 2483101701)) (node (lf 32438613270539) (lf 123156241842252) (lf 7305793459875714990136) (lf 32438613270539)) (node (lf 128656485138570) (lf 9150404811357684154414) (lf 128656485138570) (lf 128656485138570)) (node (lf 1958123) (lf 860288695038050342) (lf 1958123) (lf 1958123))) (node (node (lf 1704076) (lf 3285391) (lf 9002812830075578630164) (lf 1704076)) (node (lf 7583703081) (lf 783712100559470620) (lf 8117477228414757322822) (lf 7583703081)) (node (lf 12544308438262509879364) (lf 1008906378532208694) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315699) (lf 1004406083345154104) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944730714125) (lf 783718705078321192) (lf 7305757420083579682852) (lf 15944730714125)) (node (lf 31339772813353) (lf 9150368779262130241576) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 105012755791880) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1044950575089516626) (lf 8389615707) (lf 8389615707))) (node (node (lf 774711505958748292) (lf 981891932828155950) (lf 7305793452179133595690) (lf 774711505958748292)) (node (lf 138551150084252) (lf 954857684640104492) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990887) (lf 1004423672578670604) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 103358119936008) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 7748479264659274694668) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 981901280086278228) (lf 8560235107285029503032) (lf 8633913991695749628042)) (node (lf 61028331806791) (lf 9150593962542034059310) (lf 61028331806791) (lf 61028331806791)) (node (lf 138554573144292) (lf 860285396771553322) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1220629) (lf 3506553) (lf 8560181044298291658772) (lf 1220629)) (node (lf 8929061901273685835922) (lf 1134992876326256668) (lf 9002956974950468698186) (lf 8929061901273685835922)) (node (lf 14295802005) (lf 131948912164940) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576213) (lf 1004417078730031164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 1080956280485314600) (lf 8560226089090658467876) (lf 121506572230797)) (node (lf 67624059232299) (lf 8855256902879259574312) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556701) (lf 122607894986760) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619420) (lf 846753699786227720) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88859811120682653817520134) (lf 116561319460916) (lf 909828284765110320) (lf 88859811120682653817520134)) (node (lf 680003) (lf 9297978762848117375020) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1004400583371014164) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1098979471933243400) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10403029131) (lf 3490127) (lf 9002956940865608237068) (lf 10403029131)) (node (lf 103915460059277) (lf 1117012567442522202) (lf 9002920938456868274236) (lf 103915460059277)) (node (lf 12396716473473078771788) (lf 119852807847988) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16040943791) (lf 105015306240048) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 13086654499) (lf 7674593222366639472676) (lf 954848892909928580)) (node (lf 64325255864341) (lf 1008892084881047580) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430036119) (lf 1135026961187029068) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 778263) (lf 107213927055404) (lf 7305739406784581795878) (lf 778263)) (node (lf 7010609527555859234970) (lf 1080956277062484008) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232471708) (lf 127550328922120) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056887) (lf 945837291111350280) (lf 1056887) (lf 1056887))) (node (node (lf 26940786663461) (lf 954870335600754742) (lf 1044942872669356080) (lf 26940786663461)) (node (lf 5839118407) (lf 1008900880974069804) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 1044940126843371540) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 936857579513495560) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 6936714439023520940044) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 1008908582051905594) (lf 8560172053591711318066) (lf 89464347826477860678582280)) (node (lf 1477237857751449668) (lf 9298276000423524368428) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 132506789388457) (lf 909832139095752740) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154239499) (lf 3375457) (lf 801722100888240148) (lf 3154239499)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 8560199085085080240196) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 1117012562409111604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 891817741525762098) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107389979) (lf 1008895937198424092) (lf 7231925407792333471780) (lf 6107389979)) (node (lf 101717107859607) (lf 8043555127638289121320) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 9298167936022699835476) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130793) (lf 1098987168514957382) (lf 16712130793) (lf 16712130793))) (node (node (lf 1368227) (lf 878301994572759086) (lf 6789203553321033809962) (lf 1368227)) (node (lf 8389107741) (lf 783720898397323308) (lf 8389107741) (lf 8389107741)) (node (lf 876645) (lf 882782499154460684) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 936839987327189000) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 945832893065068556) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 136352529055820) (lf 8117450199120411656248) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 95662746730542) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 882810541465698342) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 3457393) (lf 9002839851673342902292) (lf 5570224147)) (node (lf 32439284424723) (lf 7822203199355556839452) (lf 8560226107782356140102) (lf 32439284424723)) (node (lf 14832804051) (lf 9150666024534118629430) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867123) (lf 1004411580903374904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 33537050976269) (lf 819747502097350696) (lf 9002857874867945439268) (lf 33537050976269)) (node (lf 3825639465) (lf 92364077432872) (lf 3825639465) (lf 3825639465)) (node (lf 51133398294557) (lf 81370235961352) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 1099000918718709842) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026915284114751620) (lf 1080971124630487086) (lf 9002893906963499352106) (lf 1026915284114751620)) (node (lf 4094107697) (lf 1080958476085526572) (lf 4094107697) (lf 4094107697)) (node (lf 1925315) (lf 1098983321835044876) (lf 1925315) (lf 1925315)) (node (lf 17249050865) (lf 120952453464072) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 7305793435686459179020) (lf 13355835527)) (node (lf 26941055131661) (lf 1117009268907638868) (lf 7674728343549600366652) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 1008906378532012084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554170441900) (lf 1004406082405629994) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10182836931262867980292) (lf 3244411) (lf 8117504222524730900500) (lf 10182836931262867980292)) (node (lf 64325255864371) (lf 8855274910680699322396) (lf 9003002014245277368400) (lf 64325255864371)) (node (lf 134705007206549) (lf 981901273039798348) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298276040563618513108) (lf 1044957721713770556) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121508719730829) (lf 1135014319756378152) (lf 9003056033251550101540) (lf 121508719730829)) (node (lf 11585104750433446281242) (lf 7822257249148155150376) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890977949) (lf 122608700391432) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824769596) (lf 1044912086343319560) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 100616656707719) (lf 123156241842228) (lf 1098979471933243440) (lf 100616656707719)) (node (lf 1728707) (lf 8855274919476792344620) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1004406080929234964) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 945859281344233480) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624270987) (lf 3227987) (lf 6936714443421567451156) (lf 13624270987)) (node (lf 12684992677) (lf 1117015863829921888) (lf 9002947960054632546364) (lf 12684992677)) (node (lf 50033618231379) (lf 138546787221556) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856913457) (lf 122608163455024) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237127) (lf 878296495806578716) (lf 6936741473815424745508) (lf 1237127)) (node (lf 64324987297813) (lf 9298113862040845713436) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761493) (lf 1117024657037197388) (lf 1761493) (lf 1761493)) (node (lf 16577880247) (lf 1044942878508122180) (lf 16577880247) (lf 16577880247))) (node (node (lf 1564827) (lf 954870334929666092) (lf 7453331373773036159014) (lf 1564827)) (node (lf 9224227823600260169882) (lf 8855392010868080934952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 134155384815624) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 747687700647411720) (lf 1007727) (lf 1007727))) (node (node (lf 31339370061863) (lf 1008906383028650038) (lf 1044943972181000240) (lf 31339370061863)) (node (lf 56630687948871) (lf 7896161321232462676012) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1098987168514752520) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 8560027917512914272268) (lf 1335435)) (node (lf 128105521160357) (lf 1116999922454822970) (lf 9002947954557074407474) (lf 128105521160357)) (node (lf 43435877294091) (lf 95662746533934) (lf 43435877294091) (lf 43435877294091)) (node (lf 1080992019110461608) (lf 1004418176631062564) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1433743) (lf 3490145) (lf 945837291111579668) (lf 1433743)) (node (lf 1071961176664227982) (lf 6862963500321660567580) (lf 9002947964452679057476) (lf 1071961176664227982)) (node (lf 51132995624981) (lf 1135030259721961524) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 936853737799548978) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698127515) (lf 1116982328255512604) (lf 9002812838871671652388) (lf 14698127515)) (node (lf 135801968320663) (lf 9297933724652820332584) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 9298167937122211463254) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238713) (lf 990902975072010314) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29140078370853) (lf 107214061273134) (lf 7674674290458467172394) (lf 29140078370853)) (node (lf 139100906021037) (lf 8264925065921484406828) (lf 139100906021037) (lf 139100906021037)) (node (lf 942187) (lf 909832137485139980) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 846770192460890120) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 7231952416195958210572) (lf 10000375941)) (node (lf 102816082665643) (lf 117660831105102) (lf 7748524324844804292664) (lf 102816082665643)) (node (lf 51132727140421) (lf 1080959575597350958) (lf 51132727140421) (lf 51132727140421)) (node (lf 15772246187) (lf 945860936248999974) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3178869) (lf 7305793440084505690132) (lf 12013707411)) (node (lf 102816619585683) (lf 837755296490618908) (lf 9002956972751445442630) (lf 102816619585683)) (node (lf 134705007206611) (lf 1116994970222968890) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867061) (lf 1044940129259290680) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85835946946058649289785356) (lf 92369916100648) (lf 8560172045895129923620) (lf 85835946946058649289785356)) (node (lf 12416639145) (lf 981877083783725096) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767885) (lf 105014500835336) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315739) (lf 1098999263142862940) (lf 16846315739) (lf 16846315739))) (node (node (lf 56628540153895) (lf 1135014320159031342) (lf 9002947950159027896362) (lf 56628540153895)) (node (lf 1441222253529727024) (lf 819749695282135084) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1597603) (lf 1004392886789505044) (lf 1597603) (lf 1597603)) (node (lf 1157563659344281824) (lf 1044932977064558600) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 891803995751956615) (lf 3260747) (lf 8560172032700990390284) (lf 891803995751956615)) (node (lf 33538393350181) (lf 1008923975214694486) (lf 9002893916859104002108) (lf 33538393350181)) (node (lf 62127843434573) (lf 954865381221548084) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584210991) (lf 909832139498405930) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 8560280123490093989908) (lf 83418980840616371454885892)) (node (lf 29140480991253) (lf 963856087936237596) (lf 9003056064037875679324) (lf 29140480991253)) (node (lf 65426781003847) (lf 1135023662652096588) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980628) (lf 891820484734795844) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 990895282651873420) (lf 94568939159596) (lf 828753594659766310) (lf 990895282651873420)) (node (lf 138001394393267) (lf 954855485617045544) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 122609103093768) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050869) (lf 81367081844744) (lf 17249050869) (lf 17249050869))) (node (node (lf 127005875364007) (lf 136350381572148) (lf 990895278289027120) (lf 127005875364007)) (node (lf 5167947781) (lf 954857684640301100) (lf 5167947781) (lf 5167947781)) (node (lf 16443547845) (lf 1004411578487455764) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 891820483057057800) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217674763) (lf 3391829) (lf 8117306064141126238228) (lf 42334217674763)) (node (lf 1433647) (lf 1135039060579942512) (lf 8560280145480326545468) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 136347495546932) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225898279995991730552880) (lf 122608834625584) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429642899) (lf 107212853116956) (lf 8560054952304818077732) (lf 14429642899)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950549) (lf 981902372551442510) (lf 16711950549) (lf 16711950549)) (node (lf 9150697582724241866934) (lf 1098986069003329604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826967) (lf 981891932693938220) (lf 7748515307749944885286) (lf 1826967)) (node (lf 4094124061) (lf 8855401018067335692328) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 1004392886252634124) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 828752495148040200) (lf 2105595) (lf 2105595))) (node (node (lf 57728185999399) (lf 1116999922186387510) (lf 1044946171204288560) (lf 57728185999399)) (node (lf 126457193447558) (lf 9150539918246993887276) (lf 126457193447558) (lf 126457193447558)) (node (lf 9076870068535266164902) (lf 105014366699556) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 1098992666072973320) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p34852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e1eb93c6a75f06649d745bf8b7e4f32a0bc5e126e14e6e0ca939aa67b066c99e533187664cc226cc04309b14c6e0cb931a87d3011c1f454158ba61b62a09c66d0d215046056940f80aa079aa06c54b18e9502e2a28c74901323344045409845a3192419c833111322844444831919a20c2a03c055030950169e88c9ca11704740ac5087a10e422aa01c7e7118550062fd85f30e554ffe32086470b814ff63ce829703094fee02e85fd08014fe600985a903654fde2d8801b03cd4fd61d986f301f20c929f9c5730f66161a8bfc37f27e5422639d855d0ed9124e1eb8492a10f421c84484ad22fd421e25284a1210d4fce2a193d0a7e30ed404f9320a7df061c1bf811302854fb625292a0a7d712b425292a2a7d3049c04d8184910b1eac2bb93e308ee222c44688e711ba225c442858702ca13929f3c5d10c414f963d585432316062445181430fe3213c3f853d183164f429f1c1170e6611dc28853e18e7a0dc22c5c5730b154f7e2bf857b0a0d4f762f98620a7b719ac33485c0a7b30ecc07c8320a7af06242a185730f56161c38393d59136232e46688caa31715cc0c485430b0d3d5604881609e8f462c7aa813b027a3d1a7aacf71026e3d528c5cf651e9e04e47ec5183a1c24aa425192da89271ac4249508ba116462c2519182a7a742f493e84a324bd48268f890a309464822249c0cb09254d0e3db9343278a17029e8c5730f66161c9a683c2a79f010413c81b2a79b16c400d81e886e70ec41b953cb82e6043a409c84110254f260bf810ea78f15f42bf848ea78b17ec2fb879ca78708fc1b842bb83260aea606cc0708ee30329e0c3d70182124a9dfc73d06e54d0e3db9342a77b0f5c24947d7912a1f5a9ddc0f9064d4ee61e985f107fd41968329069089a41b29dbd28f2532113494f53b5832e17cc0f2437587620dd29d9c3b10e7a0dd29d8c11d02bd4ebe31f807b04994eb63d086bf0ea54eae04880aa853f0ed414f41b7832a17840db53a98322019c11b53a785364e96338866f0b8108f60c8806704794e8e3d18752a7430ec435186a706e14e7e0c8806b04794e760ca82752725215644a8854a737178c02481b4a73302d401c82f7094a4c9c9cbd32301b91f9e44a87e6a72b01040d75393808206da9c8c5d90ece1b629c7c769271b132436d538b8792111409c932f26764e2642b87e990821fa29c3d001200e12847f353858b5a16bc3a453838b4a169c3a452fb8bfa4bea9c0c0d502854dfe2e885f30e6d4df646d88dd11654dee04f80aaa6f31e9c1e053778e6e1ed43ce537587a615fc20047258e321c943ce537380d608ea411c8d310454dc60ca804503694dbe0658496a6db175c0d9536b804e03f41618324a6d309ac9b3c041036501ce039842ca6cb047c08d842ca6c715fc07f8027023206129b0c843102f239c40b41418ae616240a0935f91321fb646e87eca6234c4443347378e721cdc2e0535d813e02b29add10b22c607cc7da41b3832a06ca0f3c19703cd4d66039842ea5f7065c97d5357822a144a9aac65f054e19fa9a9c0730861120e39f84830a454d462e886330ca54d3e2b9818b269616249a6c84b113f228444f534b83160f129a4c03f0176009a9a3c733022e0d5a9a2c3b10e8a4d0e334879ca68315f41d887470f390f9e02383e6a67f1b4c3b6533d8d62032c165533b85c612b405980dea67317240d347d58ff223543ea53378e7a1e7299ac76b0ca94cce103825303494cc637e810506494cbe2e5803b095a0f82996c6890d061e72995c6af0e8e0b32994c4a5016a037a993c5cd05ee06a2992c0df26471ff43f2c8af0fc94c86336829ea63f175c0d8531d8c361c8e38b87230f394c661ea9318a63717cc10e831700b207a298cc63f00f610ba98bc74506e102f62e086730d461e7205dc0bd0176061298ac1950bba06da14ec3b505394be60cd92f8a6271df433f88e52623239c458485b91a6216a456c0f903090fa61e883e89017234c405487981f606123e4c7c910f11f163e288aca61f0f4426783e4904b0f442f183e6900b201446a882490c3235440243e98bbe0fa226cc3d10baa0f9a1f4c4d907d10a661da82988f9b1f34430530d900a2354406530b899e4c261e883e89007234c401530787a20f9a407c8c5101d4c160ca81b68cb3030425e80ee820702340ad40ff81fe040c01346558cb2169432a40fd820203f401353038afa027401384850a46148431d842ea60303dc07a8026a5ff1cec08f8522a5fb174434852fb80ba07a23e8c89d0fa222dc33e46e1817e0b2a36dc6e10b4e1b6a5a8c339065a0cdc5a84bd3871a0dec5e98bd50a562f4297cc0bf0d4e0b2a97bd2f7246e10ec92352f7887a111491852f5823a046c90752f3832e006c2d881eaa5df05d40af41a5831a0692974c1970b5e0b040f55113a2264bbc974503ba076405c1709054a5df4bbc89b82d32429444e88982e905a20b9488f52f1945a11dc51452ef85ae0bb488a52eda20a0b848e252eb87ae0f541e8925f24de49f494084390a1628b2974d11325d1483e05f80270b760b32889d20f05ba0bcc889520fa2560b6490752e9a2424834170922c88c711b42318ccca5cf267c1548a34a5cb015402c818487d7010c1f552e3807e03ba805d2e325ca00ac017900aa5cb4b8c7ac80351e8d4b8e016803300723d22970c18b0781) (ReplayFast.packedGroup 6 0x212445b867b8d021dc433d48b3968a32843058c7508d2328c3d182af0d0222ec44f88b3193a51662a28582916731d45a28ca108d2182c65182af0f461a0445988c1117a2134a2c8acd0caa1e8c1bc839d18ca1cc43aa852928b751242c9545999420de4a2bc18728095156a1f94539096227c2c5545186f250ae0c48547288950163d883c2a21331d41bc9109280a2d141d18bb9055650aca27cc9d289b062c3d983c31096227c233858aa897027c14e542b8ac2164ca1582ab28931ec422c8c7f2872197445d88bd10de21341e1816708ae0fbc27d8c92a87f1ecc1e15405959a501464e943d287d4d7e9af8144a87f2b34a028c9d03120de463a943f08ce5112a23c09f26a951163d983c328874d342c4543f968a50fc8848b45055e51063258ca0a87f0aac5dc543d8a8e31d2a11c65d07de115aa02cb45280a164c28084fb08b211c46448c9318ea328463f83db0c160abc32e83ef082e216445a867aa80b1dac884537f909a22f29abd4370b1544268848ca326ae4424651850126fd4df6632910d8e621d52884cca3221a2d141bc937d17720aaca02910d168a328c9be83a7023a2ee41559109283e06bc05780450b1a040a9bec7a706f20e740488c650e624df464e818b2816508a9bed37d015d50a6152942d26f6309a886cca3159a50a45668ca3075e0ea43d38187221950ee08a872f08ee1442886c379168a50d41e1884b113e508c64e8379168a50d41e18849116e4432a1cc45908e2328463f860b0cba19fa886cb45221a09d48845437913e22eaa1ac2af054a32846139433813e08fc9aac66d053944369aa80aea21344348848f7aa8630a94a16942fa6ba309a9aac459014e11c404f8ca1184e182c9aa542d855e50ae2388ca0a85315242a78c9d284f140464454258cce0a3aa11c5892843119c63a541f84ea4e52884c4fb0b1a442c056840b013a0ff4884541d8baa0f8a9bec45908e2328463f87a30c16197433c937d0ea9503644d888709c9502e3aa93fd918222629f4c201221d4f8e4608754a787212c9ddc89f27e54e9e40987f4a733175c0da538b823e325a9bfd40d19114dce3e587f2a6d705c445448c58e5e23129abd40b19394d0e250909ca67f19b414d533b81961ac416653398016005c077533391821d5a993c19726854c0e04d9302a5eb0ed49fe520f87664daa442c6e7110923b61d993ba91d70ed49d34141831205022c3c7ab0b0d23a60cd92f491cf066c90748e58afa4fa246ec57527c5236e1da93c291af065c9bf48d5831a4e62469c03b271523363169372918b15d49ab48b980724c9a450c18d2671225601d933a91231ed499f484f8b924cca0d0c18d034108e60c882388477064411d4429879a10a22c4c5730b11073e0c781ce8397063c0e541cd831e07320e4c18f0391069e0c681a6834706340d14237832208da0d4c18d03510af60c982bc87c30f241f0447d879e11f223cc3cf08f111ee1e7847a8a2715d428944558af211523e7c84f0f9d2136427884c907f213c41f4835909e20d20b8c8a102e11fbe45087ee90df2284437484191422242004c8410011200642088008fc321043f047cb912a1f2a3efc8950fbd21ee44a887a916f22e445b486d917221b2440c8cd110120b6466882c910f23344434859919a2162460c8dd11b5223646e888c90ff237443f486391ba218a41dc8dd1075205646e8814914f239c453488b91ce222a441c8e71105219e47388669073239c41c482f91ce20ba457c8af118120de45788368e6b231439a485d918a2172410c8c510411f6e46287da90e32354438481f91aa207a452c8d311491f0646987c090e7234c439477d91da1df2455c8e90ef922a6475877c914f23943be473591ae1cd22d0c8a70b41229645285a08feb22ac2d047f3915216820b8c7f302e11f3e3fa817080131f3c00447cb8f9600223e3c7c700111f0e3e180088f831f04004541b808e135498445118aea1442270c57709c113962bb84e489c715dc27144e78aee139a229c57908a5115e2bc845688c711a42314425879a1092213c3cd084d11fe1e7847ea83315cc2c345838ae6160a2c2c5730b094fce0c593f2a7c30ec49f043eb87a20faa9dfc3b1277d4e4e0ca9392a72b06549ca534b8f664d2a9cfc62d273d4d961ea936480e70f54039536f8d624dba9a9c3d526a54cbe1e4932ea657066c995531f832a4c7a9acc3d526b10f9e1e883e6890715f42415321876a4c829fdc043260d4c2e2ea930aa62f0ec498b52ff8aba4bfa987c047261d0a6e1da829a85430ed415041b5832a06d20d7c195035d06c60ca81b0848f0664123424b8332092a124c1990491147e2be851e87cb0f441f243e387a20f8a216c3d5085910ae1ea842a8dc3066c370432387660c8a193c3b3064d0ca61d98328891f0f5c247437787620dda1b8c3b106e10dbe1d8836e83d3065c0f441e5832e07920f5c19703d509360cc824c858f066c16342cb83360b2a24bc3d7092d12461eb849083c7065c0f144f18afe13c2190c3b306410c961d98324859f066c16742c983360b22166c19b0599093e0cc824e88030f4c20043ff87a60ffa1fdc3d307f50ff61e983fc885f0f54217443187aa10c224ac3d70929149e2be85268a4715f429145218afa1482292c57d0a49164e2bd8592a7eb0f4c9fd53cf86864fd29e6c5dd279d)) (q (ReplayFast.packedGroup 6 0x52cea5983c282c305840af930f26ca531aa3cc7b106221cc41c094790a5214e49c554d98c82092aa6bc54528c5535637a879ca9a7106ca68c66708a9533e3a08373299b1aac3ce54cb8cce0a32a64c0452609112608e8448a98f531c222843d23cd531e8f6843b23f94e2e9c5815ea98b1f043fb81a8a98708fca448175276552fe089837f028951a61cb87a70785518e3258ca2a3231d1c1ba4849808a043a340c5490f4a1622224c23f29121e2c1ba4311a8d221243409463062232743de859286231a0418894bf1772112465183a118ca4d7461382a3045a4644a3ac63504911126a5f8bb903161ecca318c750d020c441bc874b28ea15141d3872d0e5e480c2c4811d192e0a8c44c8525184e218c20c937b00fa1122a5fc681062252ee04880aea8c71a041888157015d51361ed92908d032124340831106f211c464e8c7518fe52ec65183a1074651346328bb90546309c1da866d013e4c8414e81d104564ebc3b594c3297e1cb43999462a98721242388c9d2983062c3d9858aa97f316c1bc889b112e221c41c949506b252f6649811110f315fc43c54bb909211c464e818b18ea0c441bc874b0a8a5114a5d8bb9074e51d4151811d0e5a1cbc6138c970cda027c14e93190a4a055c05354bb86f221242388c9d0f66062c63a85450b12228c42692e106560c444f089df0122029ca53809b013a52c2a5cc7a728f152de4608844a96b106420d8c970e765182a59c72f28dd52c607380e3004d21266508c7508d20c446508849055a0aa45dc8c27295f0244a13545f910e139a424cca10f6221241bc945f0cfa22ec45e886f109a50140b3942389f6324ca118c7ea8bf517c65054ad8a16325a424cca106220de464e87af08da52b41d18bb903160ab442454ad99463274650831106f231d42a2818b288a0ab4a568091177152b60c58379288a51f6154946b984e509e04f80a6a8431cf4a3e43118622508464e87b9284e1164a3554278622508464e87b9284e3284238946aa92f010c1f25427a84e2ee4566837918fe197415687b12909514608985290aaa051464b87eb11165172a10d421159a0624a138bb906220de4a4b8ca10f6e0e943d98c750a8e0204a2885890546226c44c88a3184e221c3f6884d0cda05240a292e1019e05ac08a832b192e043c9a080fb0dc6324c27383ef18fd525ea138bb9055a525aa55c299053e19bc126547d88aa106420d8c970aaa51f2a54c1450fda22642c25497a92e2b32a13c3110c96509aa53c0a7294b05ec08754a18a021b72a2ec7330836144aa13cca128ba509aa1ec08f015d509e566943d193a31d4a13943d193a2b34188857b19421ec41cf8c6502261a044f089df29420aa4613809f076a061c1bc80a700fa023c045826f028a4c0414c87ed03a62114a4d83c101760cac08754a198fe19743d88379290950f6650846d19420c441cf8c65159a50f4a5054a38132115aa50c7b10226061c1bc8589288a226415487ed184e051404f949f80fa029aa13c54d284d525ea288c7486230c441d754818e8e149a188d481193a31d42339481062232841d49433292e309aa4ec6490b81526e047808b004d526622c949798fe2b346518c9d0a9206243d28589112e219c63a86670132115422b841908360fbc64b8c930e8e04a42938525090215baa4ac3ef0dd6524e07984e686232b346519481193a0c4463a547f81f20c92188c5490f4a0624340837908d6162444d8899106223043aa87750e5a1cbc3988c9718ca15f409483b1291a309c11f809f06ee0a6415981b903a2316ca3f8310a90352041d75491801e0b2aa40d48108e2523e13d80ae858b1d0409082c506ed523632f82a92909522e04f9489847e0a72a40cca1075e328ca348acd290231fc3d183790cba5214a43c2a9285d52066518acd28d20ea463a87a30d020de463f865d2902325c3a38129290a0aa4613809f047e0a641bb858d03a24cf42915485a8ae520e9bf867ca9031e8c2a881150e5e106c3aa945b0a2551f60948524a86b1d54a14c7f111c5442608b873306b1099e22182668d0351f4a1a9429193a2d141bc8c750d022b341d18bb90f66062c15594548d0351f434094350f6e4424a148c9d168a0de40c485470f6651142c48203114621349705435a8fa50a464e818b19461e945a2837918ea15142c4944511320aac4608bb9286a4df2a3fc0f1030951f6a149421193951ee04f93aaa8eb1e942a2940ba8161622a14c6810f7a4424a34942908e251d2a14d4290d022d14155864b177151e61e1946fa7c62112a14cb4528f251bc34087bd0b26055ca14946928ea4422a3cd46f28d21a043de9109168a0ebc1d4943528eb2d14a3a8fb4a8ef0f941ed91e8a8eb0674106935d26b602b4902809d28e717cc0f354718bb60f8aa37c4710d0151b62b08592a8d71dac2c9546998ea519e22d8c7ea8cb17740d85463992e518608f8524a89305d4054479f8e5e144a340c6810f3e32845a2837918ea512464e846b055e062c424c3c3109222dc33e945f8cba31faa24cb4519421a0463a87b9055e328ca2f94490b1e1404644854b2405512615783792891517e650945d88d231d2a2dc84111c14d5e074815a91674d5c33e477182521d1c292468199422d141bc8c7511660abc3408acd289a32742b0945a8d032d1465082af0c1631d4234837928ae) (ReplayFast.packedGroup 6 0x1d4a651c30d106a1df2650c7a5281532761eb83d50a41325e353939099131bac1864c758d8603548704c65a8be21aa613d42902892ee60898731286a0512288c1150a212d160e8829b05321e440bd832689070b2416380c709052b36907822093bf0ec4a674311a7fa50620b0cc7528ce05844ef831123fe024461349e183165112188c9df02c20c448ee89e117720e541be8ca318ca04749d980af011218d49ae824a93c3277c0b094ba93bf05844ef8c27168a51048e789df99422d140b091ff011e277c64e87b90b26157c6448c7502c251da4efcc9723fe022c0478b45159a0c441bf8c650e7a058463a89e113be151c3d9934f24060cac98080ad021e132c0ba92e3017e0dca650cbb9159a0584188839323b92d165668161194640e45a28c2797720a8ca174b45959a328c1cb8acd194640e48e98ca126c632749b2808f0116190c324827304f2309ca188b44984f0c440b091a919462b3463a90390aa24d74613828122f24df49c5c17501594df603e87a702c2061c4f089df26fa21141e0832b241f02b4114809d0c2607ac2e086f7241d4df63d383110fda2304a5f875518ca1cb41ba536598ea0584188904d0156026ca1e86430c924c1c2179257087649a29b1cacd194631d43d3831102c2154493981870b0216242b588990fda47fc03e8145297e0444632874704e60dd28ffc161015d474e81c91cf82c2521a81cc16106220e5c8ee4c9782c20c448ee4c93910e226a63fc88d1131316e1e18145117b1fbc42544498f7251b20b0c9e113be05842388c9d18fe11243d9818b117a2ee415182ab184e2d141da809f2642074c0e88c5b192e2b3481c8089011a4d8c6499191a92a220e44188970b1540e622488bd17720a8ca354c9782c2112445e8bb90546309c04f932105562d140e88c5b076a11c464e818b0f6631fc63a854701020e4c2c4889b1132221c3f69495297a051245ec8bd012251ac0b08471193a0c443d9818b18ea22f4a6b8589112e219c44d8881012231fc333809929d6534c22a8457192e10641f683ef023e156c64981591912033c1ed84b108ea149c3c4903581f613c245ec16108e232740c587b318ea2b342a38589112e20e445e8c270cda027ca19829d18ca08ac089837f06b21cc4a3148bd82c211c464e87b3031631d456685470b1222644608acd117a0e5ca3148bd8c9611c464e8c75159a151c3d98ca329324df2224c16108e232740c5816108e2327418887b318ea27844ef8449177240d45669039072a0df46518c65023a4efc39e93b3263222f4122809f264246445a280a7011a47fc62d8347267a0ccc29391d3269e52b48e751ff83ba0afc013519182c20c4422488bd013e4c843368bb908e2327463a9035159a40e41ca8ca306fa319408e93b326321cf49df83b10f6e31fc0ea81d1267a149c64b841b1d0206143ce80fb0d561bfa45ec311177205842388c9d18ea40d45669039072a328c1be8c65023a4ecc61388bd0112536281cc16118ea11c4a2748bd82c211c464e87b318ea4e2c2c49445112e205c43388bca06b151c1c99444889305842388c9d0f6631d42248acd0122535c2c49445112e205c43388bd184e50cc632838128c522f663f8c7506220264a6994cb29d6325c115855d023e328c1c0919118c911260b08471193a0c443d98c7f18ea151c2c49445112e0e5c1bf881710ce328c6329433184e0264a6994cb192e08ac09493b282c332840b082ad05522ee461394af159a061c22448bb8122029a224cca102c20aa4613809f055a2ee4239942d168a31d463f831113c2277ca3e94ef00fa2b3465082a9184e027c1568bb90f620c444f089df06fe112465187b928a222ec326864504e60f0414e884b0f1619c43f7876d0b8253c4367854d191122ee045808f013e0ed42bd832b2602140408780bb25c511261bf87310aa21d54a1494f082c332843d88c7f0cba0584a7381671942508c239416199421ec42398c7f0cba15ec18889e113be4f0461383b5013e05845dc94db0cfa328c45e87b9109a50141c9837d159a319481c811d27621cf40c2837302ba022404694e10ed905869e08c27013e11cc63a8c7f19420c4445d8acd012211246329479194615840b0815f296a4d9481a48bba782309c65087b108e631d463f831111762d143059439117a2134a02946906fe328c632948b047e19c49d986230252049464b842d083647fa45dd3c1184e32843d88c7f0cba31d418894270cfa521445d837f072e1fbc6328ca329e208fc29d93b30252325a9e0cca10f6211cc63a8c7f06220264a04948328422b3404894e9276253ac63293c128f2328aa04c09919421ec432e8c751772536c33e8ca3117622c44378817281150862398c7f013232843d8865d18ea515ca34837f19463194a739420a9071974a4154f3847e4ecaa78c09f062227844ef807d297e53be632948b047e1e2c14c837503a60484a4d411b8232046c013538b86224e2aa76c7af0fa216229c5c5290a5a4e2a9e0c7b90af60c4427d8501191214cc64b811f25fe42240ae86a5278153ae18893b102be3194088811f192e534ca2e8869911a21a2a74c65f0aae325ca6994e790ce5396458867ca9c704749d954e181fa4be2a6fc41b24d9537639883810ea9502633394cb28425022a6dc74b0ca940e62b08654a06740e481984392069))) (q (q (ReplayFast.packedGroup 6 0x3a5e2bc809902e1397e05982df2909397624c94d907620ecc1da800b001a003c01480470092010c0f181eb03da16b42d785f3049e0b3c72f94e31e2239746ee8e131d2e172412d80b305be06943ff87e701be04e42638f0ca9c7538c6f7840d1a69538e1d883b3059e0ed4127849929c634ec6a18d4904b602cc16f81a10ffe1f9c06f8139098e35a2a71c3b107660b3c1da824f29b610c46cf843d081a131c79c4e5f9b62366c2068d2e9b3f37847818e5f1aba385c74d83cb0322096c033805105be02cca709462832736c46bc8d9b1b12367c6978d7d1b0a0f2c0c982df0166014403588a129c31f2c3ff54db8f1e05dc25c84c70a4553661d983b5297b17f402e81eaa95b00e41759484a8eb16b400a81ea89ab011c26a83e4a8371754a0d53538a2a4d4a985c5df07c53926096874b075538ce2ef8e329c7f131c1f24e3389a60faa715c3b10766032c35882ce9c53011c9854df987620ed4a4c4dc18092178c9844d8187620ed4a3a43019c7e0c046fc83b11c52360413b83a69b0338a41808df928da36046e083b102ee38cc0ac813729760ec41d98e2a9c5337041808df907620ecca068e331c5238ae17a82db1c9238aca41c6a7059138a61808df91c525036a3683b102ee09dc3b594bc9c530c046fc946d1b820ec40bb83b51c6650340ac8aaf157e0df454d864b1c520aa4565546d8bba09e49c9540d860237e41d8813706fe0e4c6c0827917514c561bf8c669c7f0c046fc8045262a0c046fc81811c6f09e40534d3f80ce021a3edc27726090c0e3ed87fa86035034715830105be37041699482860351b4a568d3f005e38fc71b85d5021a370418183010ffe1f9c06e849907c50c06a56946d0e5238fc71b83011a7e00bc71481ed034e06842e6825f1c9238cc26694d78ece1b6a71fd46d060252b469f802f03da173c0d387ff0fce1ca40868dc1060603742518499095a38fc72486a529a3174c36e54cf82a64b8a419c8332879533635287650dbd52f60ad83a4a9772afc1c08acea95b0c040ce8224a93301c412354878bb64c1aa42c0dd26462282a3cc0391c8951b6180819d0441503618081ed07620ecc16482c7267a45e435380b11c7e370472484a505ee00e42e68e45a72e069a717c8af0ff90c067178df928f20ecc1808b33076a3912717c30107660ed4a06947d1c564e6c71b83011c9238bc6e08303007612b4a368699057620a43f380dca8fb0ec41d982c9058e169c00781b4a8db51b41718e2a9c5f39241d883b322f20114a4c8e2b036a0b5c2eb8e2f28ef521c1a3540da8fa2ccc722d4771831220e3b383a686070ec41d980b101660b1c715430186020caca5d8df9295a521439484fd1c8a34fc106840d167a1bac079943d1066139a180d4ad02fa1e1c3ca88830e56140c1808e370baa4c24023810e8603521471794ad1106140ca5e850509fa3924a5d8df907620ecc25684a1094e37048bc8e2b1a7e0c041818209167a50345a054bd86662cea441ce2f297637e444182031c51220e71783b3076252d48bc8e2b06060c04a4294ad0e3a13f42828e451a7e2cf45a0818b0f66103420a888309cd5036a0693f2a97752b40be94bb282e1c8408754bba73638dca5694bb0e5239142098d3ea9775214a4c94b582fa043aa56d485076605841a383351c5d526672483b3008a06d42eb8e45290e05841a387051c5d521e3c38795021a1caaa3cd46d1c560ecca3c5485a8da38ac1d994851bf251e616982e11c5e51e47245485a8da38aca3e8e4905c60b5c6e09483821a38baa3ed46d1c560ecca0b8dc105aa38bca3cc721068d51de1528e28a8db0ec41d982c9058e45e42d386a7001e37040da8e4905ee37e2a35c39126f151a639888a6a8cf1abca66546380720682a2fc7bd08e2164a120c29d053e09040ea85c0a8a31b9c383544f81325342a22c1290e8e148a81cc7a52071510604d809d004d50fe1cf93b2a59314b420d845d259150f637580f3061d20f6418883ca87315445dc51f7a3ee101c8f754358412443a9fed3fd0ead2ee61c58bb8a85b50b4a1a9129040a4752a1ac213041a440aa16cfad1f9a081c7bf47799136227446588b70e1e1de433c534980e206649a45361808208a29afd35f2831464e08284f099431cbc65051098dce1c2a062c0c9018a0612580c5450a8e14b458050318a8a151c29f8af69a4b002c00a809298830ec408e8184851b04741ba4267851a099c22c8449188133de12d8dfe997f4414818825b231932260798c88989f0df41169108907708b41be8733022e50fc1ac883b1089310667b846d19e520660388814851b099c22c84490519205631a824a851b119c2348d2484cf11649ae942d089219046619431197e0a342338c11189e34341be82a3045a02648c694cb0ed620648c9881504cd0a366798cd118822f9c0c58667013208b41be82a3287e4d841464cc3849601d403880aa997f330c2308cbea8630e84a71542f831650faa16c64b08b21124a168d2508d233caa16c46d19ee11746885429823a4efaa11c6a70db9508608a85372701502e45394e48c47188c2d18624a8130474a7953c18146077414f537d81ca03ac01353658bb21b629b1c04f039d4d1e13d9356a41f03a40ae52038c7a0932340c18908d61a028ffc72f0ea9474e436889ca39f0ad49a35179817e0b1a81cd41927fa) (ReplayFast.packedGroup 6 0x3afe75d8c19076238ac1d481571c41306660c8ebb9c160edc6ff4c199c063aec70e819305fe0ec41d983b51c5638843b481571c4a0e9416b826f183236c46fe4e2b895236f401f8e2a9d77128424d8e250ed23882629c3b10766314c1bf8abc9c57054432c4d5d8a1611fa660c7671d7530be7018cc11afa36f46ae819305fe0ec41d983b505a20b5c7058e2502a20ea41d2826f1bfa37fc1408c2d06721b4c6174d5d83260bfc195819303720ecc6ff822103ee2cca660ccc11af934be0e5859d057533066ff8e0305aa064c17f83b3076a3c1c6fe8281183122864508d2f1afa38ac1d883b3076a0b1c8bc82c9003a16d4353824f1bfa35746608ebb84f60e9a660ce1d1c1e36f425183b10f360ed413d83a502ae4bfc71084db00e6385c2858cc1188608b45fc4d5d876216d41da824f1bfa389470e8e0f1b7a128c0c98e0b05ea35746d8c2811bfd35761d883b51842306c26d838106fe30a42b18aae9a5f53c4a7f946d1aba3634a3e821f1a5e104c6d84d63900607326aec3b11aba09dca0683a69abb36441db8d8691430acc45085cf0b9a538a6acc1ef1b0d2e7609680e09143540401e94ff1c56064c1d888a1065607c46ae8de91af2520c6f98d5909421a5c0d387ff0ffa372442a88af07c21b243a58d63173a09ec1d54b9d83261e3c0bb83b50122055c6fc85231bda371429c828104a62e726b1c3b71ba935760c988a103e2540401e82eb034e1ffc3f387d72a0e35740c9803d03e20bac0d387ff0fae541c6b186a71ae5357671584ad1ab9358e1d883b305912286a8094ff1142543401e8e2b0326544c75d8ebf05ee069c3ff87d72a12541c6b14ebfa9063d046b9840708223c54a888f2a9d7700f40ce819303723afc75d8d4d2a123b0c20385d31d6a1c742f894daaa130bdca8481a6aa2737bc6e88d35030202b42038ddd2a231ca42f894faaa1f0694a82d5050ffd53ee2e894faa9070ec41d99482aa1b064c0f981ef1a895406a7f8d952a023762a85c1ef1cf1542625280b5272d541e0278062aa0339e41598e2b1dda540412888d50566538aa80cdf91cb2094c46a94e2a9ff0ec41d99178846b071411a88a49ce3069c0f781f11ce1536e110862091430ec41d9917929b62284a7ec4131a692286a6d803d032607d471594ff11421ffc3f394fd095a104c6aecd5d1ac553f61d883b329fa520c6db54fda9fa54041d883b3076a01c412785b5059154062098d42a9fb00f40c981f5114238ac1d883b329fa520c79954fd832617a41d883b3016a128c16486930d4e53f2a7fd4db007a064c2f48e2b07620ecc1da82f7058e0b24058801d0d2616d4353824f1b6e39ac79984a329fa213c74454fd8792064c0c787f710e6229423f862d0a1201cc79154db85660ec41d994db22f2538c17b8dd8a9b738ac77683cf1b2a064c2f481f50566063c1d883b3076a0b1c8bc82c929c602c400e8dd90d2616d401c84a5049e228472c87f710e6229423f862d0a1201cc77154d99cb23c361408e789e0f0ec41da863529b53c0e285842690770a8c41d402b9e0600c40158d949e07354c01b8d2e9c2735141298d429adb13349844d5d816a03726acc2ed05ee3742180c3b1076a540a0c9c301032635b46ae8d591c253ba601e80311a753b7634593509cfb39f42038d449ac305440494d598be653646ac840708223c54a7f8f069ab317cca6c8d591ae6174c20194fd1ac1384e6ae85f329b23b746a98efd0ba6102ca7e8ee89ad31c7430d4d5d87660ed49da821d296a54041d983b50be607ac9da81ed0436357470785cd1aa600bc17681a70ffe1f5c02680629abb0ecc1da93b503da086ca6c95071aba129c6b484071e1935766ae80310b961ad43c78787080e10447098f0d1e0e0bb40d387ff10aa0f8422284391b3654247814d5d8b961ad43c787871a7635646b482ed007a069c3ff885507c2100c22284391ac234bc6ae95098c66174434586530c9e09ec3b6550787660ed42f981eb002e002ca7b8153099603baa82c7d700c5540e13e8635049d54061d983b5276a0874a6c8eb11a9a101c75a54ff8ba653f638e94fb8d16186aa7cc62d274e4e7aa7bc181014d53d64249304a9e707ac0059304a8eb16b432b41b3801606ca123c3b107660ed41249475048d53c6a368d949adb064c6b68300a9df16b432754eb8c664d62a74c5d90eca1b5a788c0b301b935b6a748d6d080e53642098f109adb53646b68d59080a53a677b94d91dba10346a940838f821f6404144c58d4a030426293bca8ef0ecca3b54e585c23a4aa71c3b107663bf4a418e92a9b701c41274f2f80ce02121f3c63f00f6093a0c9c5db06020ecc1da81930be607ac005930683270c040c983b3076a0f9c9fd930707c6002c0148049093212e426384cd03c635b469a8d2f1a76358c6b48d7303da0bdc45080b502724c92784c00f261139763e087f7034d367e44484e68327538c72e830129b20ec41d983b507ce4fec98383e3001600340078029009212e426394db03c607ac0f685ad0b5e17cc1278431059e064c6cf8f2f02ee056c7868f0929ca539e2858ae09e5f0fbc2068ccb1e5e142c79c54e39cba0c04a6c817707ce4fec1f184c729b613dc280815b19c2338ca718adf29ca14c42068f38a9cb366c6ee81391e19538e0c084d9014d397618083e31cba4c1aa42c357273d)) (q (ReplayFast.packedGroup 6 0x19424c88a1032609ec118859d104e0ae41178ea5037e3a9c6a481f3034e1ffc42a83e1087e10e474f8edd1d3508be13d8231045e173c01e8193076a08d47358e8904a60a045c74235816609ec11781930d32071411a81f31c2606a2413c59d04f608bc2e7803d1b9a37146f9869929fa37bc41393510351209e3ff87fd10aa22bc1f086c91cba1d2c32a8de10d1610cc6f2480f9e8206a2402c4b71d4916766528dcd05ee3aaa11cc3b1076606a40d3825103da0e9c36983468467126406e40d780ca12641d588a11d2636546ec80d701660b7c0c9827b04623bf434c950b038908c61d8888281af3a4c0c98dd901ae02cc16f80391d8e08c473185970b323c1c72c82590696518c15e81bb104e203c11c42319d26376405982df007212649cb40d78326542c05982df0072201477e80d71d8e08c478a81a0846302cc24c87f70ffe208c3f382bb01be1a7c09d8eed097e3bc206bc03905be02cc0c98233039501961d588a10326019406b8e931b2a3764117803905be02cc72c82310b3a3c340e548058b9a1a640d382bb10461fda2ced50b0325072e2ce87f7034e16642ca82bb100a072a2cec803104634ba118c3ab046236544508e9303260bfc758859d1dfa1c84a6b459d89563bc415cc157185d08ce11794d88463365411888a11d260b7c1da8c20846308bc72c8f0d0325071601c85cd046a069a06bc065075622840c9803d0b9e035c6c48d7905be02cc1188d85038a363417f81f1034e1fdc401882305761674349869f039e369402680531b360ec41da84e908024ef42d6801d049d07160e284a9095a36ac6db87691bf907164508d890462361405982df0b9e00f41e4819307620ecc1da8c5518be308415c81bb034e1fdc40081c4846302cc16f823103260ec41d983b518aa317c1198c20846302cc16f85cf007a128c25484ad1b4a36ac6db82311b1a17ae390938e8463064c17f81f1034e1fdc4018823057616740e7804d00a6366c0dec4e907f9035e0de80d71b9a12a42568ea51c4a3aaa06bc1bd0462035c2f584a9094e126c6f78df318b637a22f5c1bd0462035c2f584a3095a30c479e8f391e5a316e2e986a50e3a1b72618c4ad094602cc16f82310b9e00f41e48193031e30c40d387f71c4a3ccc6b9804f0f8201ac791851500e530c60c981ef1c4a3a222f5c1931bda38946f985eb03de37222f5c4a11bd2064c62d85e50bd6377427483fa81af064c0fa85e901ae30c46f68c5b1c4a37ca62dc5cf007a0f240c9818f0d320b8425081a71bd21fdc45286270c5a4d4c6f04c31832617a40fa85cf007a129c24d8df31bd21a946188dd105fe0b4c0d387f7100636c40e54c318e424e4206bc19303ea173c01e82df0166069c3ff87e7185e04b406b4c2f876230ba616c18718b508c61178dc5095212b47338e251cd506f611781bd1b8a08bc72782df04f608c211ac3b10ffe1ff43f388af01be39243644231876a30845d782a31c9908be1378df8837b06f40c98e211b9a3aac17b83b51cde0a0461041bf882635220dece211d7e32940de8e21194a173c01e83c9046a094c74441bd8166173c01e83c90326063c1d883b50d323d0445c81a704a230b40de81bf037630c4117823126e53d0605993969d7f32942e7803d07923d0475f935184a6372275fcc2d03260ec41da8bd117320adc119c2330385397631985d126a2195c345876b1d7e3792652c2e105be37ca0e1c5cf007a0f240c781bb03863972616c3b107660ed46528c2d045a2f0a7a0c251046935f605c8d7c846b06a411a87f69c4b0ec40ab8769075135f634f847e80cb0eac45080651d8e364401e85cf1d1e375416f83010fee0f247838e55046a128c25484ad1da23b547128ed8846b064c0c783b107660ed462a8c5f18420ae411a43018326069c0f78e7280cb0eac45081771afa36546c48d7902b200f42e782d91d8606a43fb87ff0fce01920e2c193031e0ec41da81c480cb02cc6298f41281a0dfc1e48193031e0ec41da8c1b03861f040328300838b07140e187f50f82189c032824ea81b02cc06b4f4187623cae5d4837f15353b0e12882591b0236126bec3ab114235f47614f1584a209646fc8e589d87228474982d903260ec41da8f071cb20d2c7868c1a9d7f10fc6f64e638326069c0d481ef04a209646fc8e4c9b630a046e44d7d876235f47318dcd05b2317c1a58db09cc7173c01e83b105e2317c1be837f03521ffc3f380e09afb35f46e684ad1d56128c75086a509523a943b28e2b8bb21b7a6becd7d1b62128c25684a91e0e39ac7318e671c4b1764a664e038e421b726fec7210db536f6394861a9b633c1c6e24d7d85b20d2c1d883db18b9306642688d0875722847018d7d075630646de8e0b05b6064c1d883b51e0e37f41a58db0983322847078c19021a381a6d8cdb118350eae4508e031c1e30647038d7d07620eac6de8e1782a230be13d83a4875735f461780b31c2e230c7108e250d320b8c71583aa9c430ec46604e179afa0ec43f38e171982389270bc3b1112a38ac09683a48757172c01d83b10d921d2c1d5812d02ae037c71087e510a60f8421c94eb1c2d3aee319842e9c5709ec6be4e1d8fd20372617cc2f1c3a12641d88e2b1c42055c1d487691c4a12b46de80c125c530be251810d1b7930666be83b1185e306475d8ebf1c3a128c6de81510751) (q (ReplayFast.packedGroup 6 0x1d341fc408589321a5c2e68029001a011c05a80b91ec208f40d487fd115e1b243a586c70ffe1f7c00285db07ee3d8c3828f73098e3dc4327868b1eda110c04243f7801a003c02385db0d2e02d405c8f6110161734014823d03521ff44578f6508fa1264364874b000a08dc0238f6509321a5c2e6802903521ff445786c90e96176c006800b08ea16bc35787cf1eba0fdc7b58431098e5114291811f075111f624c85cd084f1b243a58656847b0944132825b1eca2e747ae423784a21f3c16682cb1eba3d7c1a48313046e0a047ad41cf839a073c33086e91945070602994710092011c014800f0c4e18cc0e080b9016a3d847ac8f6b047a1fdc42d869f07f3131c7b8423d8b9a16d421382f305da0b341658f651ec60d6c1898f5d1eb6096c0d281c783de3d7a0e0d47100a618cc2da86270d2e126402480470052003c00583cf038e3d647b5818d0b9a01a41fc87f7084e071417982ed059a0b2c7b28f6306920d6c1898f5d1eb6096c11e81a529f220440e087ca87f316b431383cf10e622943e0847d09ba0fe437244278352096c31a8f5c838f014ca388813038e173402486250c4e1a5c24c83cf10fa1fd423e83f5001616b426e840105ee18cc24c80291fda109c2cf48138052071c24c82f71c39071e02486330c4e1a5c7c3866510ee21740e3869f80d210f478146658932012423f850b038d18960c681910c6a3de22cfc4c71fe516662638fa6838f131c7c541c5838a0b841718f58838b3d8417b8f7c80a7071c7fd80491f1e011c7ba80b528e212642ed8029001e003423a863308621424029880b10e611fc6be859f0b321a4c7e0859d1fba30bc3328fab047a0d241664053a8e200340e38ffb0c6610c428480491f1e06340238f75016a35cc6bb84990bb600a4008800f00160f441e784750fee20a416f82f105d63f047ee8fcf0cca4cac617869f038a3eac80485970b32019c23f887d1026002411e80530692170416386ab265a18941a0861a90531f8c24c887b01bd071e0238f7528e2126401481c71052109e03480b5027210f428580df0fc6216c43984270b3e11fa0e3c06900923e3c0c680471eea02d46b98d770bb600a4007800d00160f3c16f82f105d63f047ee8fcf0cca30c421e8437200e3ffc3b588551f5618b462990090b921a7c3fb880b047a0d2416682c70d260c4c0e38f9a98a71a2c32785ad0c6218bc39294fa986300340248f8f008e3dd416f8fc105e23f74332806928e2176c014800f0016314c0e2859718621f6442d84270a1620a2618c02928e2011c7ba80491f1e003416f8fc105e23f7433280691861314e03487f70ffe202c3ef8087025a04e4803876b10aa3eac316823d06920ea20e2c2eb1f9e0bc47ee82df1f8235cc6bb869f034a40240f686250d061a24a338fbb038a07bc7cd4c31810e21ee09c8829898e401a029c5f30be23e6c0298ff68c4b187c31285af0bda0b341af87248ccb094412d8fab0c6a2e722cec2650b39071e316880b0f8222940e388cc88531a5c313862d1eba09c4126834906b63d8417080b9057a35f443d882887ef18b434b85cd031a34dc1e781a90fee1ff440588a507ee22bc11d850b0a1e1b1c33286c887ef0f3c42d8873114a10a423c83f709ba1b962008f688ccb19943d086e527c622aa407c4750a52203a617c63504e22154a22824c973b0d6c12648558ed61f3a413c73b0a3d203e28f850b087a335a402c50b19ad1f3e31a82710cad1f0e31a86528d3f17240d481a505be0bac0f681f51f823f3c7cd8313038a16bc0f4459d85e204dc99281a88603163423942bb8e4e1e7215cc10b030908e62b2811f0add08d608f852684670c4c0f4422f90c21f0a0e2c2eb05960c4c7e741c386260b2a0dfc6fd232504ce01e81a88263090c092836e81af00fc0778097803a024a032c3ab1142019424c80d7007a173c0df8097026236246bc8d911d860b7c05981a90fee1ffc41187e701be04ec1bf8dab057a12fc34f8da4826304c409982d905be3752099c1310b9e00f424c81331baa0c0405987f70ffe21cc3f3885501be0f8424c84bb09923b441198ed4826704c42e7803d0932398c3ff87e71e22064c1d883b5046904c62e7803d1b9a3a3c1788e630ffe1f9c11c813b0571025e2e7803d0932167411780971d1e398c3ff87e71d1e373424c80dd01c2373405a8ea10276201204bc5cf007a12640c983b1076a07146f98ed91a5a02cc73187ff0fce215406f83e1025a04ec099813118a63cf4183837f18360e5c0e18c67012e157c3e78c611146119c2c241c583260ec41da81c51baa08d67838dc5069636c460d41c58b9e00f405981c5272e0c020e2c0b30d32173c01e81c51cc508be2ce85cf007a36246bc8d911d8636dc05981a90d3207163fb87ff0ffa208c3f388af057a22541c586c8837f035c0328499075622840df822f046a36246bc81c51b6d08d611784990b3a08d43ff87e7007a0ec413d8827173a0e92117c5cf007a0ec4660822e8573132475242398932037c05a84bb1d4108d62e7803d1ce2064a119c53b1af908be0c98d891af2363405982df05fe07c40d387f710460aec34f84bb1b4906fe1d580d70b9e00f40328499114206fc6c48d7901660b7c0e28db704664c8c11c41c58d320b7c05985cf007a0714128880e838b064c6ac81c4837f0eac06b85cf007a) (ReplayFast.packedGroup 6 0x1ffc06c80070fb504f621280c1047a3c8421e8f4500d2203c77d85cb094e1b9442b87e11002021c09e8ed707ea388c0d482ed0d8f04347604425806600dc6f8880f1df503061288f450afe15f445c880f084a3cc406084970b4e532436344259e8a3bec25385cb0dca2144439885b047a3c8421e806907ba1a5c285842508fe35f40588ea9021a22fc1f78f12917f05fc2bf879327ea0fec19385af0595203e11e8f4509863cc4267849d1e421e3440744c38986120a45cc2511be222fc77d85db11721b1e3638e22917f12ac09c823d1e4210f4469932f1d52215c38287e91e6202d406c48b980924c123edc23d1e4210f40198139265e12ac07088b91df60bd471185db1dae01243ed487d8afe15f4216842b003a16d424b487b9c3a215a43bc3770751217e2bd857d0ac921762be807b0c7e10c242ac7690ad120a635382cc8d571aac76b48258e9615aa210c4990996131c25b84c91be23bec7988f4500764cbc05a842090470124412481391961c3a408c499098e12dc77d8f310076172c05a86970d5d1f360bc87c987ea51b40ad47c586b60e9a382c57f0afa11f2381c57f0afa0fec1fe85ad002a10c2372c44507c11b1e1308e868d5f0374332d4030d91108ea368e2287bb0f74332842309964f22315c0992995108e33283dd27923cec76080e90d8e108c31586af09a23d12357c78d0f0a1ad4357462b8afe15f46468531158d108e211857f0afa18aa363c0e91e763b043c687850af615fc2be8d1915f6323c29e8d1f09a23d14357c76d05da1aae1fa8e228ccb15ec2bf857d0d56199479d86af1a3214cc67146af9e7615fc2be853f0a5633820dbc045036d199635583dd0cca3bec26a93c88ccb19942be857b0aca120c79884a10eca3d12355c6ab047a3c82355c57d0afe344c67d841b19a919963328df08c57346c2988afc884715fc2be852f0a922be2210d38901b10f7631587970f0a1a441ee869f1df615f42bf8ce10af6338c0bc84590842192c673852f1e7615942b580e9012205641bc818b19411086743857f0f2e060c6b884071e264fd41fe8e47053e005461c8815050239a21efc183014d0f7611e8f2107be0f7434f8efa87bb15ec2bf8d010afa33fc2968f3b0846108451e83cd1ae2101c01883dd07b63c4c3558cfa87bf08f479083cd0afe15f420d841f083a296c34f8efb08720f741ed83df1e76344c6b884071e261aae08684c9096e0ff41fd8df11e8a3cc402685e5016a1a5c9b9469f8306176c9fd80a68cc30fa477d462b8cc215ec2bf869f1a02338c22f862a8d3f1984236857b0c55199625684a31e8a142479846618af615fc68e8d0319ca1174315c4731e51189ea1b867e8c4b05942c5460f83161ecc397852f072251aca5b87528b3f0ff41fd859d8016168c9834223844636d22ccc7650ac9120e2bf857d0905142635293c689bb05642b344838182124223ec3d726dd11e63b5842982aa15a2213c27728c90fe66ce93f51b050fde265823287eb09dc15ec5dd299108f62be82378c6610aa119c57b0afa1dac2b24223882634ca0e7c74702520dd20e3c7a729650706a639032825f065c0ca8222817315cc2a086bd0b0e02de9ea870a810b1edc99b4053867e0c9a002c049008e00a400694710932014c34b81c1000a3d6405a84c71f1604e405b8f8708621424042847e816f01240238f59098e3e2c09c80b50d2e12640148665010b21f43f480d8800b014c34b9471093200a40c685cd000a021417b859d016e0acc05c825b11721fdc3ff87fd101621cc3f388af08fe4ca436486c7025e04e43d0872f0eaa238446c88411072521428940b980a6021446a80b70052001402994710932021417b81c10d2e176c0218047001a094405c81c70fce4ca42cc824d06b6131c7a341c78b9a230c21340b78052001402985cd28e2126404282f703821a5c2ed800d11aa094412d80b70173094417b85cd0d2e04e406f86570fce1d2c46186c8816f126405b8599049a0d2415e8823117e109a05bc4c71f79021600280530b9a070434b9471093201240238029001a02140e280b704c23d7a042c00500a617340e0869728e212640238029001a08f40428f6305da02de05b81a8810b003402381c1047a001402985cd0d2e51c424c8029001e002c04281a5016f1fdc439847f0a1210c47b5850b07f102160f680b70466021205bc5af05960c4c042c1c71eb5001602985cd038251c424c85db008e00a4007800d001611d405c80b51ec208f400287f70352069417982ed1eca3d8c05b8431010a07b4a2282cd058e16bc1898f5b03ea3dcc3948620816f08f42e681a905da3d8c1798f65034a063434b83cf1ed602147b882370a16217c3e684290f921fcc23c85e509ba10041fa8f68810b07b442a8f5d1ebe213c0f78f731eb617cc1194005816a011c02994710382021417682f31eca216c00680b91ec208f405b8003000a12640e7876b1ee208dc2178f6a846f142c214869e839f011c7b18803101634dc69c8d351ec217340c686970bb600a4007800d00160f3c23a86570c9e1f3c11b86751eba3d7c2d786ab0d5e4cb47b9884f040e1fe43e283f7114a183c316862b0e063dac0e78431098e3d6ca22831309050fde2cd85e904763d6c13f831303d502160068047016a02e47b0823d0b9a1a5c24c802903521ff445786c9010a))))) (q (q (q (ReplayFast.packedGroup 6 0x129472243eb85a6209468e802f0b9218041f58d4905ee0bb46728d1a87d70f8469682d3104a347401786010ffe1f9c20985df099e22e417b8d5885a734741068601084a1fa445c83eb07f20674268810d1a3608a41698b3a884b033c21284990465109668e802f041a109472f8d2e884b347410680b3295a346c390802f0b9239141788c971a6d0f861f08c3110490f862bf857d07ae4dbc697842510a612642568491278e0f842ef48539a3a08340178e5e884b180421288b88bbf15fc42942d3807e0b941698d371a5e054405f80ee87d718043f483f9117215ec2bf857d0932120c69683eb27ea177c770849b1a6a3c3a2efc6010fd20fe445c8499090634b42bf83eb27ea0fa4412849d09423c3c3308ee087d7180445c84990846180445c8499090634b43f483f90af615f41f58e39093634d472143eb8932177c1f5483387fa002c98444e39066138a059c0b50166216c69686b11a5d34de2bf8d3680734c8c01c485b8afe15f405880b5092e34b22f4c57f0afa1a5c34c8d2d26de34ba2f3c5e90bce216c68e4d2f8afe34ba6acc0b5094a03726a4c20d034d350671781a6807300e406e4d379d964fd471a4d3582a6159a697ce9927ea38b2696c57f1c824fd4785485b88261a7c42d4d1f8afe0fea68ec57f1ab64fd46a04d1b8afe3adc9fa8e3087f315fc1fc47d390061f4a689c5b50b4e195a672c10d11713306038824a994b05449714ca399460b4c1728e9099473abc16c8e8c900b126c21c88048447088c6cc4ca187d222e2646c0431ad91356a3684d498cf054c2bd857d1873132c2b344c3898613540a9857b0afa30e42b34c5b830602b261cc4cb0985135626187e91af6088c26a8d988e9b05441d744c38fd2130ca368d7a89871d342618c388e9b51b411183e91b31130e1fa878d0f0a1db46338c5b0afa51b41118d991b2636ec261874d1b52142c6774c5b98b6319ea368dae98b730e421c946d261e366261cc23d28da3682618c4bb0a1112fe25f8508985f05542b54b9d88e6379a57ec57b0afa11e2576c4731dd52b1e3b5856a94b711cc78d4a3d8bd2013c10081cc90ab05542bd857d09ae2152489c6e9114d234e31a824c8983130424148c39bf64fd470a48bf83161ecc9e183c4917322e434f8ddb080a001a332c4c70fb513762bd857d09a6199426e48b99bbe22e42cf8dda9173001c2098d388b3f15fc2cf48958826357a42fc4131a9d216e2bf85e90bce214e71c93f51dc120962bf8e4b27ea3c62408c04707c9108e3c287930845203e2ee826d29911fa603e83de8fbf15ec2be85370fbd1f861308e7a8fbf150c67447dd9b8e095c6e546e58d4e1b1e05f82cc8267173c09946ab8afa01ca26ece330af605e42be83e909b919963b485648cc3010c71f4569a7aa1c3a23fc12d1049109625e84828847043439593de87c3169c7844233a79206a639093de800f08cc0d48007099a3bea003c1a9046612640038db5047a3c8426884c91be23cec01d8439084a0f842e78422884b08cc0d484bb1e6208f479084c91e76142c2688df1007602d4281849910a2215c43987e908fe0364349813b27223b5a0d4c23303523cec26580071b6a3d146f8856903523cec2128efb046615ec2bf857d1ae22044203874b1e2615ac1fd80910b33168ca3a456985ee108a212c4c7046506a60038db503523bec1eec5db27f506a62948233047a3c842bd857d07b210e41ee80e9035210866388ac10a6231ba0d4c1a91e890f7677d8f45093215fc2be8df109b600ec99783d726de215c75487e901660b8c06e4233800e36d42bf857d04663cc41eb936f090612449e385091d5237c400780170b5e1a4c2d38f4526ea3c4c2108f3b095608f479083dd26123bec21c83ef198d1086171857b0afa525c37285650ace3bec3a5812d0b961b24a0188948467001c6da857b0afa15a47a2869708423ceca4b85650ace08cc77d874b025a054c76b85cb094237c417a803b0cca0382210c5691e8a08f4790857d0a16127421285db084115a62cc85691e7516662bd857d0b3115a62ec823d1e42142c212849f093619846f84425800e36d411e8f210afa4fec210ccd708723bea003c23d1e4215f400384211e7610f42128efb0ad21424798850b0936335a2b4c56909763cc22b4c421084a134479d823d1e42142c03e817926ae126477d803700d20f341ee857f0afa37c409c80b512262bb406c87e307de1f04789804d07f9109626684210bb208f47908f3b087a01f42bf81790afa4c241f4800f1be2056c248813929ce3cc2210c7650183132442f40878eca15ec2be84d70ac9001e7a280071e760304210808703531094363408789063cc426a8efb094208f479080871c46173401a81a9085310ec1f041a9806a17342418f310d2e15ec2be885710a6200445781a90d9209943a584291dad021e2418f310d2e08f479080690af615f402285dd07ca3bec21d80370b9612841f0885710a61f8445786c90e9615a409694c904a2021a212c2ed05d21aaa210c4cb01831f746f88425018210823eec07d0fb715ec0bc857d0ace08cc0ac46e58afe15f424c84ad094a3bec79883e5001e1242212c23d1e4210ec77d813d8bb6131c1f140c18af615f409681370ad61dac76b40079e8a08f47908069087a1094060813d1be204e425580870fba1f843ef87e510ae) (ReplayFast.packedGroup 6 0xa540dc822903da09fc2ed85a509c60ac45f8881d10160d347208d7d17ca4d645eb8df309fe13e45fe8c0507b60fbc79e4df3976e2f2c1958c150f5a1ba4187850117fa1b04385434d8bba17441148345181e1ecc2ee85d1044a0a5c0e88229182a02b422c81b90656196c2b9818b1cd2162c1bc889b112e37cc41888cb069a2e9c1bd8bbc869b1ba4453830b0e160b741a68ba89cdf2e9c1c78a9c9ccf0e3c7344c0d82da115a271cf5b0bba174411281d3052e074411485db0bb235f46978345014e19542398d2f065611640dc878b0f2e1e0c32d87910216163427d850125ea1db40a68379074a04a47338609179a2fcc6038bff07de30342714e678f6219e473388b5030e20c454e943d1549309e6138b2d1cde0a945d04f5f8826103489c4f5d9f1244ec209914e9eb7168c2d286729eb311847344f4786ce0612710c7af1c42162a7a2d33310892f5e1bc8df317ad3d061c78e5e9e7b4a1446691ae9a3b013c68e4f3b820a0c9a79ccf4b205210348174d639ac61fda799d1b12372101c7d2435d818e0d72797c187072e4de2613cb2d1cde2c6a181c0351e5e0c0c0d241c5822a309c8ff4163833a07147ba82df1f81052604f85a90b461e643cb8089011a05341d081851e663c4ca554147828e058c0a44f338f321e5c07e8c41030a52ac08c81dd004d3cc606a93e49e5b15145874f2987fe028c14c4f2380ba35f2790c157075d2d3e19a8b4e9e2b08440fb90f09e2701640f44b8b85562e2a788d14720f60b8c88c4f0d8dd23a7a596c2ad16593c260948376965b0aac1518b2c9e0f01740f34f039eee07ec7c64e8781423a1a77dc1c51f1d3aa67c48ea922753bc67fb9009080a3faa1d6c129023e0eb2277c05b09de10021aec35d05993bb68648d3721c53b7604f8ed988e602b276bc7a10d7e1c2a76ac50508e53b4619c832d17993b0e0058ebe9d834c340e64ebf80de05340494eab89f60fea754c40722853a9e1578ea19d422c42752c5a50b464d743394e678f62399a187c8c711a220bc426830f02ca0f02750c3ef16293a7e3d58e4490270f0440988469d371e643cb82cb05920d7406181849d1f062c7224e8983123912743c071053139c61f784e69cdf0aa41578b069cd7062c20a8e5c9cd3062c72e4e678cf24dfc1e04e6382f6029a72fd3f3269a375272ec7b328a63752727c2af1639392639a85a09c8f031424b4e458ad2162a721c1d100a539062d285a3014e38f604f86729c771ba43874e39855e2c3a719d3d50b1538c63d486e90cf21c3c717c8cb1169389604f82989c472e3c1c88ba49c43227445b86789c3b1ca43114b8b855a2e2a709cb1b0c122c72701c2950ce52f6e1c8837b17b537ce2d385a50b461e2c6f983130596005c09081eb052a0dd25ebcbb706f62f5a6fec175014d37ee02281ae9be71e2c1b88373052a37c603c824a9bdf05d49814d1d805e34726f6c3cd29f109069d282408fc714ac3f144e381e6138a05cc7a1017137a63d8948c98eb153c63a4d838bda360a670c0c719c130c60c48c309a9317246a44429806e10a2042c3b10109379604c94d29bc3045ca2e4d798a6e50ea2c3c5730b0d04060808d7891870e4c46147df8a9a1f7a029c0f900a537761cf9408919b06444664dd58f664b8240cc2731031130e06784c293af15f497f43e187c2391a4e5c9cb08c2275a510cdd514420dfc4914dd587020e5c4824dd184be094c8d44dcd85460a944944dcb874e0ebc08e83769b9350b410182111f19371e0228dc582aa03ba6dbc0bb01dd36d62f685ef0f3936c6374830c9b5f08842eb82269b5701c4036829c9b4b16248e984568d031ebc9fe86809b37047c2914d8d8b6216a430d4d8980b60ff26c1c62f0ba217026bec5f507fd015e02b81849af3075c1934215841e0854a1a4d59813a061269bc4a7095a437a697cd791a5e35642068d369a5f35e46978fe308123fa26bccd7d1ab235e469b4d7d9a5e3f7a6bccd59082a4a1a69bcd37253935662088d589ae735cc202840325b135ce962840f257135c66b882df05ee487a6b8d0d905c242aa6b6cd6d05c20b7c8684d6da1520bdc90d4d5d9aba488417b90ac9abb0b8416f90e29ab3104c20392b69a6f1054205928c9a5f34bc7fe84051fdd34be20784031fe934b6a0b93710bae51da68ec1f32a1d346e9e292e503d133860bc81771943519c1664c97832e0f4c2fe8736986314c4a0c4b3b86f60dfc5644afb8d22089433581ea95f3435c8a682f725ad2b7e3d9934e91870ab4a2b487380e2093242dc4710155214ea53808d01122096980810e8fc7237463f85848e07061ca5f45e98f5644222efc2f705c63812267c57f0afa151c2988ce0884715ec2bf857d15be2be42968afa84eb1a9c36c423384ea108c26684cf019e08ca267c601194112465b58b7508ca2dda211c2d301650fe6134829c87d711cc79343e181661a7c2028e3885a710346ab4275880a02ca06cc5e11c0502ce21183eb097234b426383d104ea20942f484991a3a180416983e109aa00b4067939b016608649e440b38092178c0598e3b1c86036438187e31c7a21cc6ae427587d6133421140d98166036409d8139260a34dc13a83f8884b0864213442385a60f846e083eb8bbe104c68e43e18afe230a169c3eb05a620941f08d2d1a3a00bc10685c90c02108c45c80b305ee)) (q (ReplayFast.packedGroup 6 0x22344554fdfa88206127dec5ed0c353e3e1548b8e9e5b18bc32944e583161ecc19a858b09ca226a733c7a10d7a1c2a6e4c0130042024a6d2c60907b643226b9c0f31ce1139646584e50d6a442261bc96312be17025eec1d300bd2e561968e66965f26244c585c0963726044c185c08cdf19b4068866f0ca525860a7809292bb15843b644e58dd603cc3c58791110e20c42724859a28a101c89f476f8c12183458d47118332065c71244e589ca322423a82b30d651c36388876f0e19170e068865282933724107942c81a3052489c85c301a2052433682ab05463fca40fc2a31ff5170e0a4913901a205243368b9481a30524341814901a2170c15191390cda168c7f7847109f61404282900707f63fec7b186bd1ae5170e2e1814901a219b43ab847109f614047de47579f1e2c622e1d1390291107e7f692b108264a12068c1490cda107c0a48859029244e40a4866d0b860a8c0688b2f1fc6185459087570c8e42023abc38d03161ecc3c187910a8a162444c88a3118221343ab8fdf28d5170e0a48859029244e40a480d10b86062c3d985810cda196c5888f9901321dd46d28f2d0c8e2c7a3bac4fd1d41170e33687830f222e8c58386150b851ae63d294588b870d1439585e1045103460a4866d01a2107e5ee82a3186d034606882ab029244e420f44b184c6112a20fc1490cda0344151881f16410fce040870287e30a945c740d3823e056a068c81f0f56052433685c30f16196c3c8818b171e2eb44b0895d1756162c44d88971132220446588671182513ca5190330832107420f83ed07e20fcc1f78bb101f613c427b8475175e1dd429f83db177612bc2588df30d722a6c3fa80d101a600223bac7ab0d7a150425784050e221c1c1db87750ea544ee1c087310d7a1d4a7adc5811eb5446620c8df2903f207c15191189b8f02fc6e351398c2e19b43c185dd223b1a1457d911b867e08a288cc5811f0e052432391189b8f132c6e35119829219b42d2878b067239a4711c37907222f6c1c78aad1f4e0a3205bc7ab0d8214fc05b481f829219b440f8339196230de2308467186d207e0a4866d0c8e0ce42c08e23103e39a21a6c18b071e0d326cfc8cf07de03cc6cf50f18d821afc5bd4cb7977e2f04238845b198632da86fc7110e161ba43068b0aa1a314fc2a18aa09d131eac74450ab80ea092a84ac2a51cbe2c62840d08105460aac5985081974a0a9458f507d8d8231da83dc46708c2334a434cde110d23792819cbad201337945d950078c8e19b442c8b309ffb0264432c0f310c93fee1558b289fef1b0c0b04ff58d7e2cda63ccc6b08b631e27f9cb2708b62c9260fcc1f08b630727f7c2a305562caa7f4c45d1b493f8e1558b2486230c448864afb815a027457d4b6f919623045b74fdf86561ad43954b6f8d7e2dba432c3ef0dd621927e0c4b70a4d3d8e15582a3165d2e567b182a5172e116c5ca4fbd8292176c2d183fb10b22c3c5898ea107b64a1a7ddc45b17cd3eae1c88e5e9f4f33041258f9b80ea029a7cccb1d054a2e8a7c7c2a5173d3e2e10381ef1f313cb67968b189f0f2f745f7845b17c52f762338bdc9c9f492c91e8405246535ce2ec8d731c9d3df61c88f589ee32eac22d8bac816f02dc2c14f639622116c5874ea79d4e3d6e152881f903e2e52753cea7161d3cf65c782a516112f762308bdc9df711845884ea796321174588481f972e11745cf47f9903e1fe2752c21303f208148784e87850246ca727c5d90bb61a1494f4e3986f239a26f9c55d28c135c63d5858a9abb1cc481c4d21a37a104c8d84105820a0ca242cc5d10bba1a1442c4d118a4e12dc2b74cb7a37e0a048c44c65916a35b4206816297173a1ca5548b59aba3d8c45a915696ff35c48a8907d05c6446a0b1c1631df52dbe3a887750e152d3e33c8e2f0e2122d617182f7223922b63d28541283121966328456882f15241cb8e5e852f0cd471d41498bb617742e885d90b463d6c14b809f082e32dc7528e4108b2195403e88b505562dbc5b28149152621945c584ff09f216345bb8b7f07f60f6c2a683ef251521961c9818705561e643cb87ad0a022ddc2a68d2110ca1fc44268145115a0f020a4c5ab0f161e0c2b08148916b2c6c5f288b50a0a305245ac60d0a0222d45fe48ad822222b45a748b587b644fc1028fe890b337cc10982071f11105e14b82ad196e3a9422c8e390a0a0ab43d882af0cb6393c3048679116a21642808b1307b6344420b4e9b82e60ca2718c37f150505260a4876c9be7453c1028ffc9a430f6c2a6844a9a2313ec7534cb79dba3d6a658c38d1cd10d362a3834c95a31ecc1a6d4431ba90a5e2ee85d104520d147ad85dd0ba208940e98d7d1e7a0d340e88295045217642d38f711d4a390432a807d1be6140406b8ad10f06140414b81b906561e2c3cb8791021613ec2c692f50eda04441bc8e9b196234440b08d2107de35b2658c7ad0dd20c3c3858cb115961b0457a4cb1830e0f04423884b10621fbca1e830b027e0b8c6484ad1996e31645688e3119613dde1f786e709cd3dc62ee85d1044a0a5c76c4f6d8f5e162a7b5c7af0b053d8e6ae90809e230d141144d6d9ada3c4279ec2ad069938c636080d5103937ce3c587970f061e442b0808d02161db475f92f497af1824718481da12a094c84144e38aaa14921a6cf5b0bba174411281d303a2) (q (ReplayFast.packedGroup 6 0x517a2afc55f28bd1d5e07883288cf322c433c432386560c8a2b4c32b0441099e6b886e70ad102f615682ab12a102e605c8a99017a18641a280d104cd13961c7942085f70f6c86140bd8cde02e454c80d10cd219ac17d85050eae2e6405e8a9d09ca196c5838b110eea062c3d98982953b19ac3c1879101f24f3c19386a728221a1c39540bd817219bc1a18b99017a139627e8a9d09ca0a940c587b30dd62e5c2c58c931ae502f633780b90b020d0c32d8b0b017a13f454e4b918ece1b7a54cc0b9231219bc5d08a990a0a303a54cc4fd180a196c0c587b317e2262e23083ef13072efc2c540b9a31219bc068865b0172260c5d18c151312262c5f984f7180e3e6454c8bcd0a0221946084a99a7b61e4407c833f105a51fc0878687058603aca2080ac930702e428080d10172260c27b8b911782180434380af015a05ec04d8bc3178e2f245f78a9918052f1e27b87ab03162f1c3738bcb1f0e39125e5c339066a2e9a5e3c18b0f562fb45e284610dd20cd47224bc3867e043c07580e901252f0633583fb15552efe8e994a2973700641ff4b919722260a5cccf5b1df52e4605c84f701a219ac1fd862115571a1454fc0af27f634ba54ecb15054a2e6a4c1c0b9231219bc0688ba1181e309c7de882d1796260c27b8c049307196c5f8886581321184432482d81f20cfc08794c9045102f658c8b0716223bec7fe40b9a31219bc05c80bd182a3e6423880ad02f602bc27d8c0728be2e8c5f980990cb61e444c18bcd1f76219205ec0b9017a11c441680ad013a05ec04a866b09f60fec057866f0cd23e9ca2f80d10f161e0c3c8939313062bec0f5860104420cac0868aab17321c3446788c711a22224417884d153a2eb45d38bb10dd235ca54ec7ad08e202b40ba84fb28be23a454e8b9105660ad41bb8b7f153e158436d4b918f5a23a46448db1154a05942b08e2307812dfe5bf8163081635b254ed45f17222a742b086db196d2e6632d86c1175a2e9c5d88f7110c92aae5f58bc317ee2a663d686e91b3e0a5a4c1c33f28fe043c05f94ce91d3061c1c783c0905b02e405e866b01a2188423884fb07f602bca4b8d2e817b02e48c4866f01a21e643cb87830f22309c7de8bfd0f5a261c4c28bb706721b045f283e307b6099c19f8bcb0dd21c2c4678889105a1b742d785b5017920b69558feb09f61034a498c0484cf454411440b9a5b202e46088bff0cde0344334866b165e3e644168aab1f4e262c4c4816111d23b447d58df104ce50c4734837b17b120b63c881610f66062c2a1918b071e226472f87ed06563b441c2947f05822f62272cb91054a2c2a244c197032a088217dc2fb0b8237344ac42fb92b60a9449640b9a5b22e6433586690cde03443c5865b0f2202e45cf898113062fbc58d8bb50eae15e436087ad06720bec55488e917921ba438588cf118e2344444886f105e229c426848917c63e1c6f2944f2232302a244c6e9176a0ce43d686db1c46304c1e0872f02ca35cc6058db118060acc24486b285f70ce43d686c101aa061c1c783c1108e20b446582fb0e161c340ce86e90c02446c5e440b9a5b22e6433586690cde034454c8bbf12be2e3c4b18c3703160a9458488e9174e1ba4272833501722eea272cba701a219a43358c370cde2e3c3d58bab1f0e14fc2c184e5112e2ec44338bc1206523a63cc87970f2203e419f8325021e040416180e711d23f7a5dfc339178e4b645cc86c115321eac33780d103163eac6618df11f0e162c44d88971196219c38585e90dd246fc5e28bc1177d37c6334866f0f164b845fa4cc3a5b203443c880f9067e0c948a8822928461a1c7c3924c978f4b645cc86c115321eac3378339178e062c753858b1136232c86f4bc7867219bc068818b1d4e39741bc837b2326487c5c94a998f564b645cc866b0cd219bc068879115322f1c61b8a9b0a86462c44d88cb19860cac19a9151174e08a407c947f0d0e043c16192e3015d330e54d87ab0cd21e2c3c184171cbe2eec1bc8df106fe39bc5d486e90e161ad43b686851986073c2b34bc786721b043d58bc7212a2a74374870b119e227c86893f2978f3eac360866b0cd21e4407c833f00a60c948038101178e425447b85c11be21a9c97483a524592f1e1d786db155a0e3c9164a998cde3cf43378339178e42541528a98a12b150c7a04bc795062c1c2a1838f21292e663378bfb0cd21e2c32d8baf03162e645f580990f560ce48d892e117be11742c5889710ce115420c8df3178d4b867118f58a3632a8c8d88f40a5b303447964fab8a823eaa7a0c3391e814ade0c3839726f2306473352b188b6513294ec55728bd2fe62d785b50ce522362bc8de10e6622325e3cbeb17be106c5fc4bc18912275a5dfcb9117822efc5e3922188ba379289cd367015d37c66f88f2ba4423caa6f8c3790cd619a43c58df1186e44e4942c38f11ed44e63cc878b0f2e1e449ed93270332066c89c5221871e0dec54f521f854a2c326f8c2c106e237c41b94125824a092a90dc17b015946fe4b3896527b546f60bd80aaa3731e2c3c882c1227344e419451b18a8e2f7a8c9c6690f16047414683730332092c160802127b5462606886751e5945469c994c9294d451e07d8506a28716dc339438582260e149c0513982e60dda884c62f0ca1401e0cb819b06453feea34873107163fce46c8752911b) (ReplayFast.packedGroup 6 0x45c40fa9124a29f461c0f8914e999f298c536847714a9118e8bd846322ae118466751958ba2194a8bdc46322ae33c261fc2a5187d455e231846708b6342a871c53b0a8e34523e8c46b0fa1437e1c98adca16f4b7425190e2a06745ec81992089f733ee48f0509da16e428c253909ca16f12ac25491f0988f0a941578c469f7344140fa9160996b0ccc19d8cb48fa31ebc3e88f6a9e0717dc0f24c4d854a0abc62648cd8c5a4e9c4664cbd95de0dfc65e4ea59d4a3ee21e2cf030789380e2fb8e02a16b0f6c304841b252d2d9e58e833516152d265b3833516913e9e053809f1f4d19ce2fa8672a1632a441c98b18a0073c0ca024f4d9e9a104c81f4feb969a0cd45c34f57a3aa472c2098fac9ea73d4c2028f569f17104c20392c49e074dfc33e4ea59d4a3e2c7814b7796520aa45bb47d58faa06822e5c5cb22ad3f9685890b7094242d27c8c2091f213dd67ba84ad094649427bad23b094a48d27b7cfe51ece3dbc2508f749fcb3f9425684a320053f967f584a51fc93ee68ca8fb921be3dea8cad19527d243928cac20d03e645928c9cfb904163dea8bdd209094a12b48f54097801e025a86fc20d03ea3e42364c6970d913ece7d98fdb1f0207d47ca4fb39f6644d410090e89f6707cc106917a964f0a8c5934fb19f6647a48c98fb09f67437c8c984031f65437e86f8fb4a327102c20891e4a3170624a5451898bda174430f4b5b96b60dfc5495151970a0aa45955147a28e0abc15289b6a28f25441548930a28746548f08259221d447688e8fb5240a104c8f4511da23a103c20a8fb0a23b3ee420891eea2372efc0565119a2323ee47d984051f6144668fb840d08264792863d0350a0d3f8e1bf90c69f4b48cc7e48413249534866908fa11f52103c7d24d219a4210547f150fda1fa3f6c7e8840f1fa943f687e84150826495a87ed25d082249d2181c5cd0605437e20391f2a1b7472c8e684071f5943462988cd6a18f044c61650c3830e324a84fd147021d1026727840f081248ba831c7af20c52f163738bc4a12b004400f8092a0c711ac45946279eda18243135039a1b6128486343c58f620f1233ec7b10cf940ce9a1909ea00f102420791e49fff514c9a54ffb880e418a7f1c41123693f7e8d18f9f082246a27e7c18b0f665152181c25b060504969f08125277d138637384e09f7b3ef421f843524a93ef6936843324b53eee92b926924e220149394f9980fa09f27b8c47328f52fc60918bf09d4f0e4475388e884eb176413a4f5b88764912747ce8f28d538ce3d58e330bd13d1628080ee906b1ba419882b50efa20d441f83579b6205ae0b583569e7b1af42a090389df71e9c1c08de128b644322c2cde523a61612307c6bf0c1d3a9e2a88f44983330643864e8f98323b5a738c199032a09f2737d33b037d3976299888c862f08a418b82249c83231c76b4e238c5e193a6f8c33911d137460c5858a9b3f09e41144d738d4e132436e4d718c9a17026b6c8c10e9d2fae3cc879717d6501c0f5434d8f660d32133c7ab04cd33167e784072475189623087ab0c49330e75482ed196f4a7c95c84071ffd324e374833510252f1e3418bc6990b1eb47474c638fde051a61bc187071e204a555caab08c2119c5124c0f81320a42606c40521610c462a48310980b17643274bfd856a32aa5fbc7ad07812d3e30487a9169d2fc65f8852690271eb44094bf18a4a12142b74bed813a017a5f5c059153d2f962fa83fa8033006400a800b03ae03f402f4ad99492116c51b42c383361704161949a91cf0dec1c7839115b10e6e59d8cc515aa0e6c630466f91ce2f1c473866f0f061e643c5879728da18bc11293c50ce52f662c692a6978f17447de4ba182220502187c30f1dad239e4738ba0903f2b2440f8c8497431e643c587970f061e44996911c955728c422d8a4491cf12c413c866e917b061c1c788e9117a04fa40fc6e9256d19be2588791014e05ec04e809b179639047de881f032a06ac55580270cde0cfca3f82bf11ce043a56bc38f06f62ac2565c82d15960dfc631482d871e0dec56b466f814e02740578bcb1c823ef440f882d1bfa2a7c113810d096206ac04d817b0cde11cc27d858d09621e2c5fc86370a4a123c0ca8aab004e03341648afb84da0dd2555c5b12285207e3cc878b0f2e1e0c40f4a9f8f321e2c3cb878315f518de31b842e90d7182480292c1080e4a9a416c2770961207e1148225067e2bea337cbcb015e140423946258dce115e1f7845710d6219c44388970c4a39c2036c06f00da0612273c6e707de303427344b18cde20b405c8f63178e3fbc25880ad013a309c33580d10c4235f454f44b18172309c5e5818b0f5a19ac151879908b202943438fe31556162c1fd83ff09de13dc44c8879001600545d0881f10c64f2c29f83db065612c472f4bcb8d0a02ba4b0c06f12c12f1e0688f2d105a2f1c068866b08e2188427d8501292e0fec6974bc781a202bc2388f2c9787151c5af4bc1814e027c6134aab81a22aaa5dfc09d07fd2bee9e281ea905b20b496c4a998dce3fea416c0d10f321e2c3cb879115324cb44164a998d0a1e0c068866d0f321e2c3cb879115324cb457d4ba18f321e5c05281851733052c0494b97871a3d62334c6690cad2a766e8913104aa43f254cd393015d260e561845b1581161622e858491630e340b047758ac2)))) (q (q (ReplayFast.packedGroup 6 0x5a40028553261605bc38e847a82df05a42aa8553199105a62bb85730af2340427b855d0aee15cc2bc8d0109da17f428a8aef10e215d468480050d6a1dec0b4816f0ee633f435086010e3a17c468686210e0e014c4638caf105e0cd46498db10d460de465e82b31a1e04a49df46a188f621d426680048abb15e42b980050aba21c42bb8d0109ee13f436e455d8ae615e42bb8d010d4a1a8481a4515948615e42b985751a121454666855b19fa157443885771a0200141ed8c8d0b6a13f436b4c8d991a33460488656991b11646cb84370cae3b949d58c6d80ee10ba521c5790aea15cc68485150ab621d698580048a2b14544388005191a001428a83e90af215cc2ba80d31a11145600285790aea15cc6848515023e21c45228a4308b2334443a85ad02be1d9c60286d927b631b2668c0050af215d42b98d090a2a047c43885790ae6291452185751a1200146668cd110ea16b49ac8cd290eb1b0c43a85248d470cd495b45158d461a946cd447b88f6145477c447b881e11ea664c6db000921d61ea85d910e913d6a3783c089031cec293446f82525202002ccc9000a11bc2b985790aee340427e8d0d0d8231ea002ccc9000a15e42bb857309ea33546808cfd1a1e12042ac882699ab33242ba85770ae6346427b8d1489eb332466a846f0af215cc67e84f51a1a1afc63d4cd58aee15cc66485791a0133262828cc899a73b9421f8f1e99a310cc21a8ef2999313ec2bc857709e633442aa855319f6334c23786bd1991334e2bc85771a0933262bc85771a0d13ce27d84f28e7f1cfc7fb8cf88e7f1af483e46c38e7e1d0c2e040058d8613ec00285790ae63332002c871000a10fc22194eb1992365a002c871000a3326983800d1d7500160028ef3088253ac6d64c6d8f76445c34846c3800a13ce2bc8577199215dc2b985791a0211a4a2f8d02808f011c984400589e615e42ba85770d86001467f46c38af215dc2b98d00800b0014279887108de15e42bb85530aaa0f8c3618cfb07b63b7c2058d548d8715dc66a8ce70d8631b2002c4f30af215dc2b98cd3000a340228cc4590159001628c84f3000a163c2b883fb23e617c46954cd389e633462bb85750af233fa279c4f3046d14562088d6e89e711bc43880050c66334428c851507aa15e42b88573085e4d64279801f088236cc6938da70dea1284996864f0ab2155467e4cd189f611bc66884f30af215cc2348d0a99a3334424c85190c66001443883e31df234a41ea85790ae215cc521932d0deb17bc37a85c099a313ec27b85730af233f2279c5790ae63334279855509f2331c66986bd19a121d631985c0897316b4329400590e2103c20a8d55260e4fec1f18d31000a12e2438c5db10e112e625c8d6490e317444388411081e35ba438c5d11df211ee20a8d5488df11ec77f85db08de0f8c9fd84c71b72110c79f446f88de3bfc23dc4111ae911be9b78df51aea10542058f431e2e17542f89307001610042748f3508de11ec24c941c88df17542bc857310ea21c423786750c3613d4a0e447b8aea15dc05a847aa6df35d420a84111e8638a477f5353802e075c163535184da20529a7c26306960a049d445e38092178c98248cd83222332568c18b15a14d361d986f30f394d0e321949c8fab19b43ea52e588e24d728d7c09f264217f602e85fca22f185430885c0a14f034497e4fa1a5ca07aa7c2d11705ee0b848534f5fa35e46d42068fa090b33e147af8858a66f043463245fd8bfa0ffa7c2cf8d1f0610147c2520386c6480a88bd07905c6445a986c66d26424c3414d53338b5a16943105329a8ce0b22993d32714b22a0436089e4a64f3fdc52b86bf139d028600a80a103d24c827fbc6bd1fed1aa635686a90f394c9637a879d0d5a13c283fc4a7095a41fa991ccdf18d61afc66e506fa0d241c4830880520dd4c36050824ca607087c98f52ff8be607a2970c6a30d421e7296ec5e10dbd49d639e8376a4c70264a1252518ba2186a7ffc7b1031611b47ff524d8dde1bb42e04d718c8a35c2922c7bb27fe1bb4365872aa4770d0c476522d8de6390a90fc7bd0d21482622c8690a3ef0564887c76b02b543960ad807d00c91236246852683eb07d4887820b03fe43928f9c3fb17ca47c62fc879ca1e336d430d4b79a1e22de2662ccc5248542de85b93eb1dd92de60b08b790d862e328b9c1ef040645ca8f4c0f9021d3f5e92c927b08263f5a62fc6a5091d2f4662f8baf06f62f4262fc38d06fa317a8f2c6090e1d42de85b92aa973716cc5cd51d58b5e2efa850d09d23da482c25690a0a3a7168c2d6865083eb47540fa9102a37f11dc1f79262a36314d435e9182861b18c4328416b908e210c418883902d60c32313c7a908da189a8c3c7ad22a3062c7ff4d698c26185c39b42338466001a3eac6190f761a42070c5cf094602d4a3c40db84c21f54031400181c2000406d4a93831a07cc02794e103412a1654282a9152517b62f68d6895170e045454e4f847205642b74c4d989a4542204ce4f081248e420192409c0707dc10891869077062c41d48858a56221231cc6391c05138e39d84e2a313199ca514d49805e35226f9c73b1be53cee37e8f3a9e0f17f47835165874250a2629c5d118a52d265a48333067632b271ece3d0155443e8b281f1221d45ee341918883eb07d48af4b25855e0aa45925157a496) (ReplayFast.packedGroup 6 0x39be2a5853314e129361e883d30eab4a9c7f3840d251519e6487875514a6517c3aa8a5302d6047c5278575023a283c3998a551c8219e40e68459089119e652a84fb0a0a293452b87a90dce229c30486789c83197451d47559c8205ac08f8a4f023a283c39981111cde25dc513818b0f661d5452c864b14aa11ac5778a3a8eab0e043aa4e6f82d6047c527811d141e00842db8251049a094441d89a7288e39662d485b70ca539060b5811f149e047450781750b5200842db8e4114a602444bb824d1076269c9aa86529c8316a42db945f0122194a3dac52d144d05ae0b589ce8eab0f441ea852f20a2496c936843b144d0a364f781bf149905ae0af816b14b20e442dd85a902d61b7c64e828d14a6141499392ea851b16ec2d4816b0dbe296464e8a4f0a5e4a043d2852f0e5e51b43aa913311c60bb44268dd482d716ec2d485b702d61b743da873d051a4ec43b682730f6e194a3dac5a90b7605ac36e8025059a05740af946d021a444a0b5cc9d149e16ec01287b513de0b2c8b28a0f0e660ad427e8505149a0cb41bd8a530dd605ac6ea47b58f6a16ec01286f3279e0b3439e828d276209cc40c8977071a390c07c8ce712864bd41558e769af31cbc6bc87a10d7a222c7f94e17a92e20440ad4e0f88d653b26d9cdb316c537d658e8339161132361cb8c8c842337d48a98211224d37d61038203249d239e64688e7262935861c08f3c8ec31d841798cfa8ec31d8484182dd20e91d8616d82f5223d0aee3b0875b0f3907260c28d6106da0aec0e44dd9867239a26dcc39d211536ce546841716d136b63db85989b4f1d742cc4d9ba53e436425192d49a8311c490f4d2b8a5a151c29f8af09a33346478a8d2a9a632d7c5b48b3718ea2a32696cd411a6210ec6cd81ef1a59366e8108207201d365e15583f0856f3e1415b4d95929e0aa44974d7596860aa45904d6f8c5e18c43ce4d639ac6309a6b5c0990cce3fa26b2c5a329dd358e2588d069a4f19b46934d6186363d1a368c62f0c6a512a365c6cb0da217026aac7bb08f52fc65f8856a9a1318d46844d5384e220526a0cd4121d607ec89f4d41840e07bc8c04d319a62081c0f791849a63452c0fd90ec9a5b07ec80f4d2b9a32439c0fd91289a5312c432b8d278f6e1a4268cc20722e534560fd91709a1f36ac0494d0d84d63302685c7810f221a42684c8d3049201d414f4d07813e0a7a682c63504e621ca681c0f91e25041637e8104907b471c16f90a2856f0adc8a04387870e0ad48e7883d1911340630a924c99ff16bc2d3861a99fb0b8417982f7214933ee67d82df05e2485267dd0bd05b242ba67cc1d1053d339e379923a99ab1b9c8f24cd386fe515a0e2c53d038933267379330997b16942da86de995f04dc646c8e7297531fe1d8817704ee0e9488783a6987f0ec470b4a3d850228f2615c2b52419306e2bf94d49727519c16743858a9a0e12447c5a70c9d21b60408c2c8a27106c39981171bc2144c447816710da1152242c123090a14825b7c00d290d2d961578ffe964b064c69d81f91bfd2bbe296841b0a27162463f851295270b8c8884a43a8da02ba3d1c7a32219228678193b50d210cc61c3833090c34c446f2480d83e207cc7d6473f9f22457a30ec517091d172e7ba8fe48b8f1cfc99143e78b7216ac32b42ff85fe40fc821843320810bfe17f9233086e48c217fc4411eb50b1e5928c3f16c90ade0ce8f8524320b7c865423b8b8e172a118c5ad0b4a1872117c5b90b56193a0e6c5b70b52193a0e5c5ad0b4a186a0e4c6f30649036e11781cc805700bc03140039cf20ec41da802b0006360472c8a4304aa2e4c1bd8b8e800700ac1bc8e7902ee0ed4001826d04f239645218d9501b63a4ca4194ff1dfa37640ac82f5026e2aba06dcd9506f2064c1d8817707660ed41a5934f1856203417f88611d62036c6968dd902b204dc55840db8326087c6a98a3d1ded000e0158e791c1e000c52182731b2a036c17982d929c5036e7078035032607bc6a9804f01b5000e707825100560ec41da82311cb20f9c31a82731dc6093c6ca83cd00d2365401a801d1cf2064c0f782b71d260b6411d81a103961fdc001880303910ade1d883b3058d08ee6ca83b1076a0b6460d8193006a0b6415b8a931aa508c6707837907620ed4115827d00fa2284749834b05b2306a015ce7903263b1c5778e591486354c02781f90462094413d82771b2a00ac11d8e0e846339e47638aef1cb208c41298c8d1c1d08c673c81931aa607e40278ec715de290c72c82311dfa3234707802f16de08ec0324c8d876205dc1fa83a7074a51b48874b6f87620ecc1da8b8f22f25392577c2711b01290e0c982811cb121d607c83b30f3a0ca41b58ce090e3199c7fe47c195ba337c2a48cd88ef7064403387c08ee715fc0b746a387be1a8c1ee8ef48d471a8c6b546d58d1602aa351c57f0826101c003816f1e1d1a862e68d410d91166e01f8d608b2f1d943b390508b2b1e9c19c9379108e2dbc422423b80ce08ea1abc123019908ee1ab85970b2a3b0411d4357834a0d5c3fb859b101608ea1abcd6303490cc619882b50dd21cc4720882f10720d5a2aec11f0aae05722a9c53511b9144629b85108a2b1b5436685c089e702440af447ba7b61a420b4c18926bd00162bb85750af205a400284fb19fd05be2f883fa800b00142798168800b)) (q (ReplayFast.packedGroup 6 0x29f40b68a5707a20f54524845f0ab3106ca2644e18f72164a133c16d14ae16ec2d48d8d09c21b5c540826714de155c490854f0b1a0f441eb9387149a104c2038ef489c33c3c1338a6e88a70f441ea853308360f6c94a426782da295c1e883d7146e14cc1ed84fb0b1a3ac4532416d8b6e16a42dd816d0b62099c59784e10a0229e435d87b31ba2227445b889b110e062c27b8a6508a6254c33f864b14f9114e2298ed71375114e79f845284cf05b42808a790d761ecc6e888a3109a226c443818b09ee2994128826707860aac15184b112a626ec04f8cf908a72924a4a89fe84cf22c40b6c26702da140430684f709c2156452e8453067e47a4074891111de2742229c9450d360cec8c38b650556298c325897a84cf05b4280860d09ee27c434d826707a20f4c2298d2e8d37118451f42678c020cd4133445389ee05b451f84e10a0218343d584730ab22974514852d0b06225c433888b1bca37844d58a11013e19b4a4584531b92029a306c16d09ee2982229c56307421a6a0b6c501155605b220fc46108da291a0b6c60d09c21564280816d13b20ce4373891914d630dc3008a4507de23dc20f416d8c1a13842ac8ded0d6a14044ec8a6b0dce1eb419c870b119e22244378a451eee0fbc0b6845311ef106c518460d89c21eac0c58dd11136225c44388cb10ce280c47b88ff1a3237b44c986b5013e514471989cd0c1a0cd427389351382196c67c48f78f56374444d88cb09c20ce46588c0d19aa1ad46f688f70c9624726f6c3d107ae03a42b184da94071eac6e888a3109a15645018df113a9280e3d58dd10a623d044e68a030836272268cc18b0f5630c64c589cc981b062c19c8e329407225c433889b110e3ddc1f7816d08a5255e3d58c308ab3156441348ef8a623d0234dc7b70e7a04743b684d102b9198e1e983d70dce3462270c4e11502279419c87ad09ee299c37383d107a6140453d818b1e8639a46e88e331c8a0e3c44d82f505ba183449288311912255c0748a03067e303485944e189c2198c27b85010d361e944778ded14ca062c76bc98b149137b637386e91bda3b5c451884d1e6b0e4419c8dd49bdb118435b48ef89c2198c27b85010d3637b447788cf113e2aac76bc7a51ba137b6270866309ee140434d87a514ca1aec52486670132115a35dc46114911a6e53c8a611dfa1e842bb86bb0d36231c477c3391dad1aee3338a448d370f541eb88a728d21cbc7f9466389c2400427b85010cc61a6c35d8efd14c2291476b88cf11a222244268f7702ca51aa35dc391155639a234dca791efa2922331c5bb004a0cac19c89bb066e0cb44a98f3513fd138680085bb004a05843d084f70a0227444ec9035132627340c584610b16226c443949513821384195833b1e6a24d2270c9cd07de062c3d084610b16225c433889b110e3ddc0b68453292a27047c885772086229c33184e11146213446588ef04a20f4c9bc8e331c8a1a6c1c086bb0c1a27146f68935047e0cfc8ce50358a0227647c887a109ee27442bb90431392119c35c8897206a229a821c3d507ae1cc439789c508de275281ac66713993e461e983d70dce1ba47c8502185460ab44db4f4388c2292a4c5c667131519fe305846d055e3d0c33f42678316321413386e913e13bf61e983d70dce1ba477e500f8aee15d452e441f87a20f4c1ea841ea00316a42db86568d6f0f4c1eb89ed037e28fa34dc69b0d6e1c2a2f4c7ab07a60f5c38585e91a331ba468c4edf87a60f5c37386e91dbd3ffe52e81bf13e935b66b688989ffb26cc1548a749fe729ac2378a189fd31ec4154867e9c1f197c1548e0e918b106c4624fe78e5e1e9c3a94fe58b9e10a27d6c1790f393e464e081bf13a1233614088cc9f0b0ccc4cb4f75823a0dba6e2cf0f09f64bc201ac18d006a01a4a624c8da50a258a473cc8d11cd33f601280131b89236e04f823f11b633f414c4f5b928a0fbc4a04f478cba28927a1c65d14913cfe2dd8025067e3cd60e88b4527b208fc1664d19940606fc53341f59a3207d278fc52d10d112061ea83d70901161629985849e2f1d2c0e64903920e249419889029e2b511c325824c9e1f15544134eff87324e0267ec1d1059533ee67e8cfa9dfb27e40df8a609df306fc4f54ef78f56160a77ac3d107a60f5c960928d09364af2779cef314f21ebc53e4ef38f521eac53a4ee393f20cc44ec4edf920606fc488482787aa0f5c4134ec187a20f5c93d927f093649722abc5571ced1c4ea2f86791d823b7c38983d107a60f5c77a93871dc63bcc52684a1080e4aea779c3d107ae4e1c77183d107a63bcc945840b0d164a6a771c3d107a63b8a77ac5bb0b521b7a779c3d307ae128495d840720013b9676f85bb0b521b5c1e883d307ae4e1c9938ee3a586101c954483b87b628c2389c64b1dbe16ec2d485b707a216c4389883b143228c458d837d07b6496a389c64b0f6e1a8c010873d28621db440a866d010a16ec2d487130db920ee73b80210b6e0f441ea824d10760f6c92d9295236647b412a897f083625ca41dc0210b6e09345168a0712de20eca23899e9dbf39dc76f8a6b0a6628c276fce770a7e14ac5164ec1a8be19e448c83d107a60f541eb890d1d82242c1ed928b252a0fbc20d8911122a13f428f8ec78f12431a760c53f12153ac623b92a09d2713ec5144e7989f628fa73bc11f1939) (q (ReplayFast.packedGroup 6 0x189c3c485270a3e14a41bf858d028e51222c7c3d507ae1dfc2c7851e8c4f14443138c9d0a5216341bf838904ce05b4057814780fa1ed40a387a10e061fbc47087530f461af452a41478712099c0b68a590cc6292c53f85790f52197445587ed028e03544f247b580fa4b943d681870e062ee43f78663149626fc2bc86671151189e1e983d702e613c40bb81750a2215f41c482670b5216dc327945f10b614a428d807d0f3a196c31387ad030e1c0ca1c87ef0cc6299c2bb88a88c4f0e24133816d1472289c51487a10d7a15dc54c4511871205b41e983d70d751396133816d146228e451381891e790f0e19c89d887130e24240817507ae275c78783c3014e0fce01080130c96024a1e1c47327150e2613384e5071215d439983c307e614442cbc45908e228d47a38597111221bc2738e928a2328941f9c3c3071213941f9853b0a22189c133816d07a236345238a3b0c120f6c5ec46278a220e241f9853b0786139420d8d8d07a20f4c1ea858d252a4abc20292d08a230f0c23884e487e70e24272816d07e614a42998679121e0e8ca2f8e5887e70e24272834907e605b42dd80250b52004c1ea890f0ac219e41d186dd059a4c144e78a3b0836487496982e122910fce1c484e507e61584229c4fb089f0f441eb83db08a64a8423b8a3e87e70f0c1c484e507a20f5c27d891108ee16341ed92a0878713943dc859309ca11241c482670a52144431383f3146a242c972899f030e0dfc1e18e9287e7144429484e507121ccc2ba826702da0f4c1ea83d70f5a0fcc52384fb083637845318ccf10821b9c95692c7089e22a21f9c3f325ca13921f9c5110a52139422483890f6a26dc47d89a31bc2224c3f883f30c96256a3dac52909ca11241c482670f6a3b7c48686670f5a22323dac6270a5213941c48267030e0dfc27d83c30f6a28fa1e1c7ad022e1ccc2ba86e711ba224c420884d107e22a41e1828506b11ed622d88688c4f144429484e508920e240b68a55144e243c51d8de111261fc432583f312ed1446294838904ce05b43d48511051a3904313428d84ce05b41e983d70519189e513888d1475144613387a90a52139422483890a22242c76f8627111a2432313c65d1219183682d860d20d5165e3d483d307ae3d1c45486e70dd23be4514451186fe19d429484e50712045c39982670b2e189c03e87b528ae212c4208dc50a211ed69bd92e68c4f0dfc3d48675185a4d74973459786fe061c294838904ce165c03e87030fd61fb444588451bc223745fb83350d6d165e272837f04ce1ea429483890e6615ec0b685bb07a20f5c3b594e90b2e515c42587ef10824fbc28880cf094a4f4a2cbc6750a5216dc2d882a9015638f40c0809f0576268c37185138cba22321c4c38914da13942898a2d08921ee448a816d149e164c520845f0b760f441eb876b29d20dfc9389257094249da289ca2d071229b40b68a4f09ca0d2413385a90b6e0f441eb86530b1a36342cb83db0c12144c95192a704e609ec24e849f236a3b049558da506961b9490b459794da05b4527826707a20f546c683db0c124a5c21e92a68a2729b40b68a4f04ce0f446c683db0c12417a1c4c16d149e1394133864b08e225fc52083d307aa112448a8389145a37242a680810b2e419436089d489cb05b42728513149e29ac313864b12fd189e516853f069200842db8251049a511c52089af08ba0df415189e08a271394289816d0eee4fcc44b888b0f6a378431347b582da1ddc13383d307ae289c4428a29037e27ac19a8e5f0c960df44b747778a561ed2313c26702da28ec44286b7066a192c72f837d12e5144e2728a3104ce1eb41a480210b6e291428986671e2a26ca146c6e70dd20a322c3c65d0d6d1396779816d09ca189c2c388ad013e1ddc2898a4f14d6245429f845d0316044c1bf949f295122b6779816d115a19742898a4f14d626bc48a82a922fd22b653a8a6d136e18ae22e8f1e8b0f139431385870c56197433389b68c5715e4779826702da144c5278a6b14da26bc29f845d1ed6225c44f8817113a22a415493d1069e18aa44ec3d307ae1b9c3748ffe8c4f15e4779826702da0f4c1eb8a27146228d47a38a2d110a14ac2328733145222747b5458789ca15e4779826702da0f4c1eb8627144e28c451a8f47145a22140c5852b0e6628a42c3889d837e225c48989ea8c4f139477982670eee144c5358a6d0316189c53682ad1ee225fa289c89d0a5a1174289489d84ce05b477e8e5d14a51dde3bb865d14ea29b40c5845d022e2bba272cef304ce05b451d8a45148e29045128573110a11ac29587330d6e160c374889b113e22a44658335052e19dc56f4447855a418a133c26707a613941eb844714de0f5411a878902da431a223c26714f228dc524845d02da295c29f841b27e6226443183db088d13961338a79124206240b68a57146e14fc1ea83d727e622643f684e50ace11bc50f838502c113961338a7902da295c51b853f113a24849f988990fda06244138a6f09ca058244ec26714f224840c4816d14ae28dc29f83d307ae2a044568897111629244628a6f0d773b1c11cc3d507ae149c11c851e8d3705b41e983d71d8d099e51b816d14ae0f6c133467f895a419c0a990d284cf099c2388a4907a20f4c56c928707de13ec532460d894241b2133cf1715023c3c5378a3704ce) (ReplayFast.packedGroup 6 0x3bc234c2670dce05ac1e883d507ae15840a9846908ee47ac8fd843b206d11a64ea8a6b08d6114a1e3c16d0b7616a436e430b82da16ec2d486dd039a1cf42c383d707aa11bc0a2816b02da00942d485b707a2004c1e990330ca60e7c18581bf14ba14cc3e88a610f722574077430b8b0e27d44f885330fa213ec4fc4145839a05141eb86e302da0f4c18590c686230f4c1eb8a11037e279a0a2c2670f5205ac0a383d507ae0c440e6851108d60f1c29f858308de275c240889b1132241c08888cb0fda0624234832b076e05149f2807d019e529a234c2670f524792223c14704ce0de47988446878f051c0e682ad06221444235826702d6114c22385a90b6e194c188869b078d114e19c80b6878f099c3d48311039a051c156851108d605ac27285831136232c15488970ae61d2c1e383d507ae11a4383870b0c0e19dc30183b7114e114c93c926d0a1e1a7431488f11c91114e0b685bb07aa0f5c2b394e908a649bc93e8ddd0a1e26ba234c26706220734156816b055205b436085750ace11a422945758d6a0c440e6816d07a60f5c3b68781218d155e92d84a124f114462dd85a90b6e16c450c8511055a2c6a288c73d0b7600941cf82af1ffa236c4a644e58a7e14cc53544699bba264a229c14712d63dc44cd4447938a0e7c4b14311839a0c2e0a38f0f061628540b5814704ce0f441ea8d8d216a282a185c30b015e05ac13383d107aa16346c683db0c124a9c82f843d252d0c2e146873d0f7205b42dd85a906161b743b6430b9cb209cca1f858d27150a362d485b7073e194a0b5c14704ce05b41468a0f062229640b58a550f52111c487845314a611a41cf830b055a25da234c73d0b76009423482ad055e0aa44bb894311b6269a234c46907ae0f542378a4f088e243c29d838912ee139432d865f2986269a272c4e50b1a15d41ea83d723f24804287940a89cb15d41e883d507ae47f490391ed0a1e10cca05445382da051c507831114b205ac52a82670f52111c1eb83d508de293c487853b1e82273a223c12d0742114c33c89a70ac237745298a3b12ee062c32e844688a70e8409686790ac2294c294846b0b06225c43383d707aa11bc5278de514750c2e1eb83d508de293c1cf838912ed05ae0b6831114b2192c13387ad02da0f5c1ea8147141e11bc527897702d6243c08a853b072602041c481690546294c97289a682d705b44bb831114b20f5c1ea8147141e11bc527828d04ce00842db811d074250c48b2816b04960acc29485610cda294c51d93f30836226c41884530556250c68381b903a227bc19a830a88a705b41ea91db071a273a1c4c1150a760e4c436431184ce05b40a38a0f06220a343d08f1714760f5c1ea846f149e1cbc2ba92e5134e199c454886f08b63792188c16d028e283c13387a10e960f5c1ea846f149e14e452985650622255c44c88c1072e47fa188c5bb0b5205b43a586d707ae0f540a38a0f08de293c29c93270a21051e272831108a605b40a3890f0c4e155c5278539051a099c3d0873107124c9c4e7874f11be232c19c870a8c4f114c0b684e504ce0c443d08389264e294c2a287310aa71d3c9dd88e08a2715142198d6d0d71144648785a90b6e0f441ea83d725a64aa433c8e77087641bc13d865688a71444289831104ce114c771451184ce0e240a3831109ca144c2a985570a22152c35e87a10e621b9c37486268a23152c35e87a12276237c4658e67066a27d427d851113e1154e1a4890311fd144e27283110a96099c35e85bb0b5205b41c486d707a2154c28984e50622099c35e81470b7616a40b683890dae1adc2ab83d107a60f542c6890d07b64eda35bc3d307ae06fc331c16d0a0d144e17e84e50622152c13386bd0f421cc428986e70c4f227408b86630c4e1e7a331c41b0d6d154e1ed92a88a270f5c27283110a96099c35e85bb0b5205b41c486d70b6e0f441ea851325a64aa421d906f0cae09ec1c092ea8a270f4c1eb81bf0622099c272816d071215940e6900f0a961e8439885531482144c453866725ca26ba289c7a10a25154e2a586bd0f42144451f8de11116144e46c913a8a23152c398855289cb099c18887a10e6205b41e983d70a22144c2ab8a27145a1af429a84e5037e28a42a9c5530c4f222c46c874e8a27051c485451182da099c1888a2708a628c2272c267062227ac19889c888a71cc40c58d60871714a473b8e6e8623051c1c4892502da29641888a7b0aae28e47378389028e24941888a7b0aae29c4133816d14b2292c51c841b0cc60f441ea838b14fe517c2c692b087171ea428943118712051c492816d14b2160418885651dc90c462c08389028e24940b683d307aa0f5c7638234828f05b41c482670b1e051c229873107160c445168a2709ca35e4749431188a60e2c3988389025a05b40a3856d0b1e16ec2d486d704ce1444188945f03990c46229838b04ce1e840b68a5303120c42288c7a107a20f541eb86bd25a64b6c95487530876128c63188e088a70e24096816d028e15b42c78267147229c42298a7b12ae225c4458de11495114e0b68a5908a629c20a3c389028e1cc451c8511025a16ec2d4816d07121b5c01283d100260f541eb8a59028e1cb428f80ef264e27942c680d521b2435421990ca8b1f163c2a8854d14b1163e51c854f144d051e288838904ce05b41ea83d70b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba43c082391dfe27220b5c16b0282051c503916502a605b42dd802507a60f5c17f4239851a04540b58141028e281c39e8153146205b4513826712de111c3b686b50c964f5c3048a34839b198c0a9c4fb02820f441e983d7039a28a40a98a2507de4a2495a84111fe107360a08a25039a054e0a0816d02a6289a0e6c141039a0fbc51441cd82d63c3c807814104ce0f4c1ea83d7255a163495d828d0a1a165a0b5c141147205ac11c8535051905ae1f983c70b7616a40b686d702d608e413386bd039a0c2c1c583c308a21e842bc814107a60f5c3a988d9114e1b9c3748ef9028228a21e1c3d32586163495c41cd8472099c35e87a1039a051c1ea83d714323bf42378a6b0e5e1d4c46f88cb0786399a1f9c141072227221e3c72f051907361e983d7039a06fc2c08662839b099c0b58239039a150477b889b11960f1c37483351ccd0f1e0a089ea839b073411c816b028e099c1ea83d7144611bc538852b1dee226c46585e9067227920e6c267039a08e2146c141028e0f541eb8a0708de28b20a9c15325e108e60a0816d144d05ae0a0816d02d6289a0e6c6bd028228e20b5c16b047216ec2d4816d0dae0f4c1eb828d039a0e2c22692bf09364b0a1c5c14114490a360a9816b0b7616a40b686d70282099c51c8565145a1af414684771d250a361e983d708064afa0b5c14104ce05ac22c85bb0b5205b436b814107a20f4c1ea93b7144908e62dd85a902da1b5c0a0826707a20f5411c816b253108e62dd85a902da1b5c1ea81cd07a6100c95941cd8282099c0b5c6bd1471054e0a0814707aa0f5c2378a068283051c1ea83d7039a0504237845b141505060b58141039a16ec2d4816d051a1b5c11c945f04ce0f541eb856d07160f1c22083f3259e054c83443f387aa0f5c250867e878f0f441ea92990d7a116c525438b851a05b40b58141039a16ec2d486d70472517c2b682670b6e0f442198437089e1af46689060851b07341468aaa862311041f9428d851a07340b5816d0b760f541eb8311071611041e3906729d20fce2509068878f0fcc146438b87aa0f4418883d72526073422c8449051a05ac0b685bb004a004ca749299094a03bc8604311839a3c3c146816b07a20f4c1eb8433086e0fcc82b905d089a290423b8e78851b0504a2f8239955607360b5816d06220a3418881cd02d6051c133816d0b7616a41ea83d7078e1b5c1c5856508de08e450c8a230e5a1eac35e855282a7128c0a990d4878f07340a0816b04ce05b42dd80250b520f441ea83d70dba0e2c22592932532129436090c1299e33f4325905924aa0f1c4b1444b87b605aa1e3c3d107aa098c8f3438b87a20f541eb9295259a12849694311839a05ac0b685bb0b520f1c18886dd06150c461e883d507ae0c442c6929509424b32188c3d107aa0f5c94884a1258d0c2e1ea92cb0b1a4b4a0e6c14102d6051c133816d0b7616a41e883d507ae0734185846f1e1e1b5c51186bd08e20f6c94f430b839a0f1c0a0816b04ce05b42dd85a908961b5c22786bd0616517c1e883d70ada16340a98d9a86170f441c5858d06220c2a227ca710836292a225c141039a05ac0b685bb089615841f984690c9653a420d8915089e25fa1f9c56107e60502234c1410ac224340b5816d0b76192ca748973089f02042c6830a8897517c0a043c7828214a4a2f41cd82d605b40e6828d8a521394413828c839b05ac0a383d507ae07342378a19078e0f6c1eb814713ae099c3d585831132218c225864b0281112e1eb83d508de241c4b5808108950f1e1eb81cd02da0f4c35d438ba55210ec83842ff85fe0b2a0e6c14102d6051c133816d0b7616a40e687ab0b06226c44c888110c60e2c5058a41078e159c2b286dd089d114e37483350e15113e1d0864b089e1b044e6444f92e60f441eb83db0896497c25a8263019e40ca1e3c2670f5605ac0b685bb0b520f441e386d714961af4397851325510f1e0a38a0b028205ac133816d0b7600942d483d100260f5c39e87b70dba27343b686c1074203bc8c1438b84ce05ac20d889d08a627520e6ca6b083629120a0c16b028e0f541eb8141143a11bc53681cd14ea11cc1e883d5148e11742ac41cd87160f1c22481cc878f0f5c1ea81470282287423784fb02d629b4299858d089d0e2e0a083d707aa051c50e846f14da05b41e9838b14ea291c20d84fb199e298c1f792ac871705041eb83d5028e28742378a6d123a05ac29982671e822772188c43b253d0c2e1e883d70c190a362c7854b071624920a2d2f7208905060b5814702da16ec2d48145051a07340a08827142a14cc36e8510828314a4146814502d6051c13383d107ae1d948198141061615842348a1906220cd445f430b82da0f441e985670b1a3ec20a0c0cf04ce1ea40a383d71e1e275c2408a19120e04440ba846b293e050217fc1bf0a0d0a360a2830b051a07343b281cd051a0bf41eb83d508de05ac0b685bb07a240cc1e382ff0ace1b848b242ff84ce0f441ea83350b1a043417f43c782da0094a67428d87ae0f54237816b02da16ec2d4828d0dae39bc288428d82d605b42dd85a90dba1cf41eb83d508de144427287b9051a1db2185c3d707aa11bc0a2816b0b5216dc18583c70c9e194c39e839f0a1e1db43dc84e50a230f441eb920b240e12848f6450f87a205ac1eb903307aa11bc0b680250026) (ReplayFast.packedGroup 6 0x2652220c19b03320e747ba441f937a26441c885490d0226721f9c9b507e6107c47c8991088226c40cb846d1bb226e46738b95132911062de85ab0a0a528221bc46b2855107e1d1840887e7066c0cc837927c20fcc4cc4409812239c21f9c37b13210f960cb916087af151c4ce43d589fe26c2077c12901dd0f4e497894f127623cc1e8c37f1bd102a600980e72962510404480a8878f331c2328cda8787004c05780ad013a526a1ddc2bf06ed0ee63d58e3a81eb004c08780f501ee526ca5343558026209217cc4d307c90a36342868d25c1099e37785fe842f140ca3841cd80261d043a29116828314dc2a785431a4503be0cd81990e8e0dda05ec0bd07220e3c57b40bd99160e5c56240ab96ea2a3c20b8b7a812b17443274025804a3f44206925c804b101c2028fda804306247b640138282004c2828aaa8027004c077809502820f441e98d2f0e520a342039232802705042828012803710349174013802619d423940138026008404a814107a20f4c05e84fd0a0a140c1a2801b0c32073420482f908b2085c3d9818b0b16009444d89c10156274210bc09507a60f4453083ef107648ba012c5bb0042009416580951eb232c47d58c8d06f6263c8b2896a839b004c04a814107a20f4c30c840908b225cc4e68cb1148902f600d8141002618640108345044e08a4979826d288d006e009809502820f541eb89dd09fa1414281834514ea29540e68fab199e29fc23782671be620b2009c0210772004c05e801b0b6207a48a38e25013e16a430f8ea526d2029a05ec141003616c40f493f1054a265c4d180bd1366062c3d984610b16226c44384fd292a26aa009c3bb0772004c010801b0b6207a49f880bd042e27e41aa89ec842f0f0c0dd8216878726cc4d1835588c20d5210bc217078626ca10bc09507a20f4c1aa934b108e20248038216878702540a08a4524c6206c418943d09fa29821ddc1410776141453a43bb883e0d52077c09502820f441e98d2f0e523f140778fc68773006c01085b103d2254449c93f112622504333814109fa14144a288651299004e00d80210b6207a40a084fd0a0a004c4a88939128a25349f8894112620e2e333886486ab02541854013803600842d881e906aa05042d480130e5206d47524355803616c40f483d3012a0f441aa81f921b50d5604a83d107a645bc203916c86171ecc8a842ff84de480a148c7b313150a3604a83d107a648bc208923c847f3f1c2028fcc8423101c209924081df100c7e4402184220504673802127ee140c28286f306864f3c0dc80ef013e19b404a85bb004a0f441eb82cd052252242e582f881df05042818025002603bc0a08343039a339c01093f70cda140c28286f3279e06e41e983d7037e02542dd80250b520f4400982cd036a08fc1488cc505f2128414691ca85f302545298a3b12ee2e5c4e74291828216ec2d4871d0466021436f428d812a0f441e9922f1f8a448c1028f5a847f04b4012839d047e1c4ca67827c8043050428193cf06861bcc01085b70c3248b411c8291051a08a4136824a852305041a191e8851b16ec01285a9002603bc37294310dbd099e04a841f1cd108460a093cf06860f4c1eb81bf0b7600941ea8503039a333c23782cc839b02541e883d307ae48fc91a84071f95025604a83d107a63ec40e68ed50281073604a83d107a63ec404a83d107a607263459118833b11dc741416d8cbe218433e40bd8a0a0502055c887292902561dd83b90282025405584fd0a0a02f44a28941129a262c49840bd812a02ac9fb814119ce0a947c240ab82821414555832b012a02ac0a083d70a060edc2dd80250b520f442d883d5017a511ca258e250f221e0c3cb878b0b7e340c39592f5279e0b341ae86df08de1d942398fba817b0cac04a80ab028213f405e8503013e0ed41dd83b9076e08ac0b6819d128a25044a68943127a162c3f1889b112e252444388390afa525449c93cf01f20acc0c2811106a9067601085b7049a0254136832b028216ec01281f50b7e0b349e7416d87aa0f5c237823f12fe4fe4496897712f611dc10840bd813e0ed40a080210b6e16c412880bd0f764fc4a23866d037216fc681824d0de60724119872a81572aac0a080950b5216c430f93f10b7e4f3c3798d030cda511c04f83b5076e05b40558d0503920d6c767416d812a16a42d8868b0c3d02561dd83b9065605042d48013012a13f428293050452186438b816d1c86027c0568459033a0ab44b3832d12c506760ce8a4682db05043008619204205b20cec9fd14ea46445314095812a0504282832b013e509c05684730c32511c1358228812b050428183d709fa0cac1db85bb004a004c1e983d5012a264c4d589a7065a265c9e791e9059a03bc237839d135e46fc4d140958282141427e83bb07720cac1db82a9039a025453a8a631316291a04ac1410a0616ec01285a900261eec30c8229044e06740dc92f30de64f3c8f4872b05660b3406780ef09861ad436f88bb010a0be4a1880950cb620ac1158817052108e63dd86190e5507364ec89d11862264a0b6c5bb0b5216dc2d88b1b130e256c23687b30cbe162ca1b8fe882d7203439f4153882646ea0a3c6f3064d05060a98141028e099c0b683d307aa0f5c0b58a07144e28c4146890b08de04543bb89570312159c44c81cd0fda06fc07d89eb09e2)) (q (ReplayFast.packedGroup 6 0xa1c6e6841e850f06ec0ca81990c9639c403e80f10a2202040cb8307050e062c1bf891b121210ec479865f08d643cc8ac81f107890c1e0788511010209fc0cc8917189a0dfc8c640f18a22134c0dd8081033203c44c0891706fe463432582a914e503c628881bb01e239c4325807d010206540cb818b050e0dfc48d89090cbe0aa4235856907890a1e3d9808103324634154891b1466044c2a3816881e3134c2888573033606640dd93e1010206540cb88f507e6062c3d9811322b646648c6828701e205c44258569078103c60cd819701e20c1c4b2833f06411446269819b033206ec9f08969120a285c287c189033606640dd93e10102192c5028a1b0a8e383a27fc2df2119134e128819b033206ec9f080810546107e1f9918c837706ec12883e6877f53846a441c586f60cb461541bb833606640e2898d0376107c1cb836f023a23d20ddc1bb038a13fc1a285bd0b56257c36c84d3077d13fe24481ba838b06ec0e2848889cb02040ca81970332143c88241c58b7a16ac0e289e30812248c1c784d3077e0d1436c43bf8102065c0cc83be838b39c404881c489a7071c040819b032a065c0cc8510838b1e9c1958e7100fa13fc2698187038a13944e980ef138650e44e344e5838e06540cc80810336065c2728511a5da0b84287d0f7050243a2272cf2f108a23043d38ea709ca1d42286c081032e066484d908d05024212269c4ff068a23f404085bd0b56065c0cc86d909a6247a27fc391072e23f2272c19b03321cb439883711409134e35f83bfa3c645f414091ac838f02040cd8197033246648e2828122d106ee0e38081032a065c26982a5037639c40488a2122c244140f98fae8377020426982a5038e16f40cd81950b5616e40cb85b3033226344b4841f0f4e458473a9105231a06ec14581f112ca0efc082884312f251a43738ce7165d134e0e38955125224ec738807d0f4e024449f88f3030e50e225ac61f1f7111b63718756887702041528e71012223ca197c46b1211071e0e3895508da28040cd819906de0474491808103760a940cb9161071e278a0e3c19b03320dbc08e81c7065e0e4447e4037887600dc69f432f872e071e040832f038e06ec2698928865f066c0cc836f023a0dc4396846d01de02044f9893712020a940c3853d2971071e0cb819521d2066c8b4819906de047423680ef038e134c25a832f05c245ac8be83470e3e3eca269c19b03320dbc08e80ef128e23cc3d38187038912d60cd819906de047447e819903360dc43968081096a0a940c394b8896b03bc2a8853d14551206280856c838f02046e6897d11ea14f40c381c688db066c0cb819906e20dbc3c48e9a81031c440404469a7b224da184c353060e0c249b54451a4ea0e92105c20b032a065c8ab8195032e453a105c195032e18048ab81ff041643ba227c91706fe285a20fc38112d10fce1f988f506fe25a21f9c37d072624121c2c98506fa286a0a1c1950b56065c2d9861f0e520882040c143010204962dc85ab0ca5020609281430102113c4d84081810211444ce8385003e16e44f085470a8a14b423488f88103107c4ce8125028625640ca819907ce1daca2f89b107e623e40408547205a094c80e43f3828604941f3876b28be26c4228899d070a007c2dc8991085e0fcc6f98ad10a5a26b220fc451024a0e140a1909502ae517c4d8846d083e2b42236c125028642540ab945f1362267400f85b90a8a14b4234c9bd135a10bc6f94451933a114423389b088a304940a1844f87ce1daca2f44478316400a092c3850286256409283d5832a06641ea83d70883405c12b90f687af094c130902487ab06540cc8cbe824b050c2d585b9024a194a1c2c14312b20e344c841258286066c00f85b9070a23e44ce83e7024a1dd44cc89b1134210bc3d9818b08ba37cc4d681170e662bba1c2c143025a42520a1c19503320f5447c818702860e144de87a7072e09f40e2807d135a26740779439133107160ca819904fa01f40e2414387aa0e144de88f913220ea40a180ef13590e16325838487ab0f541eb89b1133a11041d189bd0a96111a220c5b9070a0f5c4d8801f07aa14a4217899d0c9626f42a58539134a26b408f855d097a14821ebc3d5070a26742a2864b13790f562208999070a10241bc83a3137a26443d383f3134253744ce88e31df621344d68dd5253a26c21c2c9b507aa08bc2258999070a23e41d1899d07ae264420f837b089e15844d8846b15a1113e0cd8195250244cc170921087af0f54117838511f20e8c4ce83d7134a113c28089b0889f08bc1c288f907462674294852d135a047c27943d78a7e14cc4d889ad0f7242221c2c187136a1ec44c8838f07e60f04425889f070a03544d28501136250644c8838501aa269428083d713610e16117844b070a2662225c19b03320e7c9f0438593220e3c0c389b50f620fcc1e0884b0fde4fbc1eb89b113220e3c0c389b50f620fcc1e0884b0fde26741c284478a0226920a1c187088e2114460884b0fde211c41883f3072e065c08a853d0e5e112c9d6814313720b8c67384fd132a32244d4441f93220fce0cb8339065a26e4673899487ab26d41f985bd0b561b6436f841f07a9112e29e8fe6883f26f44c883910d6a062c20f88f9088226643988447108a23049d185451339111e1c8819b032e4de4195832d27b2) (q (ReplayFast.packedGroup 6 0x92a2c3c2ad200516160dc93c50be608ca2c1d13705c644522bbc08d02b115d61bb81850526503a2b9c17302b215a6044808d0775157e10f93708abb16cc2f985f100be009a2acc68b2715154e3338c0e80df01bc5cc454f999217f479d454b8f221e0c39540a981c602a229cc5f523e114b643f88c8890f121c35380cc8a2b0ce4747401380263552289c0130d9514460098d008a1f004c28a450d802635c227fc0130d85139600986f488f7004c23d411b8026046a269c0131ad113360099244896b004c926448d80264d0a00cc01300310b0e00982c288db004c429446b8026360a22bc013288109060098240889f004ca58444980264df221dc013269110de00993a4883f004ca4d441b80262b32204c01327fd0fce00993da87cb004c47543d58026235a1e9c01326ed0f16009873681fb004c07e43bb80264c021c2c0131bdd03fe00980fe804f004c0134353802617021a8ca9322010d2e3c58690865f05dc7d643238b5616cc310416982d23652188c3790ec10c26a368c7e860f07bc40640a381462f72182c5d30bd90bfe09083ba852f1ab430e428baa1a2c92144c66d19f108ee2e7823a850f1334985412382461232142cdcd0101072603882fe838f118422b41bb867230da0b8c54d21c5050e2fb8bea824b1eb414b41058e3e1b62002c081033204140a18005045a463404082a3000b04940dd864b037600142dc801f085e37cc0828081032e06644b6897112fa106c8d391770502476a0a1c005033606640dd93e102e2071c22c84490285071e040819b033206ec9f0817114360aa45028005003e16e42178a091be605b45094171833606640dd93e1140a04140028081003e16e43ba8409142e10bc0e389691be60a8c509852d13c10416002819b033206ec9f0810508b211240b8837d038f285c504845d140905c60b8896d000a06ec0828459089205c44c0845d12e104160828675024b05c40924105800a066c0cc81bb27c2071c224810503920df40c58a168393041400281bb038e11240cd819927c2020400f85b9085e37cc1be8a171412281450992c90b0a0a120e3c00502e2066c0cc81bb27c2020400f85b9070a1dd42178df3038e2e6c2d58011260e020415181c8850b158c506410582e200140cd819903764f84040801f0b7225a44c28775130225c4217896d1be63c7c08241c792d226044b8896d1e3e25f20b8c4090009050e50d8a0508d6285a082c30712f903c681182592025008e0ca81971d490016082800501e2071a002c105000a008c28640f181e2066c47e819903764f844828105000a008c0a18081045a23d4183891b0552065416f91048287066c0ca8199233213fc87b4105833606640dd93e101e224141bd88fc8047008c0088f4481e304140788307022716ac2d981430c3503c60788171020a0c1c0dd80050f72066c0cc93e1010209fc738807d050a24ec6ca894f07a6044c3d88459185a14a42c94285832a065c11240f18376066c0cc93e101e105c608281bb033606649f080f102e10a0e2d585b30c3d05c6183816903da06542d581970b6612d20b4c2a501010416002819b033206ec9f080810b7a008c2d5801f0b72004484a828712d225b41f98971085e04942af945f12ea4c24294855512fa12543b2841b10d24954188926a81e30dfc1c789c2800b066c0cc81bb27c20014227828501e20dfc28740f1833606640dd93e1000a113c3d9818b0ae604140b480f10102065c482891b065e0d2c1a7865f05524574a058305078905a600280f1033606640dd93e10102065c227857303161ecc0828169120a240448d834f0cbe0aa41978f6d112e228c453884d0dc60c8c9a54169833606640dd93e1000a113c08287b3031602041bf8a1b0cbe0aa4459846b140904161838284800b0a140dd8105000a05a4480864b010227ec154843713d105a61428005033606640dd93e102d224140cd819903764f84040830714360aa421b8a0482d3066c0cb816922d20ad414283e501020aa418389da82d303c414280050316071c0408289051615cc0dd8351056a0c2432587af13b50016082828501e2066c0cc81bb27c202040cb8a17122e27dc08981c7060e29cc6f481870f62197c154800522c20a241844105850a03c40cd819903764f84040819502d2285c48b830714e6197c15487b119a621347cc8a2f0336065c0828a5f0aee06640dd93e1142e3f8c294854d0a762944534873b112229dc373877d06a6071a0b4c169050a03c40b88351038d05c60cd819903764f840b8416981e202040cb816905060a248b04169850a066c0cc81bb27c205a40b8c50f120905a614281bb0c9605c414283d50f6639c403e816887ab062c1ea808082e30a140dd864b01e202040c5817107ab246c484865f05520f520b8c18b0102066c2a38a330cbe0aa40b8835323890f562359002860f192c0dd428581e2066c0cc81bb27c202040cb8285050e25a447a89810226062418381c722c20d4c145828907aa05c44b243d5856a257a183c19b033206ec9f083f282e315cc0cd81970f6650bc425884302e211b44534287833606640dd93e107e642541ea428581e20a1412a825309c90a1604080f1050a066c0cc81bb27c206540cb8969130215cc6e683f30f66071c1a98221067e0d144b2895f106a2622078c0f1033606640dd93e10102) (ReplayFast.packedGroup 6 0x1cc223848302a206ec002876d17a650c48b2881900e24be49e0844e888f15fc2be85090c06111c23e86068a130b4c2be850908ca181c16f871d29a21a9c751860d1d3914660c4857d05a610840bc8529027e059c1e3851900e64e54297815d11721d9c223c2d30afe15f4301847d08ca187417b84468a5f15f403981350a521e343c2857b090605440dd876d17a6191c11991650372170228cc7e90445111e3068f248313108409f8189026a14a422344cf82f2385a223c1791c2e4f7c30c8345000e217c7594421827e0624294817901d205741bc81830a3239a20c4c32b026a0b4c3c9857d03120f1c223852b06720cb419b8cdd194e10845af444786561e4c2be8339065a0cdc6768ca916c2108611c8ce70c3206e411943c798de14ac63541bb8afa3b3476488051da50626195817f01d2043a09fc13f05a605c42818ae703120ce42104189827e0b4c5508189071a10820c4cf59084504fe09a82d30afa04b429884cf02e204fc2818cec827f15f43738c6f0afa2f843cb8785067206ec6588601241104e60868e08826b0b4c2be8135027204b42118171084204fc22685f50a6233ac32e81890afa140c6768f6d1136225c443886709cd04fe067857b17c60e642bd857d19d204546788be31186061c42587ef0fd204fa0e3c2e11c110676169857b0afa059c6748cf50a6a336209cc139026a0b4c0ce80e9038e14ac5ef8cdb198e31ac1e382ad0cba0e3422341c785a615f45f08cd718de0e340e344658afa387c70888051c31071e169857d0a5633ac6658be1055a11947e7419d8af633c42bd8be3055a15f4674857f19c603a4241819d19b1059e0b385410a5633ba0b3ccdf0a5e335a09cc2d30af615f42118ae315422b9422684210af62b8c156838d1f9d04d6169852902f215f409a815b084617dc226813915422b943c6853d0f0a14a4211865d0f5e176c3b683790b0e0b4c2fa81710846059c0e3850315cd071e37381c68bb70b4c2fa853d02e21ad43698421181a2b9a09cc52902f204d40ad85f70afa0b4c211844d0bb615ec09c84731b4517de2948179026a056c29e85db05a615ec2be8ce915c604ec09c8d93046e1d9c6d08dbb0a1636a43828d8b05c631c229ec2d30af615f42a48cf519d214f457145498a922ba42978ae08bb714a40bc813502b6108c169857b0afa176c09a8d7b11720b4c2bd8be30ba2194c31a87dc8bb711345ce45498a621524677442185a615ec2be8420826b15f403982d30a521e343c2857f0caa04d43b6837928da176c301847d0bee525c303861d0c1a3c9417b8e188c3b3cdc17b8e1e8c1b142c24f8cd68c0f15f46f18deb100a376a301c5df1bee36fc1708dce8bb715ec6398c71175631a42ed865d0316161a2efc5df1d5a0b7c71345f78a5204d426f45db98e6119463444df87ba136a226c46515ca14c4675417185a615f40b884438886150c868444395c214ac56e434f8b6a0a862d38652826b19542be807305a614a43cb878d030615fc0bc85d90ece194c0ae85ad0b6a18d404b8d2506ea125c9ba8135117208cc0dc82a1069e3b34730813b08850d3e1a7878d02f20dd416983eb0a1614c4732844395a62a841168ab2869f1e340bc837505a615f45708be1197230ec09d822d1cad04d6294817902ba15f403982d30c020d3c09a8ddf1d963c2c21fc13b29cd04d6294817902ba108c226813488470b4c2bd857d199633342988ada826b15ec5ce852902f2057409a83eb85a615ec2be8ce915c6142c09d8ed2826b18042bd83eb05a615f42858ceb15c2332c32e81351c410d3e3c6817906ea14a40ae82d30af615c46f18ecd1cc23c74782813b08462b4c5718aa115b62b9426f834f0f5e0954232865d262510d61548ad685a708f4169857b087e10d421c8aed047a10fc169857b08e610f421a83dd1b4510fe169857b08863b9c21f8a5a88870b4c2bd84731e360f742218da08857176c32942d38bee15f4169842b0c061a7c77346038bee15f4169842b0c06225400340b3809e014405946038bee15f4169842b0c061364773843f0d163c6a301cda10d16110c78d45f7886a10f421c85f70d161e5c3c286028bef10e421e80070d3e36642fb946d1c2117de73d8d570bee396c40c91af081a3b822fbc02f109e10343fb85f7016516f62de8c9e85a71e5c3c282d30c0e10d421e84390c073bac3018da28c0f18cc1698f1b0886368421f8ee70f2e1e14301c4d90d210b4e31985ad05a6347c782868b0c660b4c30180070b4a4fec2028ee68c071fa46d042d38d1610f4169869f04450b4e2d293fb05a517de4018a3c85a71a2c00385ad087215fc1fd82d31dc114ce77787051d2905c62bd857d02e22bcc571853315fd05c62bd857d0fbe05c466c45f5899e108a2f6c6ef0dda12322f4c3b10af61ee439e85388b27192423d8613091915562aa85928ba70e0472f45cb8a8a2b422e0d42319ce4be22afc5d70abd01ee0948747039e0dcc03d933d08dd16f6564853d192916ee040819b032a065c2dd85bd0502439c8ba82e122cd16fe0cd8197067e4f62234c19b032e11a22dec19b032a06648cb90f505c246822ddc19b032a475c88182e1238516de3b380048b6300142de93908b53428c84b82e120e508be00283a3045d017e0bf818300bd165e0bb90e48b1f17645c8405780b6015a03dc07b0c7e)))) (q (q (ReplayFast.packedGroup 6 0x6e419381950f1a05e413b8edb05a23ab402fc0bf22f20dd412180270ee6017a172c32b27910b566bb8f01080e3c62169c32b02fe067c11685d729e90a260cf822d0bae0a2498f94c90436392c1778dc28513067c11680730d460a2417782d705d20b4c01d8e2d1b8e38d2169c5d70f2e060c6e18dd7043617cc13481b5053a0ad600581e68513067c11685d70f2e060c725803b043617cc6fb81b505ce002c76d83f903cd08b60cf832b09864f220ddc073045a1a8a0cfc0730d4615ec2be819f03760a2471382e91c1a055461c4289833e06ec17682e51db601cc1fb86a2833f067c03986a3046608b62648104833f067c195819d00e61a8c0dd8769271e132438e88b905d60b5470286a71c5506ee0dd8e2705de36fa0ddc2eb05da37da0cfc32b0f2605fc0dc832700e61a8c2bd857d033e132c0dd82ed05ca11e476d41bb833e01cc3518e2705d22bf4706419f865601cc35192f910aa328c70282d11c1900ee2eb821b26e100c60cf803b006234e20cfcddb005a355a0cec19d033e374c1728dd6833f0bac1788eae833b38246df82e71c1906262bf85f1080105c62f9861e82cf157c261415f9aa2101c765413f8afa15fc301847d0c3a37aa09ac503068d045e997803b10f5041638e93de81e71a4c34b8699278e3a8a039c073022e1e3408287850a52192c2be82370eda03cc169857b027e04d4211844d09a212ec2398de71d9e3c6c21f8f26827f05c409ac52902f204140ae878d0f0a045c3b6807302be09cca1f86e507d215fc262946d0afa08dc07982d3021a13441e38ca308c9045e08280f305a614a40bc857d0a92483c0ce410580e6045c1bc80f300e60b4c3cb81830afa108c29e818b0c9609c4226829d020a14c45728ab30cba0aa4801410599d62b846f48c3a81e704140798073022f0e8c0ce852902f24d1a079c2d30af603cc2be8ce900e61e5c0c1853d020a192c1388cf1053a30f41548237022e142c74141179d0204142bd82d301e615f467480730c961d9c13d827704e233c47928da102ce39841578302820b15ec1698c71020a32ec1bd80f30afa33a4769850b022b08dc76641058af60b4c0798c710afa33a40398179020a14f4571839f287e0e3c42e8ed30a163b32082c0730a5205e41ce84f281e715ec1698705020a32ec638857f19c601cc0c180f306f6045467986e70f5a045c42188e911762b8a08bc57b0afa33a408b8733199a060c2b88839114e0d6432e8667045633c49aa8c3c822b1c1407982d30af6041465d8c710a521e343c2857f0afa04d467a81150eda224462f41158af60b4c0398c710e0a041465d80f3026a33d443e857d19d20e8c0b886d304ee045209ac57b0afa33a42bf8ce3070e4f3c655410580e61e340bc8373073e0e7429e40f385a605fc2bd879306560c94655832d18e101ce169857b00e631c42bd82d300e62f8c09a852902f215f411b80f30bb204fc0c4822d19760e0c08285b50d4a195c3b386cf02ba20440dd41058af628bc082819f195508b63c6817922ca0dcc3e78376820b17643cd878d02fe1e143c98325065206e42c28233081204120cfc57b17c632ec1c182b511063a420c4c13f01e615ec1698073145e2f8c09a879b0f1a05fc3c281790f2605c429e8ae30d9e1d9c20483991d220dcc2c28cbb06522ff209fc0f30afa08dc2bd82d300e633a45f181350f1a060c2bf817908fa1a9c09f82bd0dca4be40b3819f16c60a240c4853d15c61d9c1cc87e906ea20646c94189826a060c14484d10a5205e40ce858f286220640af413f8afa15fc23e813f01e615f411b857b05a601cc5f1853d15c61d9c1cc8dd707d63b3209fc0f30d4e15f42bf847d046e15ec169807319d233345f18ce3026a14a40bc813f02ba1d9c9c8859902ce067c5b186190e4222e41fd82eb07de3ada0b3ce190a16387a079c57d046e14a42bf817901e614f40ce813f02ce11f407484df26ad059e2bd857d05a601cc08a8ce8827f05e4a3682bd02b5045608a8603097a04fc2858f2505c23a7209fcf3705c23a8a08ace190a16387c38284bd0c0503ce1698073026a03cc195857b0f260cdc19c8b63047233ca079c57b05a601cc2be8ce90f1a1e14294876d022a0de45f181350306059c0b280f3074232ec09f8733108620e46278359187a08ac9aa40f385a615ec039857f19c6059c0798cab0afa33a43c687850a521db408a81350c8e190411b8a2f17c62b8c0c48b630362067c70c8e090a160d0c70f8cf30e0a1eb42ef87e9117906260c1817f0f260a2419f8053020207641d2832525d20d4a0b3c57b05a601cc2be8ce90f1a1e14294876d02ce045608a811715c60e8465d416780e615ec169878d0f0a14a43b68379026a191c0c1818902ce061c57180a7015a054434588b8827304e46df4189819e01cc2bd82d30f1a1e14294876d06f204d4323857d046e33a45f1857f02f2059c0c38ae30f9a0e840ad85df1976341423e94470c3a30f4285822d1cc1059e2bd8ccd17c615fc6718183027e211c42588311d2e30f49f881b9287a32ac1448b630362067c1558e00827f15ec3c98bf7077a33cc1558b63068a08e2039c529027e1084267857d05a610840bc8529027e059c1e38189088e146498f807302b6120c11e8464888f111c2958be1033e2d82223cbdf033e2d7a039c5290f2e1e343c2857b0afa) (ReplayFast.packedGroup 6 0x242bd857d0ace04b40ab8d5100021ffc099806784be351a000c0090fce000202fc0730d4612b42518d77097e359a018c033006e017c03380730d461984018408380e6319c3514031800e02cc01b8033001204340188083041a54146a4408388263842033c57b0106019c70d408380e61a8c330857b0106019c77540838e5204343b9800900e61a8c2bd857f080e141c6ef84b71e1639fc10280e080cf1a2c239405f88b2316a024c47f0d9100de0bf80370077033c08740379a9e374c01b87731c523adc2038eb2806f01cc35180070fd2363c33084131d6500cea3683de805b01cc3ed86a280130124004803b005a09dc9818007082600b401d8009084a060c3cb829f0bba09dc982800d26a24c0c00385e700e61a8c01b81570bc6088c1f0857d046e00cc0828f011cf614cc7738e5b0b8a1a5c1e7825711990126016800904ee178c2ee9305001601cc351876b0b324dd401d9303000e356c2028d56806f08b4004402d8076043401d80730d46017c01b802d0e52001c202813d1c2100b601b805f07da00b403986a30af61e4c86384c71c22101c69e403780be00ec03382f7117201ac0248407006d019e02f803b00ce01ac003840d009101ae03986a3098e15ec2bf87290a0d019e019805f07da0b5202fc06700be1dcc00380490b3e104c01b406780e61a8c2bf8e150ee6001c69e84131c22347c26385a31065017e0198ddf05ee3c62024c0331aee0bdc69c403780663c0417b8dda80670024170803a8013002403986a3099200240d4803a801300240198e271db60bc401b8df6806700cc0048e0d05ee067a01bc10d007500ce00482f305ea04e2016c0730d4611d425f84c1027d002608280730d46002401684bf0e0a3ab2016c009020a01cc35180331d5a3a8c74885e11a9600b4003841309ba3a52016c03b02ce04146e7802d016a0f3c10f939b263e06d474a8251001601040c48d8b1d3204dc028803704da394201bc57d0ef61f6411b80371d3900ce004803b02ce1e340bc857d00ce01ac1ba8033043e175c9cd931f036a00c4128800b001a003c0208189059a20a478c85b51bee3cdc6dd8e6d1aee3c041e58051086202d409b877b1e4a1f6401b40338f1a05e4035837500ce002403986a30afa001c26a808300be012411b82f900663c9202fc00700be03046bb40838f1a05e403583750012017ca368dba80bf00ec03986a30d4e178402f406b830601ac05340339aee04dc01980691e6e02d41e7803b0166036c10c8e4b1d16063c131808281b74e6c060c4131e01019e004803b02ce01cc3518ed31bae3b6c1e780b50d4e019c38f84c929a1019e033806b1b26217476680690076059c6eb80091db6354401686a7000e08cc2f380b30402063c06d87cb04fe201c9b182fd059600749a8406780123b6c2f086a7007601cc351878d02f20dd402fc8290592003c0da83411ae5002602f84d505ea019c6c9806b1cae0644004406b808200ec3cb818304d64c149ca85a504320a7c68640098afa15fc01d8167018211f402f84d505ea019c6c98ed3016a1a5c1e780070b8a179c08a87f51aa200b4059800900d61aac76640678afa15fc01d8167018211f402f84d505ea3b4c05a8697079e001c2e285e70066067472b819100ce04543f987cb0166354208ac57d0c5a04520cec05f09aa0bd40ce8ec904da178a0cec05f09aa0bd46a8805f02bf104c00340c1820a3a4417a8dce80bf175c01d821f036a002c0c4939b00be0bd40af8ec880bf175c01d821f036a002c0c48167273634e46ed84071bbd00ee082805f0f1a05fc0bc87931d1a0304762819d1d5e0bcc17a8e091ba6135401d832722f2203c1ba419d80be01cc35180c11d8a0674144805f0afa15fc0828e8d08fa3af40608ec50d2e0f3c00385e70b8a06ec0e382d11c1213549ce84a51b1e09a47298191046e09dc75c85e30c5a3acc4528851085109a613487c485a3071c02f80c11d8a15f403986a30af60bdc6178dd2838f01cc3b586a28377177402f80c11d8a01cc351819d9c120bdc1fb8dd28183017c0828e8d00e61a8c0bf8793037608cc0dc832725f203040ce87690bb21a9c03986a309921b7a060c05f020a3a34353879302fe06ec11981b9064e0b2c00782c90bc24c14060878d02f22bea082c1c705b60b6402f82dd05a20b4c70484d51ba601cc35184d702090b466fb8e2705a2130a169c0730d460b4c38f84c927bd0b4e03986a30af615f426a88b90fd2135c69a8d7e838f017c0e382e305a63abc76d80730d4613240d442d3838e0b4c02f82e31d8a030603986a30ed20302169c1c7019e0acc03986a305ae071c03986a30bd60b4c00382e31aee104c78082770bc50b4e169821f084d0b8603985eb0d450b4e06782b300e60b5c35141c78566017c03986a3033e071c6e982d305af17ac30142d391720a260c185d705cd071e02f8289038e0fd470441c7838e0a242af813885a33b142af8e26851301cc351885500be0b840868ec4838f01cc351885500be130c08681c71d8908b603986a30af615f4563413980be04e20cfcdd700be0434757405f865605fc087805f010f01cc04386a280bf067c11685d703060a240dc82d305ca0b4416b82e900be0b9e9ce80a680bf0cac022879302fe0c9c0ca878d02f2017c74842d18656067c11682e5008a0b4c3c9817f0512)) (q (ReplayFast.packedGroup 6 0x20a17cc42b20910bae03a944700ea0926128824885c31b4432942498da2170ca25418980d60d4c2f780850cad01d60c4838300ea1a2c124881907ba2a741d082e104aa0baa170c07504920f7440c83a1070606243458337153909260c4838300ea09441de8635049242ac17082f883130e0c0c480750ba20f1c12a839910320f747bc83a1080e0efc87d43c7870617440c480751f020e6440c83dd0742101c89783bf8be236f21ccc0750706174412887c307790e0e03a839910320f741d0838304aa43fc2098f78870701d41cc881907ba0e0c1d043a38b4616b42d780131a510e6603a825107320ef440a800d290e0e8c1318f49082640621dec44104aa098c80842ab85562c9a1d1c07504a2405c7c08257082643dc8968b6f10290e86896825521f10e6689a8263203d0e1e2d181ea85eb17ec042407585ea094c12f818900ea20641ee91a31f3e104420391a92a22469203ac5d104be09441eb88150c6a092403a82f905c2194a1c2c68b015d0d46007822c85c31a0c40a86351a1201e417042f584a6097c1a8881905e90d4612f825107ae3e6c40a433d867e52f2169c0850b3106260c48819067a06241698251015e20540069487225a0d4419e82d307073e04209913486b32fe4235433d831220640c48251015e0cf41a8c2490d160884596433d85a609841288189102a0034a4390491e9e104c82943038d060b8217cc6d5165909262f98005102a18d42e8801500f209241a992e90e820dca0c4c2d305f20c0c87b8257202e0f74896822904423e040c4868b226217f4205912e831317cc2e88e0b04a20624203833d225d0c0e17c82d304a60f5c18183dd234608847cf83510d16104454e43518be6174472a82510312101c8d2833d9e460122181c22905f30b4c59682f921ee095c80b83030d1644c41ee912d066f10447c0430385a6095c80b913507ba44b42098f8085f32cb4169825307ae0be43458a9d07ba468c2088f9e85f30b4c12983d705eb46ac1ee91a308263e7a177c63100910bae2088f7885d3174412882e78972186a172c06903d50b4e1db82d285c701a41a942e1800a184c2e8868900d60d4a16dc08301250b4e169825f04aa098c87a881920290b5e227815885ab02fc01342d3a242094c130919b103240f2134c26906a10b467c78bb685770bac177911083073b440c18ba6807300e4a3142b98eba02d2146c4ff0a3d051e0a383270bde186a144c3a92a0509a617b883c847b44948e881ef22e107de0fb820321dd08ce5da8461175908b604382ca844723b467385ef0c4108561cb8c9e841b30245fa8ba518260e2c5e7420189fe14920e6c3b1039a00da0e3c121004d06ee1ee80ae8353446c7d841a78ab60e12018c09f0062029a0cfc3b301f200d2093c01d024e4cac293419d813e00d20c8ccfb0b0641da02cc68d2379015602c80550069032e06586b10385052e062814b0069063e0c7819121ba129c862419189361274865418fa07243820c6c42f085a18ec29141898ba20f54186418596a22ccc0c1c33502c10006000857480af000402b417f800214e20bcc0010519059e000932882bf00046b7413f80020aea09ec0010e4504e600082b8826700045c9412d800221d208bc001264904560008ca0820b0004878406d800201b2079c0010d51038600092e081bf00048f940dd80023e8206dc001269903160008db68183000468d40bb8002356205ac0011b69021600080848167000462940878002519a041c001188101fe000843a80e70004062406b8002277a034c0012789019e000872480c300041e9405f80024cb2028c00126890126000931c8077000405d403780021e7201ac001030900ce19582150292464a018c001011a02241dd8091076a027c0c28c410236074c5c5402d80021aa472340098002015c1ff400796021522000c00700e61a8c0c18031099600040534007800e0cac03986a302fe0024265810e801300cc003802d041200bc19580090f0a15ec2bf87930a0e1c0439593c90ee638a416a85cd034e1ff44578837067a0bf401685cd000e0cac9e4800900e61a8c2bd857d0aca159c3a580e30d8a1a4c16580f28067021c018c2e5000d00b6003832b02fe00ec0198dbf00661fa40418d7e800f00cc00380310fd235fa003c037009200b401a8051021a0f641e4802f031a002403986a30af615fc20984070a0e001c24c84c9096e1dcc16a8f0b1bbe02d446a80e101ba045c03087e500fe1f1a028c02d009200c42098407000e1dcc6ce40358e52057a016c037005a3394035810d1bb500b6024802f031a00c400480730d4615f4067823700be366477383cd00d200b426484b71e023bbc2e680b5006a001c05983be806b15f411b8ee7079a00243b98ee100a21f8401a402d8062033c016405f80e619943514049806201cc3518067019e01243328d568093019c0188d330012017c0248857100204cc1308d4680cf00dc0868d3880933f9411e8d5e806300cc00480730d4615ec2be8661006234f46ab85cf007a020c69c805f0002132425b8d771ace02d403387ff0ffa1f9c457804901bd019e01880730d46020c69c8001096e359c05a84c91aee1a5c3308d5700be00cc69e803d0b9e002409986af00e61a8c0198d3d0af615f43a5856b02ae019c6a8400180e61a8c3308d57010634e402f80331a7a) (q (ReplayFast.packedGroup 6 0x6e40c9875d0ec63afc21d444d80b22cb41128229067e11321a0c02f04a20d02226c059297a0f74223c05910b2094c40c8152863b0ecc6fe875d0ec617741fa8f2d23ee00dc1d29275062b0c7418a822686831d743b18340887701a406e440b8ed60c121ecc5dd069e0f621a0c1b903260c641a084b1006d092612382488527029401a4249a15616b406e405980b2511c02c824884af0a4c1308257081610ec2068f78887f0b3c01b436389f60ff218fc43f1ea6104c7fd426380ae0ff2068c56f0ad612dc23740c184fe02040a6808d08550166131802f00b21d8c3ae825105de0344323827f010218d41da866d006e0b3c1da80c127e103461da87c30b46034404f819d053e067c789424584fe02041da8037053e0b3c2fd81e880b3094401782ef04c60e9c1d7824506c619542cc866d04fe02041da809f27e200d402a81e901fa0c7c0468059006d1106336827f01020ed43dd84b5006d10fe82b905f081a3d4221dd01b04ae43ea1e9c3d30876094c21f91b3095646da21fc4a9095a470221dc43b227a12ac8a0443b895212b48aa43d3903a171c1e9825320fe41e2216c4a9031d108e0c784ad23050c160ba87c885273ce412983050815098e1318293288d0ef631883038e820d4a14dcc1b0df20d4a149c293005e0fd4a36829b0432529a14dd3f104c5018e3e98062852709440178225052608a4131866d0605098e1288263005e0fd42ee827f01020ed49ce9305001e108c14d83bd168a0a740ba8425266a056a14dc42304c609442ee8219053505fe0bf83fe885310a48648f73080e433a214c429082610147b444299ece103485f4425874a0ebc3b1822d24e9108e12882630bba1f0a167c6fb0dee0d4a15bc24d0b6a0b3a0b1c2b702c6104c45a44218dfe00da205d0ff04ae407a201d12504a6467a1fcd12b04a646821ebc03706ee021c37f43a186c20e92181c3b5053a04e4177c36100f2234a131d42704a24b6404f8229076a00bca2582631a090b863ae8763006d098e1b0813884ab0e8412a8fd308063f4212ac40b0822494a035c5dd0da2195a017c02f00d60944a32406b80d610b4128802f0bc600142ee9305001600349a882e104aa109421183d7080e10a417783f884ab10b4035802f04a21774982800d26a20b8400585e3000a09541318d851e96409c2088407205640a4177c68b0be235f4177925085c301ac01782510bba4c140069351085a178c170842307ae104c21042e180d600bc12885dd260a00349a8842d0bc609541318f4b204e104c817421b9bfa0672035c02f04a21774982800d00d6086c181844100d70944017843b05c20af421f8251005e1774982800d0876089c0ea82e10cda0af4002863511a60d4c03587d51a510c0e99f93210c6a234c0ba8302888300bc12885dd043610ec15e94a51e5a0a7a035c68d00d510fea52935480d74f2c03542e184a20b84017443b84a200bc10c8294885b51b4017442b876a0eec0ce442987ae108c7ef841104ae41321eacfc32446101c91242ef85de0f52213c181015910966c882571ca9108e824825723451086829825723550fe6825825723490fde07f8d8882a73d7c1fb81531f450fde20284071f510fbe25a872a8637042401a4025804a0c6c92943eb9e9a411a1f4d223244e10cc91443e182be04fc32b43df9bfa05621ecd49126090ef633883bc87af3e7c12b8f4e87ab0e0c32843d3a11e424c21c9090879f06e40c98087063a057c1a943cd8ad615bc27f8fc085f33ef417c9256879306e40c9803501fa0372170c5dd05c101d603f93ca805f01d4128802f052b4fc414a429b9e5a0a6a017c075000a09441e4802f05d7174434581891e5a512a017c2eb07ba00bc2fe885887973d741e58f83082a44fa1e5c40f08223e321e4d35d00e90f1e0a78034852b027c14a4337813e023419b43bd8f221e0c06884b10c5e4424289872a860b406c2068f4885d7509c03a4295a5b20a7a12fc78b060a1db20c4c5d10c6a0a5201ec03f00fe01bc02a402f80ea001412882eb0c6a00f4336802f1a0a097c2e88689077a4c840ba8188877b1a2c34485d11a0a19b431a80050be60d4c9c5806a84bf00bc1ee8075007a097c1de8025235e494a1dfc5d9055a195a1dec07504be00f401291af063749942098fd285f33ef41df402f80ea00f49f88075007a19b4175863504c2097c1da800504a20be42e886890be60d4c070808701e6415481d904f0cae1d2c1ea876d1e9e00bc10286a109421294824941b20190be601e826104be01d482991af209610347a742e398361022156c6470f6e05e43ac82e2807b0bac31a8075000a094404f83c7007a174414ac2950ca100f617c83dd05d6341403a809f0c6a097c1da82510caa194c1de874b0b46176415681d300fe00f492e8fd124be42e401782f7081a494c9fa84e924b21294350403d8e96097c1de803d004a0c6c209928324ca42ec17b84ad0d424fd4274927a8637009401e8f651fba3f4c17b84ad0d424fd42748fd6855b0ab40b98f1306364efa17cc2eb0c6a09448ca82f8852b0ed414a85f307310be612f826120a60bac31a826104be09447a7841305f10f1e2e1829e855b01c403a83b504a2020c01a809306ce00fc67d82ad16850efe939843924d10ef610382051fb50e869308fd5080e495a1ccc61b070712d403043378776) (ReplayFast.packedGroup 6 0xa14078826504ba43ca078c00101e10bbe1288d8106b10a160008cbe84af190432383c5087d036e1288257050a0d1406d8447015d036e0ca87bb0c32089c0dc81930bba1a141ad803701b612d436882ee86b71d74318865685df186411387bb05de00540ed8d53099a0d6a142c2570c323c4212bc36128da0d84142944704a20e8c1148225067e095c9c5921b06960ddc3db83a684af06e40c994470d1a0e9c3ae8256874f06e40c982e51d8610ea1d1c3610002184ca7d83dd03510dde0dc8193017616640f583131b950d86142944704a2029c0578dfd179653dc04e868b0d1a0d841fa85dd294e4c1419f800f084a08b420583a704ae0dda1b0c22504520cfc177435b8b32511c23543598002393467b8d8685df06e40c981eb1b4e0b92155c0a7013a026c0ca8227294e17f40228449089e1964863428584a2360417782851032027c09c82851032027c038825105de0664056842b0d164d8214fc5dd27250a1612880a71cc6027c1d14231859e0c920e4c2cf28fd062627290c680c3174432b4059849a4c342f980a080930a8c110400180b209440248001053e2cb2000c001070a0162017c3bb052500060c4825100b201240178061165a1ca41da84b10462358ca2588730be64c6c0e4836106b60002030c04904a2062402c802f05561a0c34485d1050a0c743088719039a0f741d383a50ed601840a885968557012402c802f04a20eb214fc6d12329094e84384231d0d0626129804904a20a1402c802f013e1744368917b053e512c9ee81c908820622129c049165a09440178059063a0a1426c8359075a14147f786110d16206469284fd08020aac2308252875b1a2434582b9884e0ae21acc08902a202341aa42b98ba24ccc31082b90cad0c762eb936685d3115c056417d8f521c3a0abcc2518b231f44388c9080930ba4086817d014e026c0ab831d013a0ba4227809f29ee01640178251075e0e9439e82eb044217cc2e8835900910bae2eb94c885d305f40ab94a7068a0ba20bec02f04a205f41758107007e05441d283b106110bae02c817d068a087c03e815705d6136403242eb80b200bc128840282fb00bc02c817d075a08840dc819302a200fc1288109061105f618e8059005e0944a5280ad02fa0eb4175822082fb043c0be91e92796016401782a31b5e4e7411042a38be603720abc05902ae0e12100c4eb09ee0334a0e804b08ad055e12880590c3212c4309802f0d160f74a7584272716446c9ae8819088e0cac10f833f021a11740ab945f0402066c2d88b7f1396094a100c0590c32185c309820100b21a243458251096200bc12982a3183e0f4c3b38409010e2dfa1e9c251096200bc32b83a7060a18c41eb84f707a61192129cea904a63cca232cc790546312c6248c450c1e310a22ec0970849111e90d842700da02b42cd94a48807174492891d30ec61d7408243f9852601be01f806e85cf174417342e985d201621d6c5d727390c0e18284da80a30ec401b805106050e8e40a82ef1b02026c01a4365a8021cac37981ea8683030c116431d8546020218bc7471e110c560af874882f317640bc86de861301b4049430581c24d9217fc5210e91095e2cc86310cae177411280dd06ca0eb49c1424981e64ef20a4c10d02b50166124814900b200bc12882ff015e37f45e594f7014e1a3404d8d5304ae1774205830503624c1432b83e1001e18c41848377074d0c2618a822c84af0944017824905fe53dc057868d1bfa398c05d847d00b2029c04d8d5304ad0bfe0a4802f00fa0224a36808d029a054418b82ff07ba01941498251050a0fdc22342ff84920524017815704a20534213921b017602b418b945f011a016440c946d050a0aac7f783a308ae079c75282ff0c8e4fec18e42ff86960164017825106120e9c84087bb06ee0bfc7b1834704ea061420183f908ba3fd218bc02f029205340468059103251b4044824904a2089411481970372064c02a80270682029414983c9062e11942cc43418372064c0cb8059005e09441a583a301ba0d0417f83a6861311fc34841498612092423780af179611c402c802f06f209441d783a5050a0aac7f786470c8202140d884b5059e0d1c0a481851eb111fe853866888df016440c802f0612507c1248251075e0e9414287b70ece1d7432386410762349423783a30d2211ec69494112372152c09a9497063911f60bf8da707fd11be9e682490d1a0f740bf8446861309242378dfd04a200bc02c8bcb08fa06541fa85dd06124c14006800f1aa60ebc1d284250c820b3c042447d849211bc057868d1bfa016411282290372064c0178251075e1d741a0843a88f312c4042446f84a234941248059005e51b411282290372064c1d787b70eba0d04172434b8efe0d2a235c229044e1774a79444d80ae10021b1c36308e50f6607086dd0b461bfa1e5c05503c50c76223805904a20f2c88d82530b5a33046904261852601b4095424980b22cb4226824904c200bc12885dd08d64c140068815063909861248059165a0944112822906821952124c261104601642268dfd165a094411294bd04ae0924053426180b211346fe8b2d005e0944130846f0bba0fd498291f7001a0e9440a83d924e911be02c8b2d089a0984017825108d737f499a83f502b60eba130c059044a52f442c8261063d1136a36844c88cb))))) (q (q (q (ReplayFast.packedGroup 6 0x7940d981e2863311440dc819303d203e418c8383288e19b404f819d014e0e9c05643ad90b210a41788024874f1a341d68d04870711440f4831300b207b40178f070706116423883a7021a0a1c42c91190852081c1028fbf05be0fc21dfc2a506150e9e1959337021a2ed40b08411230d0e0e22881ed1e0e0c7605782f587ba34ba169c0a10125070e33694470386166417a8d04847b01bc18d41e983da0d1c02cc1ed047a016430881e90cda1a1ca0841e980b207a4a23809f07ae029a0f4c0590c2208f40f6868b282101660f6805900664f342074059847a07b41a180590cda3c0a02cc34303d2113402c41e983da08f4a23809f0da2029c43981c30dde0b4a0e1c1e90706349202cc1ed047a0d0c02c92fb0372064c0cb81e3079607941d380171bfa16b42d79119038601bc1df8410847b1144345823c860f0c749b68e63109105ae0b58307040a080c7c9423d805e11dc22886150a0a07b489c823c88ef1ca4228445d97da1122228c44d1d49103e731840e889b07b4a3244418ba2088a164c35f059108f67c381f7847a07dc220444781120234013441198ca365a1f0c00507c2029497743e1814e00d4046811a823b047c08e426587c2344c13243ffa14240cc28b856487ef00bc34880b9090501663dd81971142511c33686d128264bf40e680588143168c2d280a11e26020c1264383a88e027c9f880a11e26020c469433b95462a6c5528aa715421b0423b83db0e1a14b42574315833e0b3c096411d82ee0cbc08e831483fb0e441c78aac83e307c410481fd21d107c67c081f11f29053ea2f85f1088e053c226433397e63d64608414f829e0fda12cc1871026324c5e242459776105c54d41f388a20eba06dc19301b607f40f88d3a81e30cec1998bcc81b7064c6a681f31c0d016e5d1926317e500be12880db28ca036c000802f000a03c402d86410c8e0f74122868b0d06109c1c185f11f6109161ff805b0c8e19043db80f1005e001406d825108ba1a140528259288e21cc19b873d0016091212cc3dd000220648a18001082209648c784131f39104688384131ef50ffe07883dd005e00047d791d907fe03c41ee802f0002092a1c1c38327cd016e078800100b61a2c1ee8fb100b61a2c03843ff8d1610448ee40718be2446a02dc0f1000209441ee805b08ba01c488c405b81e20f74017800500020944125825d08ba1a3434280a50b32344c88c83fb00120ffc27784ed065e3494041815f00b613fc3a4445d81e20f74000911c81e3094401780f10c6a3e9a1cac38d072a2b3a1f3c54508b90df61be8393157d016e02d80bb1a4a020c25142b9876603f40138035018e0ca20c2c0271d76048a017c25109420f9c0c282b907ba126401742b98572125224cc07d0931085e5ab8b750ba62dea0c2c185042e09442508599057200040538bbf2231004e3dd8d0b0026176439544a78596372a251c11f2705128625084a3057206143dd80010d2219ac0dd81a889470ae40c2876700fa1d743dd80db00021a141ee84a30e5600dca3b8064894b525c03244a38dde1bc41fd911889431d740c28bcb0c8e19043dd82b9000253dc01b86ef0de212d41fd8011290e446224ec4f728e1126e43c844c89331d34032402f805e0eba0c2c49b09320f7412881850b320ae4000814d1a4a0ffc88c449b89320f7403e8251030a166415c80010e9a01940049118893309440c2859905720004a7b8dfd00124464a3883af098e4d5a0c2c2b9030a1256000848383764472221c44319d2336429b8ae2888734ac221447fa61e043a237cb4d16562df45b6842588b621c2177c2ef151a14fc54742ef8a862f0a0c2c75d0c8e19043db82b90d0a06141d98037059e0044a43846e830b1a143b586410572036c1288185290e0f74a38800f05de3e9c6fe9357084911f65c1853b152106160008347030a00ce019942c830b06147ab446f87660004342803722322e6c167446581c21b5a22ec5511521111ea24844c86b72cdc59a8b3916822c843158b3e85730ae4345842706b5073625a81cc8883442c8b181f123a10d6e34185d104a20d6c09e42b984a21a2c34480db05710d665a88358818b00fc0624415952a0cd454442b59f4a0ad420a84112471103e6fd810e856b3f142078fcc8363010c71f945e835f06c40d785a30569102e0ce941087ef349420043f58c7a00da1ebc7170f7606646fc81cd027a18f443943d3967a2ccc5908b4107162ce21d1cfcf16c506ce2d181b2819303e41d986fd037e045c01b80c907450eb61b68036874f07942ce81e2874705cc27b84f10a3a12521acc1850676058216dcb53066a2e32125d1e11f5e104c8ec402f811202340a6802e80e301c40cc80a5235e0b6c125800b0b5a0ffa132c5ef0dfd036e1ac80af04ca09442ee939301b50a160018d4508263a1206dc3a304ca1774346882301b60a14000825129ee37f498282bd001600342bb83fd07fe05fc75d84e90b321d6c3ac90330382136c86f43a384ca1a2c41183778002446219bcd05103201c419b8d0e86c3076412b42db80e252641fb82da850b0a140578359a8da0992142c26501b6000441191d90d1647842098fae84cb099414283dd044a00042fe9118850b1a2c13283dd0c2600040d4426584a2398c6fe94f701b603c431a80a7033a42aa12ec0011c9a09646ff40f18002) (ReplayFast.packedGroup 6 0x13f4750923c80f71eec014807b044e08a408f922d03ae47a40db8364823f00a403d80b7019708a42cc806b08d501fea09869100aa2a7a03dc505005201640178b190f66062c03f8b1102ca032c583898b00f501fe017802900b201fc0f7411783a24fc207dc1b903be06bc58340b78c3201fc09780b7044d01fe3db807f0d21032e9f887110f6e504c05bc1b903261edc3238641055a0fba03fc66b0a9616dc266406f974630445f9898b180d018696e8228805301640178675065601bc0cb81b90326068422c84710bfa047c10c821d068a0cfc03087b7016e09fca23866d013e07540e980a70812190415683dd00fe0cdc0438029223221646328124816f00bc195811f03421164238833f068a01bc0cb81b90bfa087403087b70432064c3428641055a02dc5cf8bb517de2f244388c0301f6045c204933709ee17ec06590c6816f00bc0d084710d0a01bc0dc81930656065c22c811f068a0cfc03087b70c82191c1568e6906f202dc2fd81db027e021479583e1020e15ca05bc1b90326065c0f580dd078a002c6fe89610ed901860f280b7006201840fe8e6883cb2ed46088bc918261eb43748391061d078e3db81b90326065c1b041c3853600da0d8c1fd00c1047e0178059034211c40f1811f0cda1edc03781b90326065c0d886d1288e01bc0d4c1c31f4d047e08f81a883c7068419581648363077c12b41af86f2154ca2792210456106458b81cf161a0e041bf8b1f1be62a0a0d0c06f0372064c02a81a1043a0cfc056938b0696027c1728dad01b9068603781a10be64c6c05041a180de015412287b71a4e035202ac1b903264e2c02a412585621fe40d040d58372064ca089473069601a2037c06f27e20cac02c802f01aa11c408f81a9067e11c422c93f1005e06c45cf8bc9176a30445f787ad0cce049455488e9108e212c44388cb10de139c60184530d8213dc5fd4125805e4fc42388b9f17de199c04c8be3182211640d78601024a233c43784551bca10646f98c0a836311640178e6906f21a2c11281af28da19046fe8fa727663caa0d7c1e5044906a61958b0716120d1c5888b190132199c0f1414f9c621cd206ac06f0f6e4fc4195802f035e035419f8a43015e08943008613029e517c28084fb0aaa15840d88529212a134c0fc80af012e4e2c213802f067606a412c84b106f20e3c1bf822d06e62ea20fccbcd17462fcc5f38425180d053e06a8a43044a184c0378427067e06bc3db93f1005e053c4c08b9f17922fbc26981bb1f0e06a443884b105c6300a0a7c0d51486089430b86130c0201bc056809d27720cfc0d787b7065600bc0c5814f04663e1c7349187190a0de41bd84b10dc61ba400280511779053e52193f1005e2f345d18bf302c20e2c6038461065600bc5f381bb1d52043427b8f5905e20bec5ff40d5835e01bc3db93f1065601640178b0716120d1c58883b30132199c0f18b1928be140427d856107ee04345898b0f1d42053c54180d508b643320f1cb1d1eb21894230837b162a461c58686fd08f106be9f88059005e141408fc343068a2c645858b0716220e2c03dc4fd162901be9f8832b005e086c037845908e2059419f80b7173e2f246098bb518222fbc5f183310dd21e8435f866717aa0ec40d789810c021a3c343821f0c26185c3848051119e23443c4888910de21342739189289e37944748c0307da10646058aa901f62fb4a30811f00f6239411a8879089e3c8499e8200835f00bc23893f108b2059405b8bb5182630445e486e9044a14540c381af155102de0f18bcf182e2eec1068be90dd202dc27b8c0083c739a4a6083790722078c44b8b8f175a2eac03d8867201105962388059005e2c2458f8b19072207e2037c21b27e20cac0178269060e0cfc3098617015a109c057938b2436002404e806f28be1ef427d81b11f6212c4132406f8c0201bc3d6831913022e7c5e48c13176a2fbc37486bf072215e43338709119e231c4688889105e229c426872f078223a4605816515523ddc6d880a9088e300c159848b01990c660c5823305a62f3c5fa86e908c23212119cba704663c32183c21b04d218041958059005e2c2458f8347163a1afc1d9839105a62c64a2f84fb271a3a840a780af1e42499a169c6bf18323cd2134c24514860892122c21b00b200bc049cb09163e2c7404982451631024e0c58092848b1ef41fb421b86560164017834503df2c2458f839103dd07e602c802f08b2172c58741ef805e01642828b191eb22c420f4c0cf04d10796a3682bd1bfa47da0f1cbdb17760e045d441af832a344c2cc85dd28da0af41a9930507be18d4318800f094d024e1c8859480df058460b8391066501861228bb480b307b40d78061060e036c02c85f3012647a40d9806f1bf906ce6818055033a079a02cc06103da06bc1838059005e05ac22080f082d705ac8818f7f03f2439a030c1af00b207b403085f327cd02860dc81932716102a049c1af00b207b497f93b50016005404e9447014e024c05093dc80c3018434581ae80c307a40d780ad013a4ee41d981ed00b24ccc191931f005e06ec0d9945f0f7a3ec425890a7059e04fc03041b39f0e4d6c75481ef040a3e5a0d7c1ed08a206bc01981b31bf647a20d7c4510372064c0f68319036603e40d79395043506ce0f681b3288e19b404f80a726ce36ac02082d28367)) (q (ReplayFast.packedGroup 6 0x115c09e836f01a20dd40e7933d0e5a136c0a4806f01ab07040a0839101a9050626d8d1718a22c140a0825281ab053c2a880d4829f136c5818af323622bfa0a4cc57193e207c0b0413d8736059c01281bd0199040e13e9503044a03443b885fd08760da46328c7b18e2327c56485bd192a0e5ca6f40cb815e1a2c086812507be1164053809d284e002c0818823068e13f406583fd004901be0378cf4824b0de46fe94f7015e00a4a13800b0656190c32487cf04ee2f2c345868d02060d141128305032e17f421d80dd0e5a16bc1648117073a0c5c99b811f993e2b242de80d5830e035208bc5af0f1237f41d49385029202c428b90c6820702bc3458dfd29ee509c00583cb1d4a03b427e83468197032c1c8838f160903ee63d8c7108b6032a076c46f16c503563d384f4819731ec62b8c2310e2323a058c029073a22ec3a481a70ab603b40814099805209ec1c24093851600e2037ccd918ea2b8a035c1971d4a252a005c0290c96002a01cc19300060eac77485cf034a34743fd8d451a86208414082b0801700a4065809100fa0264002800b0656192413c827301260434085803908b21a2c052868527f61a341128065006a0354090841f045a076c1de8370807353ac01482790c92023c04881ed0b0200bc9c582e900de02c403583dd01f600e483d8e5f0722105c4c1403980724a6a07dc6db090e4d9201cd14d21ae4b5c57c84ad007101be1e6806f0c260d2a06bc51b0ad5032e00580990b020cac01486430126032c05784590d161a1434680a7021a509ca7b8dfd18da0c1406a80d10ee2001c06b826d10460dbc99e807509b602f473440d7800e09f4112822b037210ec1b480b7062233ec89940b7800e058477b8897102e219c05b40d591ce39a2065c099021a0f7a05bc0b7082e31dc6408c991bca30a205bcaaf0aa62b0a04cc099015309ec014409986f20cac05784591cd1024e1a2800a810b1ca41a3400b8052192c005406b8a52001c242806a80eb460c21193ed031d01ae2c0903100d5002e005834680b70da413e400b80161ca40028379032a065c1958ea512aa012c22c85cb127d012ea47802880171ca403a804b021a13f428188230f76160401486850c9209dc13693cd036a016ca7b8dfd0016003c1fe822d06de239c012404b80ea11643dd8581065600a432186850c9212d4086872109fa140ca38804b0ade024c03e80a504f609cc0328139288e00dc73488e7039e0dac18883d31d4a4bec04240938f7600a4a7b80a71bfa509c1e5809b013a0ff413380510511012e28184fd021a042c3dd8029012222ec6dc94f71bfa012c0b380370292115c14b83570ac90216003911910b2081c102900480eb1eec01483c306961a4400b81bb0f3205fc697406f9a2215aa035c7c10a82150c57440698a8a151c55d83bf152d01863d28d6d0b11016e7278f5480b323940c24029805e00a4034805900b601ac03a8471176a0ce460880b700c1016e02c8069005200bc035811700ea116404987b7016e016c3d5818b29820ce444b8bab171e2eb440b88670132199c4c58de517622ecc37e8f3b0a9e4d040dc80b9051d016e2c0818b0f66530403788970dfa3cec2a788170372021405c805a812701ac03a8459005201648f480cf022e1224034802f00c2024c3d591e901f20ecc2c0818b29820ce444b8bab171e2eb4433898b1bca513c5d88bb308321bf427b854f11ca1dc4080844f0add024e2c08be7182e2fcc5d1818b0f6653042a28d6b00de226c1f681bf09ee220423a8bff1fee12ca03ac02900b247a407c83b3091202b4057809b013a00fc08f406180b200a437993cf0c32140c11c86a700c101ae02c8069005200bc03580b7030501ae034802f030600a402c8619019501660348059005e01d402c802f00d21ecc0354075963214146fa406b80d637d407c83b3005e00a402c818b19ce2c4427e8b1513162c1ca23809f03ba067403a80a680f7015406a866d03be4bf41e7406b80b200bc0348b0b065a2c22034c0690d1600a40358489015a02bc04d809d294a112405480d680d701a4345806b0f6e00bc014805900d201ec5888093163214045898b0f0376116c1ed923281272c74300818b08c2474474f90a70dd24f741118b0a80d70164017806b163211c402c802f163e01ec58e806b1632140458986bd09f61ef403480291d4205bc8e68eb5248602e4853846480d700bc02c8b1f00f62c74034860105a62c22034c07b005200bc049812f044e08a441185fd00d6436c05c81e30c8201a4a238fa700820cda034c7b7005208a407d847100d21e24a3682aa80d3089c0dc819300d211aa035c06b0125047e227830880d700a411485dd00d6166423594c923d103ee14f80ae812701ec0148059005e24a458e87ad012611642388b11161e2c64734818b02ca461c2c587b70172225c3238641102e219c08f83b301f20b3c12b80fb064d047e017805900f62c743d6818b0b16226c4658641112e1edc7348b0f16161ba422983b90b8a181408f8b07288e06a49f8411f8d6a219c3a583790af224ac49386671bca513c4538b17083a1a54844814f0b41024e03d80930c8e1904694848281270164017809300f700a402c802f00f6186430a86111252047c3438165078a13f4750816f1d6a04f208fc02f00b201ec30c8505163200a4588807108c2) (q (ReplayFast.packedGroup 6 0x2c0cd8643059e192c00683b30d1a1a140438037023a05649b8805b0d8d014e05e908707fe07ec85b40519fb2477c109927e803b4cec3a482cd024e003c0da950280233aec11b801d2655003600583b3005203e419f85bf021e190c32482cf0392014c08080bf03b2107c1e1848d17961a34043400b80220034005802900a2184c03080910116023c24480f50776156421580a1014a0a4c1e487950cb2033c27b84f125c6005c9dc40cf8a0e05bc22e40a180520184047808b0016003424480510ab210ac21382a300d709e41104061870a01460148051288e027c02fc273014d0146014800d0016367c006800b0022089c1148dfd015e53dc34682ab0f1210ea008c0290c96003400580290c32367c006800b0c3200a409785ed047202bca7b801e801b00a4325805106b200440308029288e09bc135943300a20244005800d08b2239c02f8102801b00449f8800d0be63c4c050405fa24247241028fc2802301441ac8010805f031c01a401180220034345802900c209cc13d80510122002ca7584d9005e01ac0e780d101da491c91b8433249100460308029001a1a2c13c93b500a2002c0fb805f00222d2202fc00b001a01840148279276a05aa028c02900c2017ca2394331a0900ee01b80a50052023c045809100a213fc1dd83550076098202fc00d276a185430887bb00520184048800b0c861a0c13d82790d1600141a98511039a109c070808700be444c27f835b02d6239c0f8406b91ce0fa2030c3850019004e7319371021d00462338cb4801b004c0358005001a0044014808f0116024403e83b1001609e41398033039e018422c80a50d0a1a340778b4905b63fac20a835501da1e940678ba1063503be1d8830501de444c5a38b41082e2a1a077c3b1068208b4090829281db001c23e4061869603ea009c7bb00d60014006801100520244a1983b10016190c324827904e612d41f7803300261ad422c86850a0600dc39684fd01da0bbc0c5806117022d4c5b8838b166101ae0548010807339a40354013800a342c3dd872b2742004a008c0af1bfa00a400683b10c922f2c346801104ee09b41b7835103690046008803906b102160028456807300440058033015e00a4006868d0c92190c1d8812507de007e2818178802302bc22c8011000a38e403540118022002c01980291cc6003400f827d04864c64053847f021e02742278449007200ba00fc011001600cc01486431cc600341ce802f014e11fc087809b013a31b422480388023002c019800d00520214008801f000a03bca438ebb02810216057800b00661a345e580290c92190c00684b507de4d041438237010a04f20a0c39d027b36cc2b592f707d50496499832d126d03fe3dd872a812717fc1de400d801600a4006812501220d641d48093273603fa049c3a906b200cc04988e7245639ac7e14125801600341ac80290c92049413b939b26e20f7c07f41258052190c0578459001a002c019810306f2239c13e88bb295e026c127410386b239a404940ff91ce48ac7e184132445032e9258d1523a100e62b780ab25ee0f6c81f402f969236ca006c7bb001600a401786750c861924006807d0122022c13d827904e60014a2383ef01964fec0198503007205e2065c6b5000a1eec450869108f607d433586370d4a1b34473856f292e0be41468b6316d22d54221818b1ab9003601486490c861eec00580af0d0a03fc0ca81b5096a0fbc6fe94f7001a00dc0bc80e1085e032a07fc0af0d0a00a432486430f76002c04283a9000a09f425a83ef263237f4a7b803702f20384065c4c909760bfa042c0290c92190c3dd800b1bfa53dc019808507de24cc49b832d0b7502160bc84c909a2056a005c0290c96002a03fcc5702c2430c564406f80de2cec1c78c6080df2cec56a400b80de002c23887bd01960ec4042807f271603fa042c0850205032e00587bd08e201bc065807f2716109c07fd21b015a0336014808f04f61a0c002859308ae021c079810d019901fe3de8471005201fc13c82248197002c23892e5005201bc048810309b201c409280cb1f62095407f82a5072e0dfc61a40cb9f62095406582a515620e0455d4125805209ec0374123830e324c40986e71695040e005945f08e200a4037808b012235041a586370c9209ec00283f30a020f0c091856c81ff0e5c1bf8b5c81972a2c54b4093969a2e245a08b8706622d62005c06f005209ec00280930016184c34586830d1212349c584272436021c079810d019a0f0a005c09300de00a413d827304f2192432180910016032c9fd80a50d0a1a34a758225037217f40c98103039e034407f802d021a0d14181850681ff06e40c9827b000a023c04581c301fe0ef414981db0242107a081c39b0049032e014806f04e609ec1a580cb01f74e2c1ba40cb805201bc0dd827b0122002c1cd90fc81270214014806f04e6511c13c864900fa002c017867501964fec342868d0216024c149810302420d1c086872109fa03ec1168162820709e41a3810d0e4213f407d8ce102c5032e014806f04e6511c13d8279012201f4005834b2716109c1ba83cb1d4a2e245b18a9116b20f9c3d38187177101be0378471015d01be086812507be0014053809d013637f4a7b80af0052509c085800b06562f2c345868d1d76032c1a28305020608640d5826d1046) (ReplayFast.packedGroup 6 0x16435a8b4f02c105a613682730143061c23940378c8a193401b827704e21d743b181a10142065c1128168806f19143268005006e19cc0d58f0700be02940d387b908e506ae01b817d04f2017e053809d06c500de326809f00be00da0d4c5f10e5249420b8c21d02e106967f68ff9080a3f82050c673034a02841128346834f0c541a341a58ce652f464b80a0834300dc2fe85a31e5106761d888e68033006415c4199812a1ca40e54173873e112c1d886450ba209cc045808f276638940b981750242107c2ae8bed0ce60e620c8c5d10eb21d7c082418f821a01920a1c7290209016616c805905e23d8420690a881bb029c04e8dfd29ee0cfc112814301ba07ac2fd82e0830f0cfc053809b013a509ca7b9503044a03743dc873d02dd03760dc81931bfa03720c2c27d0f7216343b6873d1f36540a05ac78b2895014e02d8d6500a602d20c1c75f02ff030436e417d867a0892054c07106fe02a45ad82a5186502a615780a882f310d4565416f844a0cfc172416d8602056a0b5c473015d00de2fe803723aa0a620b3c50d078a1aca06ecd6501b9059622b80a680ef01dc75d4163839e04c4218415f8c1219ec717817c80a7014c9b2415985824f82099c02f0265053e09282f310b105260868158828b2b14635853b1905050611d85cd0b924aaa097c12f0281004655b8af515ba2bac0088af08283155c940413d821a13ec079801c825f10f42229254825b0c2c5ba4127889e043a092cef11f164a3c20692aa823f0ff400d4115822a0ce41968cb2823b0f6c3aa4117865a32b208ac161066a3152081c4d129a104068f68fb7080e47d207fc4f907f9006e00d8211047d03f66fc83f510e5006e91c801b1f8903ce079848e81f7080c1078f8881eb01049cc40f18baa011a077c0f116cd03b63058c14819f17f406740e1805e0b2a06bcb0b1612071458640d582a200142b440d387b62c3a068d10b1f6a08248e840cf9e760fec6c485f9064d033601782cc80f716d403d40c98cbe197455a40c38622064203ac00100e902f60038295184d02060a6803480eb020449482a7130900be061802e803b01d40c784ab0039028e0518d7481574bdc0a280ab0872410205cc0bd2206426417b91d681470abc05c40639dda028c03140c197f2038205ec2bb20e60bb485140b9854a309205bd033092602c205accbd1809014e38d8052816307a42d440aba5ee40fa054c2a91645028e7768d3709524b7a050c3b3087d01c603882af150902666238b76810f1c440b4407b8b4e1942038ca85054a2ae2031d2ab09564a9a030c5a30971016e2da888e80b3016417882d92159016690982df2175014e38a815f0a1d004622f801080a33cac1c6837c809f0224060404b80020e2201dc711048100de38883e480530ed40ce401381ee028a008c2a902d900363d487788017000405c40078052192c003945f08e21ef4014800b1a820d2c3cc8649179602b490d804b0122023c04e800508f60164240400b800e141400392e508e21ef401486430c9202640568427015e4e2c90d80050136023c13c800b019a106a005c029000e11c40388099084e06ec32487bd0c4202d4014800708e202bc048945f0a0215b43a38012800f002c00393cf0052192c01d8005006e002c1d980f9001a0a4c05280290122001c32186490d1a1a141ee82cf003e0cbc008810d01ae17f418280c90a0e136c28e802c801b002c07c8029006e001c006803b000a0f0c00b86430c9209cc167944706523c1ca39831c807702a401bc0a7013602746fe803b006e00e600282d6806f00ec00580290c86398c0038649003e02bc3468bcb0c9611646fe8385001a0ecc1bc8277073a00e41948037032e06cc2fe811680730cac01c82ce807702bc3468bcb0052192c00583b30c86398c0038649003e0c14053809b1bfa067422c8385001a00ec3c4872d065206e42fe8051065604340278053104609b41b7831f195e10a2029d50304fa0c443a3822b016e0854564404f8e5a0cac012939b2a064cdc3a3804e80a30cac1bc827104ee0ea418b9337009f39a408f403b876600dc167819910ee001200fc231032e0c8200ec49f085a4a92007cfc9040a4492003c00b0052001c045819b011e03f43248643059e0ecc00788ed021e02fc20f83c303c21a34342803a801f00a4325800b000e53ac13d808b0336023c07e80910c92190c167831300220f0c0078017057e0b0c2f893fb0027239c12a401187661a34342812d0525003e0058313065600a4003827b033600349e680910c92192c1e1834b057e2fc475288e71b664fec17c4007870a002c01486490336190c167864b001a0ecc00387bb19ce0d0c07f801f00f5001e00580290c92066c32182cf0c9600341d9800f015e1a343428087006e1234008800711da077c00e8369002609f2003c02900160034324800f015e1a340cd8643059e0ecc342803700221cb4043848d00b6192c13a832b06264fc42ff812d003a015c1b481cf07fa09f42b5849d26e213a427b804f00a615ac0288007088603542de404f8ad602ac69880ed00e9003e014864b04ea002c07c86490336190c167800d07660bf413b80af0d1a1a140438037091a0d741af85e507524cec36381150e92402c06980b1021e003c2948e3f06560c4c7528217210e3dbc027806326c5016e05780290c92)))) (q (q (ReplayFast.packedGroup 6 0x43c2df844903ae089c6d7814680270284009808f0116005400280070a0200a41aa80e5008311cc1e14029800e01ec0018013802600a46fd82eb021203ac08680a1044e06e40c9830880530054002801301d6039422b80ad00260434281850109ee001c014810d0a06005e11482210be64942009c0130142140403d8041260a168c2eb8073223634ba009c5030a0213dc0098017021e486c014c0070c461164019835900b600040314017826a004e2808013294a001c76c401380f60284281850109ee0054195807d00ca001c00b8cff00a2505400980292716098c12a4029800e116405280e1018600a2028c007002e072c03e806500e64d749c58cc104c64ecc0288254805339a402c4017844a4fd46979119075a1164000816117622edc5da8a9b174e1bac3048e88802b028413d802909ee00541bc807b000e140402f8dfb0a06188c00b83590569017e00a80e501d600a4244845701420e941d8823c802b017c014800709ee52d42808503019a177400a40cd800e00a4a5a850300be100c28094a509ee0de40568229002d017e01480a10116023c016c07b000e043c1aa85b30912044c04384ef2231005e003862308b200cc02f80ef002e00047e74029814201ec00380030052041c0758c3f061100a6016800700f6000c050807d28da0ebc032876b0ece136c085933d005201b46a981f2805b001c0bb807b000605d427b83af074a1dac3b38763024204a426d802d092e18bc15040c986420c942fd9410818f0ce408b40b99c261dbc07640b590b2054c12d831e81672c241578bb6816306540b240a9844a065c0b240a380ea4462050c501012b001c0b54093832e01d40fa80b9126501fea2293af049a1d0c28f407b8376140403940579c263a8402b405982c2016464d4073800e11ca037cb8716fa2e14373815e80d3001c9ae8c2680cf001c5e0406380be0c2c858405f9cd22e1c5488b850c12048a02dcb0900b62c3a00ac04d0029016e541834d16310166304807e80af4b1495e90cf11aa451200ad10923a60052029c25d1ce500f62ec803c809b01841a78f2d0dfe0b82025cb091682000484e88be807b0d3c36e400f81a203ec007403b86de04c40e340378e3a040a01ac19b05a900ae3c083d88043091c01e4019807e052a00bccb51fd5005603d830d0f7e1082009c1b1072a0e4c0d84011958a2ebc6438c6b19061ec4025400da392475c16e91c2801351c4001c009001a174400980111aca193c711800324a218c40334013802600342e8817100121ee40088fb100561634394811304be0404311861b1a0e087c2f780150122022c0478173014a00640018191020a04cc39d810d0a0242840588144800739f40014015a9ee06440c24013801200442398fb0802306a4006c009223200443938285001a13e407f83fb01be005400b809d00ae35942f4873b117604aa008c009223a4464006859109f63aac02f85fd17362f942d185ad04f2029411281a6801b0024239911c8013004c3948009015e09cc00985d102e2389470e860104f6024413c842727160cac0e5861b178e02542f885ef027e06449d9825509c2118c7548cb7067e0bcc565806f02c2004400680208027002469780131aca446a009c009015e09cc69781a104f643f4048827927164ecc0be80a880130024009827b29ee02cc015c5d104f653dc3ae87630285004e004819900121ca400280090ba205c4311861b178e087c2d785f10bde341c009807d0116023c0b980a508e6528400c818f0ba2186c2f784fb0a021ee42d78623043e2f1c22c813f019a041439d810d027a030c0ab82a91841004e5e38d0729ee064400940099daa0022009c18508e5004655e80c917ad0026008801304ee09eca7b8e631bfa029c04d80090056021c01480a31aca0b1c02984731d7606cc09285011a5a2de2015cdfd1cc600a406e400984f60022009c011000a004c015807d04f209cc0488d650116023c052805b077600dc012819d006a00ec1a3936511ce0c4c0a78371016a028a01dc09117da107c09088e6806f116419581a100e20b1c1a380a3033e04441c78eab189a01a48c5402b80260044a13803b001337f4a7b800880270014008825103da0cfc009827904e60244045808f014a089402d83bb03724d940c9803501c200dc012885902a6053c473814103460d24090931702c61fdc3ff841f10161f5c026939f0056069201bc1a12979004e00280111bfa509c053866f013a026c01c8013004a239c05085dd04da08641ba87890125004e6fe94f7002200266b28008802300dc008827704f61d9c3ae876310b253dc7318dfd024a029c014809d02de043405182f70851004601b8025002204342148013007609e442c82f1014500ee0868429004a37f40a4831f026e01c2009c025000a193422c832b295e509c13c827310b2512c178865b0f061e2c21b8347060205843b681590d6a2d3c5654011806e00943268459067e04340858429002619bc008807d04f20244032885905e20584239858d09f614040ab818310d61824154813b00c62ada008c10d0216004c21480250c8a1934a7b8dfd02920c7c053813718da11cc18084e30b2213ec280801101e6060c00e4013804a0014326845906560ed404f94af0026509c01481690076107c13c944b0b5e0b1403980c710b21e4432d8acb02ce) (ReplayFast.packedGroup 6 0x20c0488119011a009c0868013292e006405e80148033002408c808d0112009c0488007044a11cc9c985a31d5500160058009001a02940488089011a004c9ca8005001f035400c4005800e024c1aa40018216002c00480a5027204640408005088e2fb41e38083021a001c76a8009001602440099497001e0004003805b068d000600280090026001c01893530186000400ad0a117a2092a007c2192729002e004801501ce038c009800b008e16ac0b2400b802a002c00a8109001d005e0038300802b00240038dfd02d9004606a8019194a0212005c00b0012038c0738007014e37f40b2809b013a00e403a8023127e055400d400b8012038c073800a801b0024244822908da0114071800f001a03dc223400f8012038c073800b07f2003605880a8801700240038091045e0592000c00105a10026008842700224d7400b850509fa0044004800d0016004c00380af015a4e2c045808f013a5294131803508c64f3c00a801f01ea003a00ac463292e007400a83d307b634bc919871d01ea330a00fc08f0116082c1dd83552716007c1e183cb017e032200bc0130042525c00680110012001c31180170c460ad2010c011015d007e0658e03240a07fc8b1401d96ea2dac5948b7303160a4200bc359019e34ba00ac2c7002900460038ed50022003400491e9261e01cc2c680cf002d006e05380770381005e00386230026006c00b9118803747a407c83b30026509c04f8018802f026403882c70a9a0472008c013001a0024003862300e613ec00b94970016022c0478011000e043c1aa8d89010e446200bc4fb0012001c00686230026398c087930f002100561d18a8d071e2cda008d33906b2047a004c00b0026001c004400d80160034282801104f20252008c00d068a00440bd810f0a0a027c0c08175002600749e780bf25c60252006c011013e027404d818102f605d40058013000e0054087802109f620441318017008a00d432c800d04f202ba006c1ad0912027c04e809b030205ec0ba800708b202942c8858d02fe006c0e5801f031a09dc136803b001a0704055811507b60edc0979048801b00340ab8c1d15820f4462e400d818e0f540bc800c8037446400d8277076e009200bc007002a005a010c4890a0e005c02281ad006a19649988021044e4ee40e58188804307ac2fe85fb218d0056008809f013a002c0098007002a37040014015867e004c0038003283a0f8c1c382248023002c053808f000e0044089808b002a0d5400980c5032606e403540158016029c0038013292e000a008c00b1c6e002c00980a7292e001c0018228801700b40058011015a109c90d8015004100760248228802b4e2c9ae84270a0a13f40098007065604341a283430e421ca403483cb272a3a941ee801c8023002c2828072801700440169395002a00b400580ad084e486c010d4a5007e0c22005c015002200b400980070c4600cca4b802900262c4c0528007017200ac00580bd184e0a74587802107b647a407792388057001c05c8b1301a647ba014c001002600b4a4b80070022188c00a8d25005213ec1fe91188053427c01f8109050a0c2200ac015084e042c008802d000e01a418480430c46447200ec04f016e012a00ac011005a4e54086802d00fa004ca4b8065000e0044311810b1a4a01cc27d80288023001c1738011045251b40164011805a51b419f8007044a00449ae805500290046016833f044a01041ee84fb021606e40c9806d021a004c00380a5052616442c68097009a18e401783a100a20924015807f003a030c008404d9a4a029419f822507ba4fd4003911900160a7400a4041800e3b7401683dd02fa01cc697402d805a141404a402d814e027473180070082188c04a84fb07fa00b4087930f00ce4462016c09509f6001c0208623021a5194053809d07fa027c04d8dfd0026001ca388815005a19541a780611d76138c0f3848f1d4a02d402b40419cc60254020810f057a001c17382288083029c27d80af0b1a164404f94f70026001c19f8041032a016432a834f00c21774026876d0e720d4a02cc0c101b1010600382e7013a027c003804080a30cbc1b680fc809f12440964027832e0174013402f80f200bc1b382b6805b004c003803c80270284a3680130142022404680e9005a028400980e90122001c028804f271605742b18654809f004c050808d00a20014085807b00fa03a403282930236001c281804f0c46024409a805900ba016e0ee8c272231016602780130142116400385030c460cac280809109ee3a9405e830b00dd01460038503009e188c085807b014201f400980e900ca13dc0a6829304c634ba027c0a10026140c048800705ce004c0278005006205f403d80a101d20244003837722320eb4168404f80260cfc085807b014201f407480650a060244003814d009e02ec1738041844a005603081ea8027001c00a85030c460284028827900b2004c02d80510a02039400a82fd000e00cc234804080b7043402cc051002601ec8f4800700050146009801501f20ecc050800700a201648f483430c45014600980f907660284028805981d60c22028c0a1002a004c07c84f7076601ec692802980524fd49ca8007223234bc000800b184e0294149829d07420eb40594029817a001c88c80610801005600980f901420ecc0368007067e)) (q (ReplayFast.packedGroup 3 0x24001800500020244044808d000e0d542dc9194800b000400380090006024439482e68007001c00080030c460a0c3948009014e398c04d809d024d000e00080090026001c053809b013a0014078844f0b7212240019194800b00246fe80af002e056a000c005001600040048091000e018488d400d81c60042005c00105ea00160578001801602940048013001e001400580a500120224046800106aa4f2c2d9849a800b002c05280090026003c00080130016525c004809101120234003800d01460d52000c0010012002c0488013000e1c8401e4001800a002c0528009021604e40008081078e002404480a50216) (q (ReplayFast.packedGroup 2 0x64c0dc8013001a036c00180911bf2329405e805301ad001e00280070016003c01b871d19fd002e0058009000a038c000878f0f0e004c00380030122533c3b68654801f00040c981b9044e0036086800480170024002800102a253da002c0030002004c03e946d0949000ea7b80018012004c001808d001a) (ReplayFast.packedGroup 0 0x5000e002ca0b800107620ecc004917901c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34852 : (runProg 6 (evenMask 217) (s34852,get4 s34852 0) p34852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h36 h68 h72 h76 h88 h90 h96 h100 h102 h103 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34852 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R Z6870 u68 68),(R u1 Z5 1)⟩,⟨Z980,Z4466,(R Z7546 u88 88),Z980⟩,⟨(R Z1817 u103 103),Z5402,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2647,(R Z6180 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z267,Z3710,Z7050,Z267⟩,⟨Z1130,Z4732,Z7729,Z1130⟩,⟨Z2110,(R (R Z5565 u90 90) u103 103),Z2110,Z2110⟩,⟨(R Z2885 u54 54),(R Z6372 u88 88),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u79 Z555 79),Z4138,(R Z7202 u88 88),(R u79 Z555 79)⟩,⟨Z1344,Z5186,Z1344,Z1344⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5824 u103 103),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3071,Z6568,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z754 79),Z4298,Z7359,(R u79 Z754 79)⟩,⟨(R u32 Z1504 32),Z5302,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R Z6753 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z6929,(R u65 Z30 65)⟩,⟨(R (R Z1017 u68 68) u88 88),Z4510,Z7631,(R (R Z1017 u68 68) u88 88)⟩,⟨Z1879,(R Z5424 u90 90),Z1879,Z1879⟩,⟨(R Z2697 u100 100),Z6218,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R Z7091 u88 88),(R u79 Z340 79)⟩,⟨Z1181,(R Z5079 u102 102),Z7755,Z1181⟩,⟨Z2144,(R Z5584 u90 90),Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z6426,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4184,Z7227,(R u79 Z656 79)⟩,⟨Z1388,(R Z5208 u90 90),Z1388,Z1388⟩,⟨Z2343,Z5860,Z2343,Z2343⟩,⟨(R u108 Z3113 108),Z6620,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z885,(R Z4338 u103 103),Z7433,Z885⟩,⟨Z1536,Z5324,Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6072,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R Z6783 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z6974,(R u65 Z67 65)⟩,⟨Z1053,(R Z4632 u103 103),Z7657,Z1053⟩,⟨Z1937,(R Z5479 u102 102),Z1937,Z1937⟩,⟨(R u118 Z2781 118),Z6272,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7129,(R u65 Z441 65)⟩,⟨Z1274,(R (R Z5106 u90 90) u102 102),Z7791,Z1274⟩,⟨Z2169,Z5688,Z2169,Z2169⟩,⟨Z2981,Z6484,Z2981,Z2981⟩⟩,⟨⟨Z693,(R Z4224 u103 103),Z7256,Z693⟩,⟨Z1429,(R Z5231 u90 90),Z1429,Z1429⟩,⟨Z2360,(R Z5968 u68 68),Z2360,Z2360⟩,⟨(R u127 Z3163 127),Z6706,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z927,(R Z4372 u90 90),Z7485,Z927⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5344 u103 103),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2540 113),Z6106,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R Z6817 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3668,Z7000,(R u36 Z151 36)⟩,⟨Z1088,Z4680,Z7698,Z1088⟩,⟨(R u36 Z2035 36),(R Z5528 u90 90),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2821 63),Z6320,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3878,Z7169,(R Z485 u12 12)⟩,⟨Z1297,(R Z5160 u102 102),Z1297,Z1297⟩,⟨(R Z2210 u44 44),(R Z5802 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3017 u90 90),Z6536,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4259 u90 90),(R Z7309 u88 88),(R Z723 u80 80)⟩,⟨Z1481,(R Z5280 u102 102),Z1481,Z1481⟩,⟨Z2390,(R Z6002 u68 68),Z2390,Z2390⟩,⟨(R u118 Z3217 118),(R Z6735 u68 68),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z963,(R Z4416 u90 90),(R Z7519 u88 88),Z963⟩,⟨Z1737,(R Z5385 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2576 113),Z6138,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,(R Z6840 u68 68),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R Z6882 u68 68),(R u1 Z18 1)⟩,⟨Z984,(R Z4482 u103 103),(R Z7556 u88 88),Z984⟩,⟨(R u36 Z1824 36),Z5407,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2664 36),Z6188,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u72 Z275 72),Z3722,Z7062,(R u72 Z275 72)⟩,⟨Z1141,Z5060,Z7735,Z1141⟩,⟨Z2121,(R Z5570 u90 90),Z2121,Z2121⟩,⟨(R u118 Z2896 118),(R Z6398 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4154 u102 102),(R Z7206 u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1356,(R Z5194 u90 90),Z1356,Z1356⟩,⟨Z2295,(R Z5828 u103 103),Z2295,Z2295⟩,⟨Z3093,Z6578,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z762 15),Z4306,Z7382,(R u15 Z762 15)⟩,⟨Z1508,Z5309,Z1508,Z1508⟩,⟨Z2478,Z6050,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z6757 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z6937,Z35⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4600 u102 102),Z7636,(R (R Z1022 u68 68) u88 88)⟩,⟨Z1897,(R Z5430 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R Z6238 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3773,Z7098,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u32 Z1191 32),Z5084,Z7765,(R u32 Z1191 32)⟩,⟨Z2154,(R Z5620 u102 102),Z2154,Z2154⟩,⟨(R u113 Z2952 113),Z6440,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4190,Z7235,(R u79 Z660 79)⟩,⟨Z1393,Z5215,Z1393,Z1393⟩,⟨Z2348,Z5915,Z2348,Z2348⟩,⟨(R u108 Z3117 108),Z6644,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z889,Z4346,Z7437,Z889⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5328 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),Z6080,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6790 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,Z6982,(R u65 Z71 65)⟩,⟨Z1071,(R Z4644 u103 103),Z7669,Z1071⟩,⟨(R Z1948 u54 54),Z5492,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2792 118),Z6290,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3859,Z7134,(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),(R Z5111 u90 90),Z7799,(R Z1283 u90 90)⟩,⟨(R u108 Z2174 108),(R (R Z5790 u102 102) u103 103),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2990,Z6496,Z2990,Z2990⟩⟩,⟨⟨Z697,Z4236,Z7268,Z697⟩,⟨Z1447,(R Z5238 u102 102),Z1447,Z1447⟩,⟨Z2364,(R Z5978 u68 68),Z2364,Z2364⟩,⟨Z3175,(R Z6714 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z938,(R (R Z4388 u90 90) u102 102),(R Z7501 u88 88),Z938⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5348,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6114 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z6822 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3682,Z7015,(R u1 Z201 1)⟩,⟨Z1107,Z4694,Z7705,Z1107⟩,⟨(R u36 Z2042 36),(R (R (R Z5551 u90 90) u102 102) u103 103),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2834 127),Z6340,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3882,Z7177,(R u76 Z498 76)⟩,⟨Z1301,(R Z5164 u102 102),Z1301,Z1301⟩,⟨(R u108 Z2217 108),(R Z5807 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3025 63),Z6542,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4266,Z7321,(R u15 Z730 15)⟩,⟨Z1491,(R Z5284 u102 102),Z1491,Z1491⟩,⟨Z2397,(R Z6014 u68 68),Z2397,Z2397⟩,⟨Z3222,(R Z6739 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z967,(R Z4434 u102 102),(R Z7524 u88 88),Z967⟩,⟨(R Z1762 u100 100),(R Z5389 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2598 49),Z6146,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z6845 u68 68),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z6902,(R u65 Z22 65)⟩,⟨Z988,Z4492,Z7584,Z988⟩,⟨(R u36 Z1831 36),Z5413,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2678,Z6196,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z287 72),Z3739,Z7074,(R u72 Z287 72)⟩,⟨(R Z1155 u31 31),Z5069,Z7741,(R Z1155 u31 31)⟩,⟨Z2131,(R Z5574 u90 90),Z2131,Z2131⟩,⟨(R Z2910 u88 88),Z6408,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z618,Z4168,(R Z7214 u88 88),Z618⟩,⟨(R Z1367 u31 31),(R Z5200 u103 103),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2318,(R Z5835 u103 103),Z2318,Z2318⟩,⟨(R Z3097 u44 44),Z6590,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4314 u90 90),(R Z7404 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u32 Z1513 32),Z5314,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u108 Z2497 108),Z6058,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3257 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z6948 u88 88),(R u1 Z39 1)⟩,⟨Z1032,(R Z4608 u102 102),Z7644,Z1032⟩,⟨(R Z1922 u102 102),Z5447,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6248,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z406,Z3826,Z7108,Z406⟩,⟨(R Z1205 u8 8),Z5090,Z7773,(R Z1205 u8 8)⟩,⟨(R Z2158 u44 44),Z5635,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2958 113),Z6454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z677,Z4196,Z7241,Z677⟩,⟨Z1398,Z5221,Z1398,Z1398⟩,⟨Z2352,(R Z5955 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3128 63),Z6664,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z912 u90 90),Z4354,Z7446,(R Z912 u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5334 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6090,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z6796 u68 68) u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z6988,(R u1 Z92 1)⟩,⟨Z1076,Z4658,Z7677,Z1076⟩,⟨Z1989,Z5505,Z1989,Z1989⟩,⟨(R u118 Z2801 118),Z6300,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨Z466,Z3864,Z7144,Z466⟩,⟨Z1289,Z5124,Z7812,Z1289⟩,⟨(R u108 Z2178 108),(R (R Z5794 u102 102) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,Z6510,Z3002,Z3002⟩⟩,⟨⟨Z714,Z4244,Z7277,Z714⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨Z2368,(R Z5988 u68 68),Z2368,Z2368⟩,⟨(R Z3199 u54 54),(R Z6721 u68 68),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z948,(R Z4400 u90 90),(R Z7505 u88 88),Z948⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5356,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6122,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3335,(R Z6829 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3690,Z7033,(R u65 Z226 65)⟩,⟨(R u118 Z1111 118),Z4708,Z7712,(R u118 Z1111 118)⟩,⟨(R u72 Z2076 72),(R (R Z5555 u90 90) u102 102),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2850 127),(R Z6354 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z512,Z3954,Z7185,Z512⟩,⟨Z1305,Z5173,Z1305,Z1305⟩,⟨Z2241,(R Z5811 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3050 127),Z6554,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4282 u103 103),Z7336,(R (R u15 Z741 15) u31 31)⟩,⟨Z1495,(R Z5291 u103 103),Z1495,Z1495⟩,⟨Z2401,(R Z6020 u68 68),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z6744 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z972,Z4448,(R Z7530 u88 88),Z972⟩,⟨(R u36 Z1771 36),(R Z5394 u103 103),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2623 113),Z6160,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R Z6850 u68 68),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z6907,(R u65 Z26 65)⟩,⟨Z998,Z4500,Z7596,Z998⟩,⟨Z1871,(R Z5418 u90 90),Z1871,Z1871⟩,⟨Z2691,Z6204,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z7083 u88 88),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z5073,Z7747,(R Z1176 u88 88)⟩,⟨Z2136,(R Z5580 u90 90),Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,Z7218,(R u79 Z645 79)⟩,⟨Z1376,Z5204,Z1376,Z1376⟩,⟨Z2329,Z5853,Z2329,Z2329⟩,⟨Z3106,Z6600,Z3106,Z3106⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4322,Z7412,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1517,Z5320,Z1517,Z1517⟩,⟨(R u49 Z2511 49),Z6064,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6776 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z6955 u88 88),(R u1 Z43 1)⟩,⟨Z1045,(R Z4620 u102 102),Z7649,Z1045⟩,⟨Z1929,(R Z5475 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2739 113),Z6256,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,Z7118,(R u1 Z426 1)⟩,⟨Z1248,Z5099,Z7781,Z1248⟩,⟨(R u108 Z2164 108),(R Z5675 u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2968,Z6464,Z2968,Z2968⟩⟩,⟨⟨Z689,Z4204,Z7248,Z689⟩,⟨(R u32 Z1407 32),(R (R Z5227 u90 90) u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2356,(R Z5960 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3152 127),Z6690,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z917,Z4362,Z7454,Z917⟩,⟨(R u32 Z1623 32),(R Z5338 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2536 113),Z6099,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R (R Z6803 u68 68) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,Z6993,(R u65 Z128 65)⟩,⟨Z1081,Z4672,Z7691,Z1081⟩,⟨Z2030,(R Z5518 u90 90),Z2030,Z2030⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6310,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R Z481 u12 12),Z3873,Z7157,(R Z481 u12 12)⟩,⟨Z1293,Z5137,Z7831,Z1293⟩,⟨Z2182,(R Z5798 u102 102),Z2182,Z2182⟩,⟨(R Z3013 u90 90),Z6530,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z718 u80 80),Z4254,(R Z7293 u88 88),(R Z718 u80 80)⟩,⟨(R Z1471 u31 31),Z5254,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2380,(R Z5994 u68 68),Z2380,Z2380⟩,⟨(R u118 Z3208 118),(R Z6731 u68 68),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z952,(R Z4408 u90 90),(R Z7512 u88 88),Z952⟩,⟨Z1712,Z5361,Z1712,Z1712⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6130,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3372,(R Z6835 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3703,Z7043,(R u65 Z237 65)⟩,⟨(R u118 Z1121 118),Z4716,Z7719,(R u118 Z1121 118)⟩,⟨Z2104,(R (R Z5559 u90 90) u103 103),Z2104,Z2104⟩,⟨(R Z2880 u54 54),(R Z6362 u88 88),(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4130,Z7192,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1313,Z5178,Z1313,Z1313⟩,⟨(R u108 Z2274 108),(R Z5816 u102 102),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3061 127),Z6559,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4290,Z7346,(R u79 Z750 79)⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6749 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z976,Z4456,(R Z7539 u88 88),Z976⟩,⟨Z1785,Z5398,Z1785,Z1785⟩,⟨(R u113 Z2634 113),Z6170,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z6860 u68 68),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R Z6873 u68 68),(R u1 Z9 1)⟩,⟨Z981,Z4468,(R Z7548 u88 88),Z981⟩,⟨(R u36 Z1819 36),Z5404,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2652,Z6182,Z2652,Z2652⟩⟩,⟨⟨(R Z268 u8 8),Z3716,Z7052,(R Z268 u8 8)⟩,⟨Z1132,Z5057,Z7731,Z1132⟩,⟨Z2115,(R Z5567 u90 90),Z2115,Z2115⟩,⟨(R u118 Z2886 118),(R Z6380 u88 88),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4140,(R Z7203 u88 88),(R u79 Z556 79)⟩,⟨Z1345,Z5188,Z1345,Z1345⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5825 u103 103),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3082,Z6570,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z755 79),Z4300,Z7361,(R u79 Z755 79)⟩,⟨Z1505,Z5303,Z1505,Z1505⟩,⟨(R Z2475 u44 44),Z6040,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),(R Z6754 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3553,(R Z6932 u88 88),(R u65 Z31 65)⟩,⟨(R Z1018 u88 88),Z4512,Z7633,(R Z1018 u88 88)⟩,⟨Z1880,(R Z5427 u90 90),Z1880,Z1880⟩,⟨(R Z2698 u100 100),Z6224,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R Z7094 u88 88),(R u79 Z343 79)⟩,⟨(R u32 Z1184 32),Z5081,Z7756,(R u32 Z1184 32)⟩,⟨Z2145,(R Z5586 u90 90),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z6428,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7228,(R u79 Z657 79)⟩,⟨Z1389,Z5210,Z1389,Z1389⟩,⟨Z2344,Z5865,Z2344,Z2344⟩,⟨(R u108 Z3114 108),Z6626,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z886,(R Z4340 u103 103),Z7434,Z886⟩,⟨Z1546,Z5325,Z1546,Z1546⟩,⟨(R u113 Z2525 113),Z6076,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z6784 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z6975,(R u65 Z68 65)⟩,⟨Z1057,(R Z4634 u103 103),Z7659,Z1057⟩,⟨Z1939,Z5489,Z1939,Z1939⟩,⟨(R u118 Z2783 118),Z6280,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z7130,(R u65 Z446 65)⟩,⟨Z1277,(R (R Z5107 u90 90) u103 103),Z7793,Z1277⟩,⟨Z2171,Z5703,Z2171,Z2171⟩,⟨Z2984,Z6490,Z2984,Z2984⟩⟩,⟨⟨Z694,Z4228,Z7258,Z694⟩,⟨(R u76 Z1430 76),(R Z5232 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2361,(R Z5970 u68 68),Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z6707,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z934,(R Z4374 u90 90),(R Z7489 u88 88),Z934⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5345,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2541,Z6108,Z2541,Z2541⟩,⟨Z3319,(R Z6818 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3672,Z7006,(R (R Z162 u8 8) u12 12)⟩,⟨Z1090,Z4684,Z7699,Z1090⟩,⟨(R u36 Z2036 36),(R Z5529 u90 90),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2823 63),Z6326,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3879,Z7171,(R u76 Z486 76)⟩,⟨Z1298,(R Z5161 u102 102),Z1298,Z1298⟩,⟨(R Z2211 u44 44),(R Z5803 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,Z6538,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z726 15),(R Z4260 u90 90),(R Z7313 u88 88),(R u15 Z726 15)⟩,⟨Z1482,(R Z5281 u102 102),Z1482,Z1482⟩,⟨Z2393,(R Z6006 u68 68),Z2393,Z2393⟩,⟨(R u118 Z3218 118),(R Z6736 u68 68),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z964,(R Z4418 u90 90),(R Z7521 u88 88),Z964⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5386 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2577 113),Z6140,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3412,(R Z6841 u68 68),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z6884,(R u65 Z19 65)⟩,⟨Z985,(R Z4484 u103 103),(R Z7563 u88 88),Z985⟩,⟨(R u36 Z1825 36),Z5408,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2666 36),Z6190,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u72 Z276 72),Z3733,Z7067,(R u72 Z276 72)⟩,⟨Z1142,Z5061,Z7737,Z1142⟩,⟨Z2122,(R Z5571 u90 90),Z2122,Z2122⟩,⟨(R u118 Z2897 118),(R Z6400 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4156 u102 102),(R Z7208 u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1363 u31 31),Z5195,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2300,(R Z5832 u103 103),Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z6580,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4308,Z7387,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1510,Z5310,Z1510,Z1510⟩,⟨(R Z2479 u44 44),Z6052,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6760 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z6939,(R u1 Z36 1)⟩,⟨Z1023,(R Z4602 u102 102),Z7640,Z1023⟩,⟨(R (R Z1918 u102 102) u103 103),Z5431,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u49 Z2718 49),Z6242,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3774,Z7100,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u32 Z1193 32),Z5086,Z7767,(R u32 Z1193 32)⟩,⟨Z2155,(R Z5621 u102 102),Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,Z4191,Z7237,Z669⟩,⟨Z1394,Z5218,Z1394,Z1394⟩,⟨Z2349,Z5943,Z2349,Z2349⟩,⟨Z3119,Z6650,Z3119,Z3119⟩⟩,⟨⟨Z902,Z4348,Z7441,Z902⟩,⟨(R Z1550 u96 96),(R (R Z5331 u90 90) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2529 113),Z6086,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R Z6792 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3618,Z6983,(R Z87 u68 68)⟩,⟨Z1072,(R Z4648 u103 103),Z7670,Z1072⟩,⟨(R Z1950 u54 54),Z5493,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2794 118),Z6292,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u65 Z452 65),Z3860,Z7136,(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),(R Z5112 u90 90),Z7802,(R Z1285 u90 90)⟩,⟨(R u108 Z2175 108),(R (R Z5791 u102 102) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,Z6500,Z2992,Z2992⟩⟩,⟨⟨Z702,Z4238,Z7269,Z702⟩,⟨Z1452,Z5241,Z1452,Z1452⟩,⟨Z2365,(R Z5980 u68 68),Z2365,Z2365⟩,⟨Z3177,(R Z6716 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z939,(R (R Z4390 u90 90) u103 103),(R Z7502 u88 88),Z939⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5349,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6116 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6823 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3683,Z7016,(R u1 Z213 1)⟩,⟨Z1108,Z4696,Z7706,Z1108⟩,⟨Z2044,(R (R Z5552 u90 90) u102 102),Z2044,Z2044⟩,⟨(R u127 Z2837 127),Z6346,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3885,Z7178,(R u76 Z500 76)⟩,⟨Z1302,(R Z5165 u103 103),Z1302,Z1302⟩,⟨(R u108 Z2218 108),(R Z5808 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3037 63),Z6544,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4268,Z7332,(R u15 Z731 15)⟩,⟨Z1492,(R Z5285 u103 103),Z1492,Z1492⟩,⟨(R Z2398 u102 102),(R Z6016 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3223 118),(R Z6740 u68 68),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z969,(R Z4436 u102 102),(R Z7525 u88 88),Z969⟩,⟨(R Z1763 u102 102),(R Z5390 u103 103),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R Z6847 u68 68),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R Z6903 u88 88),(R u65 Z23 65)⟩,⟨Z989,Z4494,Z7585,Z989⟩,⟨(R u36 Z1834 36),Z5414,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2680,Z6198,Z2680,Z2680⟩⟩,⟨⟨(R Z298 u102 102),Z3741,Z7078,(R Z298 u102 102)⟩,⟨Z1167,Z5070,Z7742,Z1167⟩,⟨Z2133,(R Z5575 u90 90),Z2133,Z2133⟩,⟨Z2912,Z6410,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z621 15),Z4169,Z7215,(R u15 Z621 15)⟩,⟨Z1369,Z5201,Z1369,Z1369⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨(R u108 Z3100 108),Z6592,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4316 u90 90),(R Z7407 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u32 Z1514 32),Z5315,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2504 u80 80),Z6060,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3258 127),(R Z6767 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R Z6949 u88 88),(R u1 Z40 1)⟩,⟨Z1037,(R Z4610 u102 102),Z7645,Z1037⟩,⟨Z1925,Z5451,Z1925,Z1925⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6250,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,Z7109,(R u1 Z414 1)⟩,⟨Z1235,(R Z5093 u102 102),Z7775,Z1235⟩,⟨(R Z2159 u44 44),Z5636,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2961,Z6456,Z2961,Z2961⟩⟩,⟨⟨Z683,(R Z4198 u90 90),Z7244,Z683⟩,⟨(R u32 Z1399 32),(R Z5222 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2353,(R Z5956 u68 68),Z2353,Z2353⟩,⟨(R u63 Z3140 63),Z6670,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z913,Z4356,Z7449,Z913⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5335 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6091,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z6797 u68 68) u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z6989,(R u1 Z104 1)⟩,⟨Z1077,Z4660,Z7688,Z1077⟩,⟨Z1999,(R Z5509 u90 90),Z1999,Z1999⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6304,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z477,Z3866,Z7146,Z477⟩,⟨Z1290,(R Z5129 u102 102),Z7814,Z1290⟩,⟨Z2179,(R (R Z5795 u102 102) u103 103),Z2179,Z2179⟩,⟨Z3003,Z6512,Z3003,Z3003⟩⟩,⟨⟨Z715,Z4248,Z7280,Z715⟩,⟨Z1465,Z5246,Z1465,Z1465⟩,⟨Z2375,(R Z5990 u68 68),Z2375,Z2375⟩,⟨Z3200,(R Z6722 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z949,(R Z4402 u90 90),(R Z7506 u88 88),Z949⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5358,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6124,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z6830 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3697,(R Z7039 u88 88),(R u65 Z227 65)⟩,⟨(R u118 Z1112 118),Z4710,Z7714,(R u118 Z1112 118)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R Z5556 u90 90) u102 102),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨(R Z2855 u103 103),(R Z6358 u88 88),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u15 Z531 15),Z4122,(R Z7188 u88 88),(R u15 Z531 15)⟩,⟨Z1306,Z5174,Z1306,Z1306⟩,⟨(R u108 Z2269 108),(R Z5812 u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3051 127),Z6555,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4284 u103 103),Z7340,(R u79 Z747 79)⟩,⟨Z1496,Z5292,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6745 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z973,Z4450,(R Z7532 u88 88),Z973⟩,⟨(R u36 Z1772 36),(R Z5395 u103 103),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2624 113),Z6166,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z6852 u68 68),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,Z6908,(R u65 Z27 65)⟩,⟨Z1000,Z4502,Z7604,Z1000⟩,⟨Z1873,(R Z5419 u90 90),Z1873,Z1873⟩,⟨(R Z2694 u100 100),Z6208,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3760,(R Z7084 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1177 u88 88),(R Z5074 u90 90),Z7750,(R Z1177 u88 88)⟩,⟨Z2141,(R Z5581 u90 90),Z2141,Z2141⟩,⟨(R u49 Z2926 49),Z6418,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z646 79),Z4178,Z7220,(R u79 Z646 79)⟩,⟨Z1381,Z5205,Z1381,Z1381⟩,⟨Z2331,Z5856,Z2331,Z2331⟩,⟨Z3110,Z6604,Z3110,Z3110⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4324,Z7423,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1519,Z5321,Z1519,Z1519⟩,⟨(R u49 Z2514 49),Z6066,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),(R Z6778 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z6960,(R u1 Z44 1)⟩,⟨Z1046,(R Z4624 u103 103),Z7651,Z1046⟩,⟨Z1931,(R Z5476 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2743 113),Z6260,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3831,Z7125,(R u65 Z434 65)⟩,⟨Z1259,Z5101,Z7783,Z1259⟩,⟨(R u108 Z2165 108),(R Z5676 u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2976,Z6470,Z2976,Z2976⟩⟩,⟨⟨Z690,Z4206,Z7250,Z690⟩,⟨(R u32 Z1412 32),(R Z5228 u90 90),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2357,(R Z5962 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z6692,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z922,Z4364,Z7458,Z922⟩,⟨(R u32 Z1624 32),(R Z5339 u90 90),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2537 113),Z6100,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z6994,(R u65 Z129 65)⟩,⟨Z1082,Z4673,Z7693,Z1082⟩,⟨(R u36 Z2031 36),(R Z5519 u90 90),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2806,Z6312,Z2806,Z2806⟩⟩,⟨⟨(R Z482 u12 12),Z3874,Z7159,(R Z482 u12 12)⟩,⟨Z1294,(R (R Z5157 u102 102) u103 103),Z7839,Z1294⟩,⟨Z2187,(R Z5799 u102 102),Z2187,Z2187⟩,⟨(R Z3014 u90 90),Z6532,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z719 u80 80),Z4256,Z7296,(R Z719 u80 80)⟩,⟨Z1478,Z5255,Z1478,Z1478⟩,⟨Z2381,(R Z5996 u68 68),Z2381,Z2381⟩,⟨(R u118 Z3211 118),(R Z6732 u68 68),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z953,(R Z4410 u90 90),(R Z7514 u88 88),Z953⟩,⟨(R u36 Z1723 36),Z5362,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6132,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3375,(R Z6836 u68 68),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3704,Z7044,(R u65 Z239 65)⟩,⟨(R u118 Z1122 118),Z4720,Z7720,(R u118 Z1122 118)⟩,⟨Z2105,(R (R Z5562 u90 90) u103 103),Z2105,Z2105⟩,⟨(R Z2882 u54 54),(R Z6364 u88 88),(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4132,Z7193,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1314,Z5179,Z1314,Z1314⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5817 u103 103),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u127 Z3062 127),Z6560,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4292,Z7350,(R u79 Z751 79)⟩,⟨(R u32 Z1501 32),Z5297,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6032,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),(R (R Z6750 u68 68) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z977,Z4458,(R Z7540 u88 88),Z977⟩,⟨(R (R Z1812 u100 100) u103 103),Z5399,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2635 113),Z6172,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z6862 u68 68),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z6878 u68 68),(R u1 Z12 1)⟩,⟨Z982,(R Z4478 u102 102),(R Z7549 u88 88),Z982⟩,⟨(R u36 Z1821 36),Z5405,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2655 36),Z6184,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R Z270 u8 8),Z3718,Z7057,(R Z270 u8 8)⟩,⟨Z1133,Z5058,Z7733,Z1133⟩,⟨Z2116,(R Z5568 u90 90),Z2116,Z2116⟩,⟨(R u118 Z2888 118),(R Z6390 u88 88),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4142,(R Z7204 u88 88),(R u79 Z557 79)⟩,⟨Z1350,Z5189,Z1350,Z1350⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5826 u103 103),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3086,Z6572,Z3086,Z3086⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z4302,Z7374,(R (R u79 Z757 79) u80 80)⟩,⟨Z1506,Z5307,Z1506,Z1506⟩,⟨(R Z2476 u44 44),Z6042,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6755 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3555,Z6935,(R u65 Z32 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z4592 u102 102) u103 103),Z7634,(R (R Z1019 u68 68) u88 88)⟩,⟨Z1893,(R Z5428 u90 90),Z1893,Z1893⟩,⟨(R Z2699 u100 100),Z6230,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u72 Z383 72),Z3765,Z7096,(R u72 Z383 72)⟩,⟨(R u32 Z1187 32),Z5082,Z7758,(R u32 Z1187 32)⟩,⟨Z2146,Z5591,Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z6434,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4188,Z7231,(R u79 Z658 79)⟩,⟨Z1390,(R Z5213 u102 102),Z1390,Z1390⟩,⟨Z2345,Z5869,Z2345,Z2345⟩,⟨Z3115,Z6628,Z3115,Z3115⟩⟩,⟨⟨Z887,Z4342,Z7435,Z887⟩,⟨(R (R Z1547 u90 90) u96 96),Z5326,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),Z6078,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z6786 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,Z6978,(R u65 Z69 65)⟩,⟨Z1063,(R Z4636 u103 103),Z7660,Z1063⟩,⟨Z1942,Z5490,Z1942,Z1942⟩,⟨(R u118 Z2788 118),Z6282,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7131,(R u65 Z447 65)⟩,⟨Z1280,(R Z5108 u90 90),Z7795,Z1280⟩,⟨Z2172,Z5704,Z2172,Z2172⟩,⟨Z2987,Z6492,Z2987,Z2987⟩⟩,⟨⟨Z695,Z4232,Z7262,Z695⟩,⟨(R u76 Z1440 76),(R Z5233 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2362,(R (R Z5974 u68 68) u88 88),Z2362,Z2362⟩,⟨(R u127 Z3165 127),Z6708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z935,(R Z4376 u90 90),(R Z7490 u88 88),Z935⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5346,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2543 49),Z6110,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z6819 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z194,Z3679,Z7008,Z194⟩,⟨Z1093,Z4688,Z7702,Z1093⟩,⟨Z2038,(R Z5530 u90 90),Z2038,Z2038⟩,⟨(R u63 Z2824 63),Z6328,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z489 76),Z3880,(R Z7174 u88 88),(R u76 Z489 76)⟩,⟨Z1299,(R Z5162 u102 102),Z1299,Z1299⟩,⟨(R Z2212 u44 44),(R Z5804 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),Z6539,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4262,(R Z7317 u88 88),(R u15 Z727 15)⟩,⟨Z1483,(R Z5282 u102 102),Z1483,Z1483⟩,⟨(R Z2395 u102 102),(R Z6007 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u118 Z3220 118),(R Z6737 u68 68),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z965,(R Z4420 u90 90),(R Z7522 u88 88),Z965⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5387 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2594,Z6142,Z2594,Z2594⟩,⟨Z3417,(R Z6842 u68 68),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z6890,(R u65 Z20 65)⟩,⟨Z986,Z4486,Z7567,Z986⟩,⟨(R u36 Z1828 36),Z5410,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2667 36),Z6192,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u72 Z284 72),Z3735,Z7071,(R u72 Z284 72)⟩,⟨(R Z1153 u31 31),(R Z5064 u102 102),Z7738,(R Z1153 u31 31)⟩,⟨Z2128,(R Z5572 u90 90),Z2128,Z2128⟩,⟨(R u118 Z2899 118),Z6404,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4160 u103 103),(R Z7211 u88 88),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z1364 u31 31),Z5196,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2303,(R Z5833 u103 103),Z2303,Z2303⟩,⟨(R Z3095 u44 44),Z6586,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4310,(R Z7400 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 Z1511 32),Z5312,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u108 Z2491 108),Z6054,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3255 127),(R Z6761 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,Z6942,(R u1 Z37 1)⟩,⟨Z1025,(R Z4604 u102 102),Z7642,Z1025⟩,⟨(R (R Z1919 u102 102) u103 103),Z5436,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u49 Z2719 49),Z6244,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z3794,Z7104,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u32 Z1197 32),Z5087,Z7770,(R u32 Z1197 32)⟩,⟨Z2156,(R Z5623 u102 102),Z2156,Z2156⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,Z4192,Z7238,Z671⟩,⟨(R u32 Z1395 32),Z5219,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2350,Z5951,Z2350,Z2350⟩,⟨Z3124,Z6658,Z3124,Z3124⟩⟩,⟨⟨Z903,Z4350,Z7443,Z903⟩,⟨(R Z1551 u90 90),(R (R Z5332 u90 90) u103 103),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2530 113),Z6087,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z6794 u68 68) u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z6985,Z88⟩,⟨Z1074,Z4652,Z7672,Z1074⟩,⟨Z1978,Z5503,Z1978,Z1978⟩,⟨(R u118 Z2797 118),(R Z6294 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z455,Z3861,Z7138,Z455⟩,⟨(R Z1286 u90 90),(R Z5113 u90 90),Z7804,(R Z1286 u90 90)⟩,⟨(R u108 Z2176 108),(R (R Z5792 u102 102) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2994,Z6504,Z2994,Z2994⟩⟩,⟨⟨Z705,Z4240,Z7274,Z705⟩,⟨Z1454,Z5243,Z1454,Z1454⟩,⟨Z2366,(R Z5982 u68 68),Z2366,Z2366⟩,⟨Z3196,(R Z6719 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z940,(R (R Z4392 u90 90) u103 103),(R Z7503 u88 88),Z940⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5350,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6118,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R Z6826 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3684,Z7021,(R u65 Z221 65)⟩,⟨(R u118 Z1109 118),Z4700,Z7708,(R u118 Z1109 118)⟩,⟨(R u36 Z2047 36),(R (R Z5553 u90 90) u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2841 127),Z6348,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z503,Z3886,Z7180,Z503⟩,⟨Z1303,(R Z5167 u103 103),Z1303,Z1303⟩,⟨(R u108 Z2223 108),(R Z5809 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z6546,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4278 u102 102),Z7333,(R u15 Z735 15)⟩,⟨Z1493,(R Z5288 u103 103),Z1493,Z1493⟩,⟨(R Z2399 u102 102),(R Z6018 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3226,(R Z6741 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z970,(R Z4440 u103 103),(R Z7527 u88 88),Z970⟩,⟨Z1765,(R Z5391 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6154,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z6848 u68 68),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,Z6905,(R u65 Z24 65)⟩,⟨Z990,Z4496,Z7587,Z990⟩,⟨(R u36 Z1837 36),Z5415,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2684,Z6200,Z2684,Z2684⟩⟩,⟨⟨Z300,Z3756,Z7081,Z300⟩,⟨Z1168,Z5071,Z7744,Z1168⟩,⟨Z2134,(R Z5577 u90 90),Z2134,Z2134⟩,⟨(R u49 Z2917 49),Z6412,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4172,Z7216,(R u15 Z622 15)⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨Z2326,Z5843,Z2326,Z2326⟩,⟨Z3101,Z6598,Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4318,(R Z7408 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u32 Z1515 32),(R Z5318 u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2509 49),Z6062,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z6768 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z6951 u88 88),(R u1 Z41 1)⟩,⟨Z1038,(R Z4612 u102 102),Z7646,Z1038⟩,⟨Z1926,Z5453,Z1926,Z1926⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6252,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,Z7112,(R u1 Z415 1)⟩,⟨Z1236,(R Z5094 u103 103),Z7776,Z1236⟩,⟨(R Z2162 u44 44),Z5648,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2965,Z6458,Z2965,Z2965⟩⟩,⟨⟨Z684,(R Z4200 u90 90),Z7245,Z684⟩,⟨(R u32 Z1401 32),(R Z5223 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2354,(R Z5958 u68 68),Z2354,Z2354⟩,⟨Z3149,Z6671,Z3149,Z3149⟩⟩,⟨⟨(R Z914 u90 90),Z4358,Z7450,(R Z914 u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5336 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6092,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z6991,(R u65 Z126 65)⟩,⟨Z1078,Z4664,Z7689,Z1078⟩,⟨Z2001,(R Z5514 u90 90),Z2001,Z2001⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6306,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z478,Z3868,Z7151,Z478⟩,⟨Z1291,Z5134,Z7822,Z1291⟩,⟨Z2180,(R Z5796 u102 102),Z2180,Z2180⟩,⟨Z3005,Z6518,Z3005,Z3005⟩⟩,⟨⟨Z716,Z4250,Z7289,Z716⟩,⟨(R Z1468 u31 31),(R Z5249 u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2377,(R Z5991 u68 68),Z2377,Z2377⟩,⟨(R Z3201 u54 54),(R Z6727 u68 68),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z950,(R Z4404 u90 90),(R Z7509 u88 88),Z950⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5359,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6126,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R Z6832 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3699,Z7040,(R u65 Z232 65)⟩,⟨Z1119,Z4712,Z7715,Z1119⟩,⟨Z2083,(R (R Z5557 u90 90) u102 102),Z2083,Z2083⟩,⟨Z2859,(R Z6359 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4126,Z7190,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1307,Z5175,Z1307,Z1307⟩,⟨(R u108 Z2271 108),(R Z5813 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3056 127),Z6556,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4286,Z7342,(R u79 Z748 79)⟩,⟨Z1497,Z5294,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6747 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z974,Z4452,(R Z7535 u88 88),Z974⟩,⟨(R u36 Z1773 36),(R Z5396 u103 103),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2632 113),Z6167,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z6853 u68 68),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,Z6913,(R u65 Z28 65)⟩,⟨Z1005,Z4504,Z7608,Z1005⟩,⟨Z1874,(R (R Z5422 u90 90) u102 102),Z1874,Z1874⟩,⟨Z2695,Z6210,Z2695,Z2695⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3761,(R Z7085 u88 88),(R u79 (R u72 Z331 72) 79)⟩,⟨(R Z1179 u88 88),Z5075,Z7751,(R Z1179 u88 88)⟩,⟨Z2142,(R Z5582 u90 90),Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6420,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z647 79),Z4180,Z7224,(R u79 Z647 79)⟩,⟨Z1382,Z5206,Z1382,Z1382⟩,⟨Z2340,Z5857,Z2340,Z2340⟩,⟨(R u108 Z3111 108),Z6608,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z864,(R Z4334 u102 102),Z7425,Z864⟩,⟨Z1534,Z5322,Z1534,Z1534⟩,⟨(R u49 Z2515 49),Z6068,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R (R Z6779 u68 68) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z6971,(R u1 Z45 1)⟩,⟨Z1048,(R Z4625 u103 103),Z7653,Z1048⟩,⟨Z1933,(R Z5477 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z6264,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,Z7127,(R u65 Z437 65)⟩,⟨Z1260,(R Z5102 u90 90),Z7784,Z1260⟩,⟨(R u108 Z2166 108),(R Z5683 u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2977,Z6472,Z2977,Z2977⟩⟩,⟨⟨Z691,Z4208,Z7253,Z691⟩,⟨(R Z1418 u12 12),(R Z5229 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2358,(R Z5964 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6698,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z925,Z4366,Z7471,Z925⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5340,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2538 113),Z6102,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),(R Z6814 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,Z6995,(R u65 Z130 65)⟩,⟨Z1084,Z4676,Z7694,Z1084⟩,⟨Z2032,(R (R Z5523 u90 90) u102 102),Z2032,Z2032⟩,⟨(R u63 Z2814 63),Z6314,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u12 12),Z3875,Z7162,(R Z483 u12 12)⟩,⟨Z1295,(R Z5158 u102 102),Z7841,Z1295⟩,⟨Z2189,(R Z5800 u102 102),Z2189,Z2189⟩,⟨(R Z3015 u90 90),Z6534,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4257 u90 90),(R Z7307 u88 88),(R Z720 u80 80)⟩,⟨Z1479,Z5257,Z1479,Z1479⟩,⟨Z2384,(R Z5998 u68 68),Z2384,Z2384⟩,⟨(R u118 Z3212 118),(R Z6733 u68 68),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z960,(R Z4412 u90 90),(R Z7515 u88 88),Z960⟩,⟨(R u36 Z1724 36),(R (R Z5382 u102 102) u103 103),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6134,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3376,(R Z6838 u68 68),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z247,Z3706,Z7046,Z247⟩,⟨(R Z1123 u88 88),Z4724,Z7722,(R Z1123 u88 88)⟩,⟨Z2107,(R (R Z5563 u90 90) u103 103),Z2107,Z2107⟩,⟨(R Z2883 u54 54),(R Z6366 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4134 u90 90),Z7195,(R u79 Z550 79)⟩,⟨Z1341,Z5182,Z1341,Z1341⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5819 u103 103),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u127 Z3063 127),Z6566,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4294,Z7352,(R u79 Z752 79)⟩,⟨(R u32 Z1502 32),Z5299,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6034,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6751 u68 68),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z978,Z4460,(R Z7542 u88 88),Z978⟩,⟨(R (R Z1813 u100 100) u103 103),Z5400,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2636 113),Z6174,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z6866 u68 68),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z6880 u68 68),(R u1 Z15 1)⟩,⟨Z983,(R Z4480 u102 102),(R Z7553 u88 88),Z983⟩,⟨(R u36 Z1822 36),Z5406,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2658,Z6186,Z2658,Z2658⟩⟩,⟨⟨Z272,Z3719,Z7058,Z272⟩,⟨Z1135,(R Z5059 u90 90),Z7734,Z1135⟩,⟨Z2119,(R Z5569 u90 90),Z2119,Z2119⟩,⟨Z2891,(R Z6392 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z594 76),Z4144,(R Z7205 u88 88),(R u76 Z594 76)⟩,⟨Z1355,Z5193,Z1355,Z1355⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5827 u103 103),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3092 u44 44),Z6574,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4304,Z7380,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1507,Z5308,Z1507,Z1507⟩,⟨(R Z2477 u44 44),(R Z6046 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z6756 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3557,Z6936,(R u65 Z34 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4596 u102 102),Z7635,(R (R Z1021 u68 68) u88 88)⟩,⟨Z1896,(R Z5429 u90 90),Z1896,Z1896⟩,⟨Z2700,Z6232,Z2700,Z2700⟩⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z3769,Z7097,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨Z1189,Z5083,Z7763,Z1189⟩,⟨Z2153,(R Z5618 u102 102),Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z6438,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4189,Z7232,(R u79 Z659 79)⟩,⟨Z1392,(R Z5214 u103 103),Z1392,Z1392⟩,⟨Z2347,Z5879,Z2347,Z2347⟩,⟨(R u108 Z3116 108),Z6632,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z888,Z4344,Z7436,Z888⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5327 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),Z6079,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6789 u68 68),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,Z6979,(R u65 Z70 65)⟩,⟨Z1070,(R Z4640 u103 103),Z7663,Z1070⟩,⟨(R Z1945 u54 54),Z5491,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2790 118),Z6284,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3858,Z7133,(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),(R Z5109 u90 90),Z7797,(R Z1282 u90 90)⟩,⟨(R u108 Z2173 108),(R (R Z5789 u102 102) u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2989,Z6494,Z2989,Z2989⟩⟩,⟨⟨Z696,Z4234,Z7264,Z696⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5234 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2363,(R (R Z5976 u68 68) u88 88),Z2363,Z2363⟩,⟨(R u127 Z3166 127),(R Z6713 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z936,(R (R Z4386 u90 90) u102 102),(R Z7500 u88 88),Z936⟩,⟨Z1659,Z5347,Z1659,Z1659⟩,⟨(R u49 Z2544 49),Z6112,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,(R Z6820 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3680,Z7010,(R u1 Z200 1)⟩,⟨(R Z1100 u54 54),Z4692,Z7704,(R Z1100 u54 54)⟩,⟨(R u36 Z2041 36),(R Z5531 u90 90),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z2826 63),Z6334,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3881,Z7176,(R u76 Z496 76)⟩,⟨Z1300,(R Z5163 u102 102),Z1300,Z1300⟩,⟨(R Z2214 u44 44),(R Z5806 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4264,Z7320,(R u15 Z728 15)⟩,⟨Z1490,(R Z5283 u102 102),Z1490,Z1490⟩,⟨(R Z2396 u102 102),(R Z6008 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u118 Z3221 118),(R Z6738 u68 68),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z966,Z4424,(R Z7523 u88 88),Z966⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5388 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),Z6144,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z6844 u68 68),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,Z6901,(R u65 Z21 65)⟩,⟨Z987,Z4488,Z7577,Z987⟩,⟨(R u36 Z1830 36),Z5412,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2669,Z6194,Z2669,Z2669⟩⟩,⟨⟨(R u72 Z285 72),Z3738,Z7072,(R u72 Z285 72)⟩,⟨(R Z1154 u31 31),Z5066,Z7740,(R Z1154 u31 31)⟩,⟨Z2130,(R Z5573 u90 90),Z2130,Z2130⟩,⟨Z2902,Z6406,Z2902,Z2902⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4164,(R Z7212 u88 88),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R Z1366 u31 31),(R Z5199 u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2312,(R Z5834 u103 103),Z2312,Z2312⟩,⟨(R Z3096 u44 44),Z6588,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4312,(R Z7401 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u32 Z1512 32),(R Z5313 u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u108 Z2492 108),Z6056,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3256 127),(R Z6763 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z6943,(R u1 Z38 1)⟩,⟨Z1031,(R Z4606 u102 102),Z7643,Z1031⟩,⟨(R (R Z1920 u102 102) u103 103),Z5441,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6246,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z3823,Z7106,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u32 Z1200 32),(R Z5088 u90 90),Z7772,(R u32 Z1200 32)⟩,⟨(R Z2157 u44 44),(R Z5628 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2956 113),Z6452,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z676,Z4194,Z7239,Z676⟩,⟨Z1396,Z5220,Z1396,Z1396⟩,⟨Z2351,(R Z5954 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6662,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z911 u90 90),Z4352,Z7444,(R Z911 u90 90)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5333 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),Z6088,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z6795 u68 68) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z6986,(R u1 Z91 1)⟩,⟨Z1075,Z4656,Z7675,Z1075⟩,⟨Z1983,Z5504,Z1983,Z1983⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6298,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z459,Z3863,Z7142,Z459⟩,⟨Z1287,(R Z5114 u90 90),Z7807,Z1287⟩,⟨(R u108 Z2177 108),(R (R Z5793 u102 102) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2997,Z6508,Z2997,Z2997⟩⟩,⟨⟨Z706,Z4242,Z7275,Z706⟩,⟨Z1456,Z5244,Z1456,Z1456⟩,⟨Z2367,(R Z5984 u68 68),Z2367,Z2367⟩,⟨(R Z3198 u54 54),(R Z6720 u68 68),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z941,(R Z4396 u90 90),(R Z7504 u88 88),Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5351,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6120,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z6828 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3686,Z7026,(R u65 Z225 65)⟩,⟨Z1110,Z4704,Z7711,Z1110⟩,⟨(R Z2054 u8 8),(R (R Z5554 u90 90) u102 102),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u127 Z2847 127),(R Z6350 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z3918 u90 90),Z7181,(R Z510 u90 90)⟩,⟨Z1304,(R Z5168 u103 103),Z1304,Z1304⟩,⟨(R u108 Z2224 108),(R Z5810 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4280 u102 102),Z7334,(R u15 Z737 15)⟩,⟨Z1494,(R Z5289 u103 103),Z1494,Z1494⟩,⟨(R Z2400 u102 102),(R Z6019 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6742 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z971,Z4444,(R Z7528 u88 88),Z971⟩,⟨(R u36 Z1770 36),(R Z5393 u103 103),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),Z6158,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R Z6849 u68 68),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6906,(R u65 Z25 65)⟩,⟨Z995,Z4498,Z7594,Z995⟩,⟨(R (R u36 Z1839 36) u44 44),Z5417,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2686,Z6202,Z2686,Z2686⟩⟩,⟨⟨(R u15 Z314 15),Z3758,(R Z7082 u88 88),(R u15 Z314 15)⟩,⟨Z1174,Z5072,Z7745,Z1174⟩,⟨Z2135,(R Z5579 u90 90),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6414,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4174,Z7217,(R u15 Z634 15)⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨Z2327,Z5849,Z2327,Z2327⟩,⟨(R u108 Z3105 108),Z6599,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4320,Z7411,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u32 Z1516 32),(R Z5319 u103 103),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2510 49),Z6063,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6772 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R Z6953 u88 88),(R u1 Z42 1)⟩,⟨Z1044,(R Z4616 u102 102),Z7648,Z1044⟩,⟨Z1928,(R (R Z5473 u102 102) u103 103),Z1928,Z1928⟩,⟨(R u113 Z2738 113),Z6254,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3829,Z7117,(R u1 Z421 1)⟩,⟨Z1247,Z5095,Z7779,Z1247⟩,⟨(R u108 Z2163 108),Z5650,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2966,Z6460,Z2966,Z2966⟩⟩,⟨⟨Z688,Z4202,Z7247,Z688⟩,⟨(R u32 Z1405 32),(R (R Z5226 u90 90) u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2355,(R Z5959 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3151 127),Z6672,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4360,Z7452,(R Z915 u90 90)⟩,⟨(R u32 Z1617 32),(R Z5337 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u113 Z2535 113),Z6098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3292 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z6992,(R u65 Z127 65)⟩,⟨Z1079,Z4668,Z7690,Z1079⟩,⟨Z2002,(R Z5517 u90 90),Z2002,Z2002⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6308,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R Z480 u12 12),Z3869,Z7154,(R Z480 u12 12)⟩,⟨Z1292,Z5135,Z7829,Z1292⟩,⟨Z2181,(R Z5797 u102 102),Z2181,Z2181⟩,⟨Z3012,Z6524,Z3012,Z3012⟩⟩,⟨⟨Z717,Z4252,Z7291,Z717⟩,⟨(R Z1470 u31 31),Z5251,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2378,(R Z5992 u68 68),Z2378,Z2378⟩,⟨(R Z3203 u54 54),(R Z6728 u68 68),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z951,(R Z4406 u90 90),(R Z7511 u88 88),Z951⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5360,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),Z6128,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3357,(R Z6833 u68 68),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3701,Z7042,(R u65 Z233 65)⟩,⟨(R u118 Z1120 118),Z4714,Z7717,(R u118 Z1120 118)⟩,⟨Z2084,(R (R Z5558 u90 90) u102 102),Z2084,Z2084⟩,⟨Z2866,(R Z6360 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4128,Z7191,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1308,Z5177,Z1308,Z1308⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5814 u102 102),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3057 127),Z6558,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4288,Z7345,(R u79 Z749 79)⟩,⟨Z1499,Z5295,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6748 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z975,Z4454,(R Z7536 u88 88),Z975⟩,⟨Z1782,Z5397,Z1782,Z1782⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z6855 u68 68),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,Z6914,(R u65 Z29 65)⟩,⟨Z1011,Z4508,Z7617,Z1011⟩,⟨Z1875,(R (R Z5423 u90 90) u103 103),Z1875,Z1875⟩,⟨(R Z2696 u100 100),Z6212,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3762,(R Z7089 u88 88),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1180 u88 88),Z5076,Z7753,(R Z1180 u88 88)⟩,⟨Z2143,(R Z5583 u90 90),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6422,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z648 79),Z4182,Z7226,(R u79 Z648 79)⟩,⟨Z1387,Z5207,Z1387,Z1387⟩,⟨Z2342,Z5859,Z2342,Z2342⟩,⟨Z3112,Z6615,Z3112,Z3112⟩⟩,⟨⟨Z875,(R Z4336 u102 102),Z7427,Z875⟩,⟨Z1535,Z5323,Z1535,Z1535⟩,⟨(R u49 Z2518 49),Z6070,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z6782 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,Z6972,(R u65 Z66 65)⟩,⟨Z1051,(R Z4628 u103 103),Z7654,Z1051⟩,⟨Z1935,(R Z5478 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2745 113),Z6270,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,Z7128,(R u65 Z440 65)⟩,⟨Z1273,(R Z5103 u90 90),Z7786,Z1273⟩,⟨Z2168,(R Z5685 u103 103),Z2168,Z2168⟩,⟨Z2978,Z6482,Z2978,Z2978⟩⟩,⟨⟨Z692,(R Z4218 u102 102),Z7254,Z692⟩,⟨(R u76 Z1428 76),(R Z5230 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2359,(R Z5966 u68 68),Z2359,Z2359⟩,⟨(R u127 Z3162 127),Z6699,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z926,Z4368,Z7473,Z926⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5343 u102 102),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2539 113),Z6104,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R Z3316 u96 96),(R Z6815 u68 68),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3666,Z6998,(R Z139 u68 68)⟩,⟨Z1087,Z4678,Z7696,Z1087⟩,⟨Z2033,(R Z5525 u90 90),Z2033,Z2033⟩,⟨(R u63 Z2815 63),Z6318,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z484,Z3876,Z7167,Z484⟩,⟨Z1296,(R Z5159 u102 102),Z7850,Z1296⟩,⟨Z2203,(R Z5801 u102 102),Z2203,Z2203⟩,⟨(R Z3016 u90 90),Z6535,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4258 u90 90),(R Z7308 u88 88),(R Z721 u80 80)⟩,⟨Z1480,(R Z5278 u102 102),Z1480,Z1480⟩,⟨Z2386,(R Z6000 u68 68),Z2386,Z2386⟩,⟨(R u118 Z3214 118),(R (R Z6734 u68 68) u88 88),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z961,(R Z4414 u90 90),(R Z7518 u88 88),Z961⟩,⟨(R u36 Z1725 36),(R Z5383 u102 102),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2575 113),Z6136,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R Z6839 u68 68),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z257,Z3708,Z7049,Z257⟩,⟨Z1129,Z4728,Z7727,Z1129⟩,⟨Z2108,(R (R Z5564 u90 90) u103 103),Z2108,Z2108⟩,⟨Z2884,(R Z6368 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u79 Z551 79),(R Z4136 u90 90),Z7199,(R u79 Z551 79)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨(R u108 Z2280 108),(R Z5823 u103 103),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3068,Z6567,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z753 79),Z4296,Z7356,(R u79 Z753 79)⟩,⟨(R u32 Z1503 32),Z5300,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6036,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6752 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z979,Z4464,(R Z7543 u88 88),Z979⟩,⟨(R (R Z1814 u100 100) u103 103),Z5401,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2645,(R Z6178 u88 88),Z2645,Z2645⟩,⟨Z3495,(R Z6868 u68 68),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34852 ok34852)
