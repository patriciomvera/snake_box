import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s16157 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265069181109560524844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 945863679390810168) (lf 11611185293) (lf 11611185293)) (lf 12987084341976450695200) (lf 3416479)) (node (node (lf 86321394720907) (lf 6272631650169745866760) (lf 86321394720907) (lf 86321394720907)) (lf 16980074669) (lf 15772246187) (lf 954870334929666092)) (node (node (lf 10268893331) (lf 1098955282677432332) (lf 10268893331) (lf 10268893331)) (lf 7315628045) (lf 1135043461982863572) (lf 1117009268907638868)) (node (node (lf 6509830173) (lf 765702099828031524) (lf 6509830173) (lf 6509830173)) (lf 16711950551) (lf 8658034801) (lf 9298086833846011674640))) (node (node (node (lf 4630585349) (lf 8265069182209072152622) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688721) (lf 8117513256112264724548) (lf 62125695688721) (lf 62125695688721)) (lf 1925283) (lf 107212047974416)) (node (node (lf 13892706443) (lf 1062924286098341896) (lf 13892706443) (lf 13892706443)) (lf 1728707) (lf 1135039063399366828) (lf 963877534318641198)) (node (node (lf 10268893333) (lf 9002956940865608237068) (lf 10268893333) (lf 10268893333)) (lf 7584096335) (lf 66528306077753) (lf 1135043458626453624)) (node (node (lf 1368227) (lf 8707664933691781955620) (lf 1368227) (lf 1368227)) (lf 121510733373595) (lf 3424537) (lf 774702703623634968))) (node (node (node (lf 10134560903) (lf 1080977167783411784) (lf 10134560903) (lf 10134560903)) (node (lf 7852204069) (lf 9003074068540780544074) (lf 7852204069) (lf 7852204069)) (lf 16443547845) (lf 878304192119652376)) (node (node (lf 87970662154376) (lf 8559955859918876213260) (lf 87970662154376) (lf 87970662154376)) (lf 57729259987013) (lf 70926084186161) (lf 1116999922186387510)) (node (node (lf 14698373275) (lf 9002776801278559600660) (lf 14698373275) (lf 14698373275)) (lf 133605361361107) (lf 16846315707) (lf 8043483056850111528976)) (node (node (lf 15637733541) (lf 891806189405798442) (lf 15637733541) (lf 15637733541)) (lf 6510321749) (lf 3408183) (lf 8265069170114444247064))) (node (node (node (lf 10268778629) (lf 9298276037806919712880) (lf 10268778629) (lf 10268778629)) (lf 3825655833) (lf 13282160193960349040712) (lf 107212853280796)) (node (node (lf 86321931657363) (lf 9002776796880513089548) (lf 86321931657363) (lf 86321931657363)) (lf 893003) (lf 16577880243) (lf 123158389325896)) (node (node (lf 8117288054694580748428) (lf 1098959680723943444) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16443482325) (lf 16980484317) (lf 9150368766067990708240)) (node (node (lf 8633913990596238000266) (lf 1044942872669356080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 123709890928797) (lf 3318163) (lf 8855392004271011168284)))) (node (node (node (node (lf 1335429) (lf 8855446056262632734764) (lf 1335429) (lf 1335429)) (node (lf 1062944631225090188) (lf 1062960569982206008) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 106994141370981130044981282) (lf 3359103)) (node (node (lf 6346382602072256233604) (lf 765686707202113544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 2072733) (lf 7584194605) (lf 1080971124496269356)) (node (node (lf 12282159251) (lf 8117450174931155845132) (lf 12282159251) (lf 12282159251)) (lf 1071978770998051014) (lf 8121147479) (lf 1080981571400237142)) (node (node (lf 10805813401) (lf 7305676355290286866468) (lf 10805813401) (lf 10805813401)) (lf 16711852185) (lf 17249050865) (lf 8855419019271705673744))) (node (node (node (lf 11074084997) (lf 8265105211006091182126) (lf 11074084997) (lf 11074084997)) (node (lf 133603213631667) (lf 8707854102468317904964) (lf 133603213631667) (lf 133603213631667)) (lf 1876069) (lf 1008895936393117712)) (node (node (lf 1187857) (lf 8707745983091911983112) (lf 1187857) (lf 1187857)) (lf 97926681115941660810297348) (lf 7449731119) (lf 1080959579020197934)) (node (node (lf 720660063086346376) (lf 8707908114877520871436) (lf 720660063086346376) (lf 720660063086346376)) (lf 925769) (lf 16712130805) (lf 6715299469142098378768)) (node (node (lf 10773348923200854310916) (lf 9002893903664964468772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9224371956933029609626) (lf 3440925) (lf 9150359763266782461976))) (node (node (node (lf 13355835527) (lf 1135030259721961544) (lf 13355835527) (lf 13355835527)) (node (lf 1387172460663029796) (lf 9003074078436385194076) (lf 1387172460663029796) (lf 1387172460663029796)) (lf 7047274567) (lf 963859940656201752)) (node (node (lf 12013707411) (lf 6567779557548658819084) (lf 12013707411) (lf 12013707411)) (lf 57729259986953) (lf 141303419347177) (lf 954870335869190202)) (node (node (lf 10478164982626875818004) (lf 1062930883168043028) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1744981) (lf 2072701) (lf 6420241635954756255760)) (node (node (lf 15570616484) (lf 7305793452179133595690) (lf 15570616484) (lf 15570616484)) (lf 6510321693) (lf 3391803) (lf 9150539907251877609496))) (node (node (node (lf 9597722763) (lf 7231754255613330292744) (lf 9597722763) (lf 9597722763)) (lf 1531963) (lf 16712016101) (lf 981891931620196380)) (node (node (lf 117108525703317) (lf 990868890009862156) (lf 117108525703317) (lf 117108525703317)) (lf 5033730061) (lf 9224480056519836713138) (lf 138551552344136)) (node (node (lf 86441664369572614215221262) (lf 8560172037099036901396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 16443416725) (lf 2105595) (lf 8855256889685120040976)) (node (node (lf 26941055131661) (lf 1098993765584617520) (lf 26941055131661) (lf 26941055131661)) (lf 1135030266232520860) (lf 3514795) (lf 9298167905236374257692)))) (node (node (node (node (lf 1335431) (lf 9298239971626505338924) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 1099008059235991608) (lf 96218744414351) (lf 96218744414351)) (lf 1876163) (lf 878285499884830736)) (node (node (lf 774704907278172292) (lf 8707628889501600137224) (lf 774704907278172292) (lf 774704907278172292)) (lf 516143) (lf 139104396091621) (lf 819750800632234030)) (node (node (lf 14429905047) (lf 8117459182130410602508) (lf 14429905047) (lf 14429905047)) (lf 8781650092016033906830) (lf 16712130775) (lf 1117012567442522202)) (node (node (lf 10805780625) (lf 90163711967268) (lf 10805780625) (lf 10805780625)) (lf 1117015867253227672) (lf 2105593) (lf 9298167898639304491024))) (node (node (node (lf 13221601413) (lf 9150666020136072118318) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376418857106) (lf 9003074065242245660740) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6778560549) (lf 1134996725959720976)) (node (node (lf 1140957193) (lf 9002956938666584981512) (lf 1140957193) (lf 1140957193)) (lf 47834058006599) (lf 16175194287) (lf 1135014320159031342)) (node (node (lf 6107389979) (lf 738671705970737172) (lf 6107389979) (lf 6107389979)) (lf 925713) (lf 2056315) (lf 8264825971336519286800)) (node (node (lf 1368103) (lf 8707908128071660404772) (lf 1368103) (lf 1368103)) (lf 6510321755) (lf 3440927) (lf 7822203197156533583896))) (node (node (node (lf 1122313) (lf 9150593980134220103758) (lf 1122313) (lf 1122313)) (lf 93696104730989123407855638) (lf 15638257863) (lf 1080971123154092056)) (node (node (lf 12013756563) (lf 8560027917512914272268) (lf 12013756563) (lf 12013756563)) (lf 7047028745) (lf 140753663541480) (lf 1080971125435793466)) (node (node (lf 10537361549) (lf 7305712375291212873748) (lf 10537361549) (lf 10537361549)) (lf 46734814781461) (lf 14020102025499227619420) (lf 8264916043329066860560)) (node (node (lf 15570600072) (lf 9003001993354556440618) (lf 15570600072) (lf 15570600072)) (lf 68725718556701) (lf 3547567) (lf 8264916049926136627228))) (node (node (node (lf 11476787339) (lf 8707493781512778776584) (lf 11476787339) (lf 11476787339)) (lf 16845856947) (lf 16040960235) (lf 1135014318951071772)) (node (node (lf 7822122132367603810436) (lf 7231925394598193938444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 761925) (lf 8121131093) (lf 1008919579315667022)) (node (node (lf 1826977) (lf 9002920916466635718676) (lf 1826977) (lf 1826977)) (lf 12618104422856248573974) (lf 2056439) (lf 8855274904083629555728)) (node (node (lf 59926403964941) (lf 1062947375842525234) (lf 59926403964941) (lf 59926403964941)) (lf 778331) (lf 3252619) (lf 9150368781461153497132)))) (node (node (node (node (lf 1597579) (lf 9150404811357684154414) (lf 1597579) (lf 1597579)) (node (lf 130853629149326) (lf 7748542345840383574084) (lf 130853629149326) (lf 130853629149326)) (lf 1892547) (lf 878296495001272336)) (node (node (lf 9731956871) (lf 1044909887320358920) (lf 9731956871) (lf 9731956871)) (lf 565315) (lf 9298240007368016167084) (lf 107214061240366)) (node (node (lf 10330428900450345598996) (lf 7748542315054057996300) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 647185) (lf 16577781975) (lf 1117015865977405536)) (node (node (lf 1843361) (lf 801730897383931940) (lf 1843361) (lf 1843361)) (lf 1794139) (lf 3219847) (lf 6420169582758764707864))) (node (node (node (lf 7231862348606289805445) (lf 9150666024534118629430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3422855189) (lf 8117513259410799607882) (lf 3422855189) (lf 3422855189)) (lf 15638241445) (lf 878296495538143256)) (node (node (lf 88520417976457) (lf 6272559594774731063308) (lf 88520417976457) (lf 88520417976457)) (lf 1035941177349128326) (lf 16040911023) (lf 954870335600754742)) (node (node (lf 12550627475) (lf 8707601874500905631764) (lf 12550627475) (lf 12550627475)) (lf 7584096273) (lf 16980599027) (lf 6715317483540607893520)) (node (node (lf 12282290311) (lf 93462246850602) (lf 12282290311) (lf 12282290311)) (lf 68725718605909) (lf 3375413) (lf 9297942723055982067736))) (node (node (node (lf 9731907719) (lf 9298239993616737894484) (lf 9731907719) (lf 9731907719)) (lf 100617260679318) (lf 16577781959) (lf 783715955829489692)) (node (node (lf 1946361877) (lf 765688905688498188) (lf 1946361877) (lf 1946361877)) (lf 1053955576127045770) (lf 16846332147) (lf 116561319460936)) (node (node (lf 10537312397) (lf 909808493555810324) (lf 10537312397) (lf 10537312397)) (lf 14832804051) (lf 17249050861) (lf 6862972500923845558288)) (node (node (lf 129205167055019) (lf 129749620293680) (lf 129205167055019) (lf 129205167055019)) (lf 123709890977949) (lf 3490135) (lf 8264925057125391384604))) (node (node (node (lf 1155085) (lf 7231790284410349322248) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 16040943819) (lf 94568939323436)) (node (node (lf 954848893111279748) (lf 891789696731381772) (lf 954848893111279748) (lf 954848893111279748)) (lf 892941) (lf 139104933028069) (lf 963886881576763476)) (node (node (lf 1237135) (lf 9003001981259928535060) (lf 1237135) (lf 1237135)) (lf 9076798001593970114710) (lf 1153058960071049438) (lf 1116971880478736400)) (node (node (lf 59926403915789) (lf 9003001997752602951730) (lf 59926403915789) (lf 59926403915789)) (lf 1827035) (lf 3506553) (lf 927836086473392172))))) (node (node (node (node (node (lf 1106053) (lf 8855364991469339918380) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 1062957271447273528) (lf 15906218149) (lf 15906218149)) (lf 17248821469) (lf 3441021)) (node (node (lf 95117487743115) (lf 6567779555349635563528) (lf 95117487743115) (lf 95117487743115)) (lf 16980074653) (lf 1941613) (lf 981891932693938220)) (node (node (lf 10268893319) (lf 7305793435686459179020) (lf 10268893319) (lf 10268893319)) (lf 5302214727) (lf 1117027414004498644) (lf 1135023667417153620)) (node (node (lf 2214797329) (lf 6567806592340562624548) (lf 2214797329) (lf 2214797329)) (lf 15101255833) (lf 8658034785) (lf 9150539902853831098384))) (node (node (node (lf 4630814725) (lf 9298086850338686091310) (lf 4630814725) (lf 4630814725)) (node (lf 62125695672337) (lf 8560235113882099269700) (lf 62125695672337) (lf 62125695672337)) (lf 1990851) (lf 927848735286345744)) (node (node (lf 11745222791) (lf 7305793433487435923464) (lf 11745222791) (lf 11745222791)) (lf 5704851525) (lf 1957999) (lf 981891932828155950)) (node (node (lf 10268893321) (lf 8560280119092047478796) (lf 10268893321) (lf 10268893321)) (lf 6510206993) (lf 13872528070710259515496) (lf 5756068777307456864272)) (node (node (lf 1400995) (lf 1062939679261130788) (lf 1400995) (lf 1400995)) (lf 9224371956933029675210) (lf 3490073) (lf 7600833261072361553944))) (node (node (node (lf 11208302727) (lf 1117005965339246664) (lf 11208302727) (lf 11208302727)) (node (lf 7852204053) (lf 9003002015344788996178) (lf 7852204053) (lf 7852204053)) (lf 16443547813) (lf 107212584845336)) (node (node (lf 5570453523) (lf 8707529812508821061644) (lf 5570453523) (lf 5570453523)) (lf 40136939708425) (lf 7584194609) (lf 1135014320695902262)) (node (node (lf 8043618171440365453450) (lf 801722100888240148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 133605361377491) (lf 16846250203) (lf 8264843985735028801552)) (node (node (lf 15637733513) (lf 1044928579018096682) (lf 15637733513) (lf 15637733513)) (lf 68725987057749) (lf 3424567) (lf 8855364980474223640600))) (node (node (node (lf 10268844169) (lf 5460866824533992112136) (lf 10268844169) (lf 10268844169)) (lf 8120639543) (lf 16175145191) (lf 927848736091652124)) (node (node (lf 117108257235091) (lf 76969572433932) (lf 117108257235091) (lf 117108257235091)) (lf 614413) (lf 16846315731) (lf 131952334995528)) (node (node (lf 270363) (lf 7453367392674450538516) (lf 270363) (lf 270363)) (lf 14832803989) (lf 9445872513900345131228) (lf 9297942718657935556624)) (node (node (lf 8633913991695749628042) (lf 1098986069003108400) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 139103322218653) (lf 3375457) (lf 8265123215508996046876)))) (node (node (node (node (lf 1597573) (lf 9150593961442522431532) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1098993765584617528) (lf 1433647) (lf 1433647)) (lf 1892581) (lf 3383707)) (node (node (lf 702640716170477700) (lf 7231889363602151653384) (lf 702640716170477700) (lf 702640716170477700)) (lf 138550948757660) (lf 8389500973) (lf 1116987276527599660)) (node (node (lf 14429642899) (lf 8560172032700990390284) (lf 14429642899) (lf 14429642899)) (lf 999912930287337614) (lf 8121147447) (lf 1135024766928781398)) (node (node (lf 10805813393) (lf 8560054952304818077732) (lf 10805813393) (lf 10805813393)) (lf 16711950489) (lf 17249050849) (lf 9298140877041540218896))) (node (node (node (lf 13221568645) (lf 8265123225404600696878) (lf 13221568645) (lf 13221568645)) (node (lf 837769598262853778) (lf 9003002007648207601732) (lf 837769598262853778) (lf 837769598262853778)) (lf 7047258181) (lf 1008913528579162128)) (node (node (lf 26939175854093) (lf 9002893888271801679880) (lf 26939175854093) (lf 26939175854093)) (lf 125358554259650) (lf 16175194347) (lf 1116988376039227438)) (node (node (lf 1269787) (lf 9003056020057410568204) (lf 1269787) (lf 1269787)) (lf 598033) (lf 16712130793) (lf 684626313029550096)) (node (node (lf 15369347237) (lf 8707755005684329529380) (lf 15369347237) (lf 15369347237)) (lf 9224371956382669815962) (lf 3490077) (lf 6715398552731947221016))) (node (node (node (lf 11208417415) (lf 1117024657037197384) (lf 11208417415) (lf 11208417415)) (node (lf 1387172460663029780) (lf 9003074085033454960744) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 6912794663) (lf 963877532842246168)) (node (node (lf 14161191059) (lf 738667308461096972) (lf 14161191059) (lf 14161191059)) (lf 7047028805) (lf 1153054011731837160) (lf 963877535123947578)) (node (node (lf 10478164982626875817996) (lf 1098959680723877908) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 51132995625029) (lf 68727329366109) (lf 6715389541134645952528)) (node (node (lf 127554490237064) (lf 8560172049193664806954) (lf 127554490237064) (lf 127554490237064)) (lf 68725987057693) (lf 3440955) (lf 8855446045267516456984))) (node (node (node (lf 10403029131) (lf 7305541231908302716936) (lf 10403029131) (lf 10403029131)) (lf 11585104751532957909018) (lf 16712081641) (lf 1008913529384468508)) (node (node (lf 117108257235077) (lf 1044912086343614476) (lf 117108257235077) (lf 117108257235077)) (lf 7315628107) (lf 2007157) (lf 954876383787122766)) (node (node (lf 1319067) (lf 9002893894868871446548) (lf 1319067) (lf 1319067)) (lf 9003002017000365523092) (lf 2105591) (lf 9150404794865009737744)) (node (node (lf 59926672416811) (lf 1098999263142838320) (lf 59926672416811) (lf 59926672416811)) (lf 1135028616763703452) (lf 3539297) (lf 9298239962830412316700)))) (node (node (node (node (lf 1597575) (lf 7600878309163263246382) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 8560181070686570725444) (lf 131403384971431) (lf 131403384971431)) (lf 1876131) (lf 734172510832263184)) (node (node (lf 774704907479523460) (lf 882780298319101960) (lf 774704907479523460) (lf 774704907479523460)) (lf 2105505) (lf 132507057823917) (lf 878301994572759086)) (node (node (lf 1253401) (lf 8560181039900245147660) (lf 1253401) (lf 1253401)) (lf 647241) (lf 16712130743) (lf 1135026965952036954)) (node (node (lf 1319065) (lf 1044925280483147812) (lf 1319065) (lf 1319065)) (lf 136353804877976) (lf 17248952545) (lf 9150666003643397701648))) (node (node (node (lf 11074183301) (lf 9298239972726016966702) (lf 11074183301) (lf 11074183301)) (node (lf 8929061901273685835922) (lf 9003002008747719229510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 15906709733) (lf 1135014318145765392)) (node (node (lf 3288473613) (lf 8707908112678497615880) (lf 3288473613) (lf 3288473613)) (lf 118211393151111) (lf 16040943823) (lf 878304194132918326)) (node (node (lf 10537361555) (lf 7231862348601457147924) (lf 10537361555) (lf 10537361555)) (lf 7584096329) (lf 8389615707) (lf 8855121781696298680336)) (node (node (lf 12282355879) (lf 9003056033251550101540) (lf 12282355879) (lf 12282355879)) (lf 68725987057755) (lf 3227941) (lf 8264925054926368129048))) (node (node (node (lf 40133852274697) (lf 9150666037728258162766) (lf 40133852274697) (lf 40133852274697)) (lf 93696104730989123407757334) (lf 15638257831) (lf 1116999920173121560)) (node (node (lf 14161240211) (lf 8707601870102859120652) (lf 14161240211) (lf 14161240211)) (lf 6107553867) (lf 140753663525096) (lf 1116999922454822970)) (node (node (lf 14832345243) (lf 8560090972305744085012) (lf 14832345243) (lf 14832345243)) (lf 64327135158293) (lf 14020102025499227553884) (lf 8855211853688846254096)) (node (node (lf 32438747504683) (lf 8707908131370195288106) (lf 32438747504683) (lf 32438747504683)) (lf 8389369885) (lf 3195205) (lf 8855211860285916020764))) (node (node (node (lf 11476885643) (lf 9002641686692668473352) (lf 11476885643) (lf 11476885643)) (lf 12550758555) (lf 16846266603) (lf 783720904101576748)) (node (node (lf 954848893111279762) (lf 8560090967907697573900) (lf 954848893111279762) (lf 954848893111279762)) (lf 892997) (lf 8389566549) (lf 1080977173353726030)) (node (node (lf 1269911) (lf 8117513229723985657876) (lf 1269911) (lf 1269911)) (lf 16577650899) (lf 2056431) (lf 927820693310603280)) (node (node (lf 26941055082509) (lf 1098976173398360114) (lf 26941055082509) (lf 26941055082509)) (lf 778327) (lf 3375481) (lf 8264961094718503436332)))) (node (node (node (node (lf 1335443) (lf 8264979110216524578862) (lf 1335443) (lf 1335443)) (node (lf 130853629116558) (lf 8117477227315245695044) (lf 130853629116558) (lf 130853629116558)) (lf 1892515) (lf 783715955024183312)) (node (node (lf 11745239183) (lf 9002812823478508863496) (lf 11745239183) (lf 11745239183)) (lf 1614019) (lf 1080994218402152620) (lf 927848737299611694)) (node (node (lf 10330428896601853558792) (lf 8117477196528920117260) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 6510207049) (lf 16577781943) (lf 1135030264486920288)) (node (node (lf 303139) (lf 7231925407792333471780) (lf 303139) (lf 303139)) (lf 104576584825608357357961242) (lf 3293443) (lf 8855139800492854706200))) (node (node (node (lf 4764803079) (lf 1008908577555415098) (lf 4764803079) (lf 4764803079)) (node (lf 7852154917) (lf 9002956974950468698186) (lf 7852154917) (lf 7852154917)) (lf 16443613413) (lf 783715955561054232)) (node (node (lf 720655664502898824) (lf 666609714423037964) (lf 720655664502898824) (lf 720655664502898824)) (lf 1035945575395639430) (lf 16040714415) (lf 981891933365026870)) (node (node (lf 14698111123) (lf 6567806583544469602324) (lf 14698111123) (lf 14698111123)) (lf 50033618231379) (lf 16980599019) (lf 702640711539064848)) (node (node (lf 15503646887) (lf 1062942977795948586) (lf 15503646887) (lf 15503646887)) (lf 8389369947) (lf 3391797) (lf 8855256894083166552088))) (node (node (node (lf 10268778631) (lf 9298167939321234718810) (lf 10268778631) (lf 10268778631)) (lf 135252212596902) (lf 16577781927) (lf 878297595318222876)) (node (node (lf 46731190542357) (lf 765688906225369100) (lf 46731190542357) (lf 46731190542357)) (lf 1053962173196812426) (lf 16443662547) (lf 117660831105096)) (node (node (lf 121506572181645) (lf 945837291111645204) (lf 121506572181645) (lf 121506572181645)) (lf 14295916741) (lf 139104664527069) (lf 783705504831881232)) (node (node (lf 6862972516324592599178) (lf 891820483057057840) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 139103053766869) (lf 3359067) (lf 8855220867485170778140))) (node (node (node (lf 24740957921293) (lf 7305577260705321746440) (lf 24740957921293) (lf 24740957921293)) (lf 1532061) (lf 16040943787) (lf 107213927022636)) (node (node (lf 1237015) (lf 909804095509299212) (lf 1237015) (lf 1237015)) (lf 7315628101) (lf 136905641205973) (lf 981901280086278228)) (node (node (lf 999887088542466190) (lf 8707908119275567382548) (lf 999887088542466190) (lf 999887088542466190)) (lf 15101255893) (lf 2105473) (lf 1134986279256653840)) (node (node (lf 11611234445) (lf 8707908135768241799218) (lf 11611234445) (lf 11611234445)) (lf 1827031) (lf 3219847) (lf 1008900880974020652))))) (node (node (node (node (node (lf 1138821) (lf 9150512896649229615148) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1098986069003108408) (lf 130303739076749) (lf 130303739076749)) (lf 15101304993) (lf 3506557)) (node (node (lf 86321394720901) (lf 8707601867903835865096) (lf 86321394720901) (lf 86321394720901)) (lf 1417373) (lf 8389533805) (lf 1008900885470511148)) (node (node (lf 12282175639) (lf 7453367388276404027404) (lf 12282175639) (lf 12282175639)) (lf 43435743043599) (lf 1135041812513980628) (lf 981902379597906006)) (node (node (lf 6509830169) (lf 765702100364902436) (lf 6509830169) (lf 6509830169)) (lf 16711950549) (lf 8657969249) (lf 9298113855443775946768))) (node (node (node (lf 9463472261) (lf 8265096203806836424750) (lf 9463472261) (lf 9463472261)) (node (lf 1369155862660497452) (lf 8707809066472044118084) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1990819) (lf 954870333050617872)) (node (node (lf 13892706439) (lf 7748515291257270468616) (lf 13892706439) (lf 13892706439)) (lf 6778691653) (lf 7584211023) (lf 1008901984982138926)) (node (node (lf 10268876937) (lf 8707854071681992327180) (lf 10268876937) (lf 10268876937)) (lf 7583948817) (lf 13872528070710259515448) (lf 6346364587667236257808)) (node (node (lf 1466531) (lf 7453367401470543560740) (lf 1466531) (lf 1466531)) (lf 8191345281055680184474) (lf 3375389) (lf 8264916047727113371672))) (node (node (node (lf 13355786375) (lf 1080987063388209224) (lf 13355786375) (lf 13355786375)) (node (lf 7852040213) (lf 9003056058540317540434) (lf 7852040213) (lf 7852040213)) (lf 15369543845) (lf 927848735823216664)) (node (node (lf 10134659219) (lf 6272631652368769122316) (lf 10134659219) (lf 10134659219)) (lf 7047028807) (lf 7584161841) (lf 107214866546746)) (node (node (lf 1286173) (lf 882786895388868628) (lf 1286173) (lf 1286173)) (lf 133605092909203) (lf 16846250171) (lf 8855139796094808195088)) (node (node (lf 15637717129) (lf 1062942977796014122) (lf 15637717129) (lf 15637717129)) (lf 53332555767837) (lf 3506487) (lf 8265096191712208519192))) (node (node (node (lf 684626317392527492) (lf 6567671468958578475016) (lf 684626317392527492) (lf 684626317392527492)) (lf 66524279136281) (lf 16712016103) (lf 954870333855924252)) (node (node (lf 117108525670547) (lf 882782497342357516) (lf 117108525670547) (lf 117108525670547)) (lf 6241738821) (lf 16846315699) (lf 131954482479176)) (node (node (lf 270359) (lf 7748515297854340235284) (lf 270359) (lf 270359)) (lf 16443416773) (lf 1007735) (lf 819734301850910736)) (node (node (lf 1417261) (lf 1044943972181000240) (lf 1417261) (lf 1417261)) (lf 1135030266232520916) (lf 3408225) (lf 9298140883638609985564)))) (node (node (node (node (lf 1138823) (lf 9298167914032467279916) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 1062977062656868408) (lf 26941189349415) (lf 26941189349415)) (lf 1925349) (lf 3408255)) (node (node (lf 774698310208405636) (lf 7305676339897124077576) (lf 774698310208405636) (lf 774698310208405636)) (lf 516155) (lf 139104396091627) (lf 1116999921515298860)) (node (node (lf 12282159239) (lf 8707745985290935238668) (lf 12282159239) (lf 12282159239)) (lf 1071978770998050958) (lf 16712130803) (lf 1008926176385433690)) (node (node (lf 1319069) (lf 8707628904894762926116) (lf 1319069) (lf 1319069)) (lf 136354475983060) (lf 2105597) (lf 8855446040869469945872))) (node (node (node (lf 10000375941) (lf 8855446057362144362542) (lf 10000375941) (lf 10000375941)) (node (lf 1089973376620322978) (lf 8707908145663846449220) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 7315693637) (lf 1080971122617221136)) (node (node (lf 26939175854089) (lf 8560181037701221892104) (lf 26939175854089) (lf 26939175854089)) (lf 125357547602052) (lf 16175194343) (lf 1116999921649516590)) (node (node (lf 3959660571) (lf 9003074034455920082956) (lf 3959660571) (lf 3959660571)) (lf 925793) (lf 17249018089) (lf 7600743184681767469072)) (node (node (lf 15369281669) (lf 9002902910864219226148) (lf 15369281669) (lf 15369281669)) (lf 1810525) (lf 3522845) (lf 6862972505321892069400))) (node (node (node (lf 13355901063) (lf 1135039055815114824) (lf 13355901063) (lf 13355901063)) (lf 1387172460662915092) (lf 16040927463) (lf 981891931351760920)) (node (node (lf 12013723795) (lf 7231862344203410636812) (lf 12013723795) (lf 12013723795)) (lf 4899512329) (lf 132507124990184) (lf 981891933633462330)) (node (node (lf 10478164980977407000588) (lf 801722101290909716) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 64327672045651) (lf 114852675792889672658419804) (lf 774698305577123856)) (node (node (lf 127554490237064) (lf 8560181056392919564330) (lf 127554490237064) (lf 127554490237064)) (lf 8389369941) (lf 3506491) (lf 9150666008041444212760))) (node (node (node (lf 11476770955) (lf 8117197971152999383048) (lf 11476770955) (lf 11476770955)) (lf 11585104751532957843482) (lf 1117024664621465828) (lf 1080971123422527516)) (node (node (lf 117108525670533) (lf 1062926485121531916) (lf 117108525670533) (lf 117108525670533)) (lf 6241738765) (lf 68727597867093) (lf 963883583041880142)) (node (node (lf 1319063) (lf 9002902902068126203924) (lf 1319063) (lf 1319063)) (lf 1761367) (lf 2105583) (lf 837748700360425488)) (node (node (lf 24741897609229) (lf 1062977062656868400) (lf 24741897609229) (lf 24741897609229)) (lf 1135030266232471708) (lf 3309923) (lf 783720897994670124)))) (node (node (node (node (lf 1204363) (lf 8264961095818015064110) (lf 1204363) (lf 1204363)) (node (lf 96218677297294) (lf 8707755023276515573828) (lf 96218677297294) (lf 96218677297294)) (lf 1925351) (lf 878287698908119056)) (node (node (lf 5301985295) (lf 891787497708060680) (lf 5301985295) (lf 5301985295)) (lf 2097312) (lf 139104396091565) (lf 837765199141748782)) (node (node (lf 31337759285257) (lf 8707754992490189996044) (lf 31337759285257) (lf 31337759285257)) (lf 794703) (lf 16577880279) (lf 1080987066810892384)) (node (node (lf 1319057) (lf 1062939679261065252) (lf 1319057) (lf 1319057)) (lf 136354475983000) (lf 2105585) (lf 9298239956233342550032))) (node (node (node (lf 13221666949) (lf 1008906378532159542) (lf 13221666949) (lf 13221666949)) (node (lf 3825623061) (lf 8707908146763358076998) (lf 3825623061) (lf 3825623061)) (lf 16443580645) (lf 878287699444989976)) (node (node (lf 3288473609) (lf 9003074032256896827400) (lf 3288473609) (lf 3288473609)) (lf 1035945575865442498) (lf 16040943791) (lf 107214598111286)) (node (node (lf 10537361547) (lf 7305649324896429572116) (lf 10537361547) (lf 10537361547)) (lf 6510157841) (lf 8389615675) (lf 9150269686876188377104)) (node (node (lf 11745419399) (lf 9003074047650059616292) (lf 11745419399) (lf 11745419399)) (lf 53332555816989) (lf 3326245) (lf 8855220865286147522584))) (node (node (node (lf 9740205138888510980100) (lf 8855446078252865290324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 100617327796375) (lf 16040911047) (lf 1135014318682636312)) (node (node (lf 14161436819) (lf 9002749775282748817420) (lf 14161436819) (lf 14161436819)) (lf 1053962173398212802) (lf 7718199347) (lf 1135014320964337722)) (node (node (lf 10805813389) (lf 9002812830075578630164) (lf 10805813389) (lf 10805813389)) (lf 64327672045637) (lf 14020102025498824900700) (lf 9150359758868735950864)) (node (node (lf 96218878664843) (lf 97860293378096) (lf 96218878664843) (lf 96218878664843)) (lf 123709890978005) (lf 3342661) (lf 7600842270470639566876))) (node (node (node (lf 13624369291) (lf 6051198663690790535176) (lf 13624369291) (lf 13624369291)) (lf 16845856939) (lf 15906726091) (lf 878301994438541356)) (node (node (lf 954846693886673028) (lf 8707664920497642422284) (lf 954846693886673028) (lf 954846693886673028)) (lf 565261) (lf 139104933028083) (lf 1117005970372755534)) (node (node (lf 1269903) (lf 9002956945263654748180) (lf 1269903) (lf 1269903)) (lf 16577650887) (lf 2023663) (lf 1008885487811231760)) (node (node (lf 59926672416805) (lf 9002893911361545863218) (lf 59926672416805) (lf 59926672416805)) (lf 778319) (lf 3424633) (lf 9150404810258172526636)))) (node (node (node (node (lf 1597587) (lf 8855274920576303972398) (lf 1597587) (lf 1597587)) (node (lf 26941189365777) (lf 8707773037675025088580) (lf 26941189365777) (lf 26941189365777)) (lf 1990891) (lf 878297594512916496)) (node (node (lf 13892722831) (lf 882780298319167496) (lf 13892722831) (lf 13892722831)) (lf 1630403) (lf 1135039063399415980) (lf 954858789453594670)) (node (node (lf 10330428900450345598984) (lf 8707773006888699510796) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 7583948873) (lf 16577650871) (lf 1117024662070427760)) (node (node (lf 319523) (lf 7305712384087305895972) (lf 319523) (lf 319523)) (lf 104576584825608357357895706) (lf 3211529) (lf 6420241640352802766872))) (node (node (node (lf 4765048839) (lf 1080966172667084858) (lf 4765048839) (lf 4765048839)) (node (lf 7852154901) (lf 8707854105766852788298) (lf 7852154901) (lf 7852154901)) (lf 15906676933) (lf 878297595049787416)) (node (node (lf 87970662170764) (lf 7231790286609372577804) (lf 87970662170764) (lf 87970662170764)) (lf 8486466157489704943750) (lf 1974385) (lf 1008913531129298998)) (node (node (lf 12550627467) (lf 765693304271880212) (lf 12550627467) (lf 12550627467)) (lf 133605092925651) (lf 16980599003) (lf 7600761199080276983824)) (node (node (lf 8486322024707295297670) (lf 801734195918815274) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6241869853) (lf 3424565) (lf 8855274908481676066840))) (node (node (node (lf 84122371432581) (lf 9298239996915272777818) (lf 84122371432581) (lf 84122371432581)) (lf 135252212596886) (lf 15503777959) (lf 878301993364799516)) (node (node (lf 5704458261) (lf 8560054939110678544396) (lf 5704458261) (lf 5704458261)) (lf 614469) (lf 16443662515) (lf 119859854393416)) (node (node (lf 14832345237) (lf 1044916484390191124) (lf 14832345237) (lf 14832345237)) (lf 14295916693) (lf 16980549869) (lf 8043564121643404345360)) (node (node (lf 8633913991695816810658) (lf 909834881834975280) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 121510733455517) (lf 3391835) (lf 9297942725255005323292))) (node (node (node (lf 1946296333) (lf 7748299118475156291592) (lf 1946296333) (lf 1946296333)) (lf 2072763) (lf 16846250187) (lf 927836092177694764)) (node (node (lf 3691192343) (lf 1044912086343680012) (lf 3691192343) (lf 3691192343)) (lf 6241689613) (lf 9298276040563618513108) (lf 1008922877850550356)) (node (node (lf 2214830105) (lf 9003056024455457079316) (lf 2214830105) (lf 2214830105)) (lf 16711868629) (lf 8658067577) (lf 8265069165716397735952)) (node (node (lf 15906218155) (lf 9003056040948131495986) (lf 15906218155) (lf 15906218155)) (lf 1827023) (lf 3375485) (lf 1080958476085690412))))) (node (node (node (node (node (lf 1204357) (lf 8265105209906579554348) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 1062958370958917688) (lf 15906218125) (lf 15906218125)) (lf 1153045214564941984) (lf 3539325)) (node (node (lf 95117487743109) (lf 9002749773083725561864) (lf 95117487743109) (lf 95117487743109)) (lf 2072749) (lf 68727060930605) (lf 1008913530458210348)) (node (node (lf 14429659287) (lf 7748515293456293724172) (lf 14429659287) (lf 14429659287)) (lf 131405532717255) (lf 1135043461982748884) (lf 1008923977362178134)) (node (node (lf 6509830161) (lf 7231889378995314442276) (lf 6509830161) (lf 6509830161)) (lf 15101239449) (lf 17249050873) (lf 8265123208911926280208))) (node (node (node (lf 10000343173) (lf 9298113871936450363438) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 9002956971651933814852) (lf 3959873587) (lf 3959873587)) (lf 8929278100447367282850) (lf 963877532305375248)) (node (node (lf 13892968591) (lf 8560172030501967134728) (lf 13892968591) (lf 13892968591)) (lf 5704818693) (lf 7584210991) (lf 1008913530592428078)) (node (node (lf 10805780617) (lf 9003001976861882023948) (lf 10805780617) (lf 10805780617)) (lf 794697) (lf 13872528070710259417144) (lf 6420151563962208682000)) (node (node (lf 1351717) (lf 8707745998485074772004) (lf 1351717) (lf 1351717)) (lf 9224371956933029675162) (lf 3391773) (lf 8855211858086892765208))) (node (node (node (lf 11208351879) (lf 1117015860944044104) (lf 11208351879) (lf 11208351879)) (node (lf 1387139474911428628) (lf 9003074072938827055186) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 9003074085041038983332) (lf 954870333587488792)) (node (node (lf 10403094675) (lf 738667307924226060) (lf 10403094675) (lf 10403094675)) (lf 4899528713) (lf 132507192107241) (lf 927848738104918074)) (node (node (lf 10477894764999764770828) (lf 945837291111579668) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 8929206034056095482002) (lf 16846119099) (lf 9297861653864642740240)) (node (node (lf 11141415048) (lf 1098971775351849002) (lf 11141415048) (lf 11141415048)) (lf 8389402717) (lf 3359035) (lf 8855392002071987912728))) (node (node (node (lf 5033517067) (lf 630578718380752904) (lf 5033517067) (lf 5033517067)) (lf 8120639513) (lf 16175145189) (lf 963877533110681628)) (node (node (lf 86321931657349) (lf 909804095509233676) (lf 86321931657349) (lf 86321931657349)) (lf 7315480645) (lf 16309182643) (lf 136352529055816)) (node (node (lf 221207) (lf 8117450179329202356244) (lf 221207) (lf 221207)) (lf 14295802005) (lf 115457138689183988937637950) (lf 8264961079325340647440)) (node (node (lf 26941055131685) (lf 1098989367538040880) (lf 26941055131685) (lf 26941055131685)) (lf 1008927827197329564) (lf 3440993) (lf 8855446047466539712540)))) (node (node (node (node (lf 1204359) (lf 9150666019036560490540) (lf 1204359) (lf 1204359)) (node (lf 61026184060971) (lf 1099005860212703288) (lf 61026184060971) (lf 61026184060971)) (lf 1990885) (lf 3441023)) (node (node (lf 774704907479523466) (lf 8560054936911655288840) (lf 774704907479523466) (lf 774704907479523466)) (lf 516151) (lf 132507057873069) (lf 1135014320024813612)) (node (node (lf 14429642887) (lf 9002893890470824935436) (lf 14429642887) (lf 14429642887)) (lf 1071978770998018190) (lf 16712130791) (lf 1080983770423492698)) (node (node (lf 15100813469) (lf 9002776810074652622884) (lf 15100813469) (lf 15100813469)) (lf 123159665344664) (lf 17249018097) (lf 9150593946049359642640))) (node (node (node (lf 11074117765) (lf 9298167915131978907694) (lf 11074117765) (lf 11074117765)) (node (lf 1089971177395601554) (lf 9003056050843736145988) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7852564549) (lf 1116999919636250640)) (node (node (lf 26939175837705) (lf 8707754990291166740488) (lf 26939175837705) (lf 26939175837705)) (lf 1026937276495052932) (lf 16175194319) (lf 1135002774548742190)) (node (node (lf 6107144219) (lf 6272631656766815633428) (lf 6107144219) (lf 6107144219)) (lf 794641) (lf 1153058410315284712) (lf 7822104113566684741648)) (node (node (lf 1026915284114751620) (lf 9003001990056021557284) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53332555817045) (lf 3359007) (lf 7600842268271616311320))) (node (node (node (lf 13356032135) (lf 8855446074954330406990) (lf 13356032135) (lf 13356032135)) (lf 1499191) (lf 16577798375) (lf 1008913529116033048)) (node (node (lf 14161207443) (lf 7453223273088327909388) (lf 14161207443) (lf 14161207443)) (lf 57729259970569) (lf 140753663541484) (lf 1008913531397734458)) (node (node (lf 10478164982626875768844) (lf 7231925398996240449556) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 64327135158341) (lf 14020102025499227619436) (lf 7600833256674315042832)) (node (node (lf 15570616456) (lf 8117477213021594533930) (lf 15570616456) (lf 15570616456)) (lf 6241820701) (lf 3350935) (lf 9298239960631389061144))) (node (node (node (lf 13624254603) (lf 8559919828922833928200) (lf 13624254603) (lf 13624254603)) (lf 12550824107) (lf 7181262891) (lf 1116999920441557020)) (node (node (lf 702645114753925252) (lf 801717703244398604) (lf 702645114753925252) (lf 702645114753925252)) (lf 7315480589) (lf 8389599349) (lf 981897981551394894)) (node (node (lf 1319055) (lf 7748542319452104507412) (lf 1319055) (lf 1319055)) (lf 12618104422856248672278) (lf 2105567) (lf 8264979093723850162192)) (node (node (lf 59926403964965) (lf 1099008059235991600) (lf 59926403964965) (lf 59926403964965)) (lf 794719) (lf 3211625) (lf 8264925065921484406828)))) (node (node (node (node (lf 1335435) (lf 8855256906177794457646) (lf 1335435) (lf 1335435)) (node (lf 130853629149350) (lf 9002902928456405270596) (lf 130853629149350) (lf 130853629149350)) (lf 1990887) (lf 774708755769425936)) (node (node (lf 9731956875) (lf 990866690986606600) (lf 9731956875) (lf 9731956875)) (lf 1597507) (lf 1135039063399416036) (lf 878304193596047406)) (node (node (lf 84626873552489231146975240) (lf 9002902897670079692812) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 925775) (lf 16577880247) (lf 1080987068958376032)) (node (node (lf 15100813457) (lf 1098968476816900132) (lf 15100813457) (lf 15100813457)) (lf 136354475966616) (lf 2105569) (lf 9298275985030361579536))) (node (node (node (lf 13221798021) (lf 1080963973643829302) (lf 13221798021) (lf 13221798021)) (node (lf 7852204083) (lf 9003056051943247773766) (lf 7852204083) (lf 7852204083)) (lf 15638241477) (lf 774708756306296856)) (node (node (lf 79724190736521) (lf 6051198665889813790732) (lf 79724190736521) (lf 79724190736521)) (lf 963883583311200390) (lf 16040911055) (lf 927848737836482614)) (node (node (lf 14698127515) (lf 8560027921910960783380) (lf 14698127515) (lf 14698127515)) (lf 7583899665) (lf 8255135803) (lf 6420169578360718196752)) (node (node (lf 15503581351) (lf 9003001991155533185062) (lf 15503581351) (lf 15503581351)) (lf 6241869909) (lf 3244337) (lf 9150368770466037219352))) (node (node (node (lf 84122371432583) (lf 9150666041026793046100) (lf 84122371432583) (lf 84122371432583)) (lf 135801968418983) (lf 16040911015) (lf 878296495806578716)) (node (node (lf 7748434236364146507923) (lf 8707610877302113878028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 981897982089117834) (lf 16577896691) (lf 113262784528456)) (node (node (lf 14832378013) (lf 882786895388934164) (lf 14832378013) (lf 14832378013)) (lf 64327135043605) (lf 16980599021) (lf 6715398548333900709904)) (node (node (lf 102816082649227) (lf 1062947375842476080) (lf 102816082649227) (lf 102816082649227)) (lf 139103322218715) (lf 3408215) (lf 7822203199355556839452))) (node (node (node (lf 13624500363) (lf 6567707497755597504520) (lf 13624500363) (lf 13624500363)) (lf 1126002723126591642) (lf 15906726059) (lf 878304193461829676)) (node (node (lf 954848892909928580) (lf 882782497342423052) (lf 954848892909928580) (lf 954848892909928580)) (lf 761869) (lf 136905641320661) (lf 1135020368882270286)) (node (node (lf 1826971) (lf 8560280123490093989908) (lf 1826971) (lf 1826971)) (lf 14430036119) (lf 1958111) (lf 1080943082922901520)) (node (node (lf 59926672416781) (lf 9002902918560800620594) (lf 59926672416781) (lf 59926672416781)) (lf 1843423) (lf 3449251) (lf 8264979109117012951084)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080959575597318190) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688749) (lf 9002920942854914785348) (lf 62125695688749) (lf 62125695688749)) (lf 1925315) (lf 878301992559493136)) (node (node (lf 11745222795) (lf 891787497708126216) (lf 11745222795) (lf 11745222795)) (lf 1663171) (lf 1135037413930598572) (lf 954870335063883822)) (node (node (lf 10330428900450345582600) (lf 9002920912068589207564) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 5302198289) (lf 2039929) (lf 1135039060579942512)) (node (node (lf 1351843) (lf 8560090981101837107236) (lf 1351843) (lf 1351843)) (lf 138003542139083) (lf 3408153) (lf 6715389545532692463640))) (node (node (node (lf 9597689991) (lf 1008919572671742024) (lf 9597689991) (lf 9597689991)) (node (lf 3825508373) (lf 9003002010946742485066) (lf 3825508373) (lf 3825508373)) (lf 15906676901) (lf 878301993096364056)) (node (node (lf 87970662170760) (lf 7453151215494289850380) (lf 87970662170760) (lf 87970662170760)) (lf 4899528773) (lf 62129722695729) (lf 1080971125167358006)) (node (node (lf 14698111115) (lf 8707628896098669903892) (lf 14698111115) (lf 14698111115)) (lf 118211795902611) (lf 16846315739) (lf 7822122127965194256400)) (node (node (lf 11208532105) (lf 882798990016839722) (lf 11208532105) (lf 11208532105)) (lf 68725718605853) (lf 3359031) (lf 1080947480969412632))) (node (node (node (lf 9731907717) (lf 9298240000213807661152) (lf 9731907717) (lf 9731907717)) (lf 135252212498582) (lf 66528037642313) (lf 878304192388087836)) (node (node (lf 5704491029) (lf 8707628891700623392780) (lf 5704491029) (lf 5704491029)) (lf 761931) (lf 16577880275) (lf 123156241842248)) (node (node (lf 14832345229) (lf 1062930883168108564) (lf 14832345229) (lf 14832345229)) (lf 14832804037) (lf 16980549853) (lf 8264925050528321617936)) (node (node (lf 8633859947400709554314) (lf 945863679390810160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 139103322218709) (lf 3490139) (lf 1080949679992668188))) (node (node (node (lf 3020136461) (lf 9002677715489687502856) (lf 3020136461) (lf 3020136461)) (lf 12550774941) (lf 16846250155) (lf 927848737165393964)) (node (node (lf 5838675991) (lf 1062926485121597452) (lf 5838675991) (lf 5838675991)) (lf 7315431437) (lf 1135043461982863588) (lf 1080980471888609364)) (node (node (lf 2214830097) (lf 9003074038853966594068) (lf 2214830097) (lf 2214830097)) (lf 14430150809) (lf 8658067553) (lf 9150512881256066826256)) (node (node (lf 130303739125901) (lf 909834881834975288) (lf 130303739125901) (lf 130303739125901)) (lf 1843297) (lf 3391869) (lf 1135001672419442732))))))
set_option maxRecDepth 524288 in
private def p16157 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c962f5821a874b0a8414f83a49647029c10d430d861a2afc3054b21801e03ba58fc13b02f5165e2cb83f696070a542b5856d16052c762d585cc8c0f04b429a860702952c6e2d08168963300b40444b038366086c0bc825e8c17029c305418f831e2c0a58bc40915c52c560ba80be962712045384495892a133a588c09701792c3e20681de961b00a4585c43f14d12b962c58ae49613021454e4133826604d400f425584aa08ba583c5150af113862708578960b00cc534426d825a14d41364b038b260fda580c47703b917be1fd85ee95ff165426845d581ce038400f45b58b6a175257ec06303222bd457dc17902510e7629b82d30739151e2a383aa95f3124c2134af7810e020c00f4af580c62bce0c880ba95e3103c1174aef805a022a576c5a90b420462303c5530b5b16b43034aeb813a02fa574c10504bd2b9e0ef827695cb063c1f183f69573117415d4aa78a660e72548c09b04312a2e54d814a928b026c56f460f825a052a306c06f0121182e25d82188c132b8c2a984098bda1792020c18d052900fe01f804102f5000600084088c03064c14a45ff869e251206ac0d509ce08c21b7c50906dd10062c184008a4f0994293439b87e20e6a176c2ef05d917de0108ab88be3068455345e98b2a133a2f0c5931521177e0128a8a84a70a3c129439d87e20e722d5c5e90b55173e2f485de8b4717a42d145b58b9e16d2000c5e1000116f62fb85bc8bdb18042ff45dd8c0217722e4c6010b9116ee30085ba8b5f182c2d7459b8c16166a2edc60b0bb5171e30585c68b7f182c2df45b78be216da2b3c60d0acd16c630785668b5f18242b344098bda10220b4c5b102d1166e2d781688003166c000426b851a09aa136c28d04d90dc61f9837095c70fbc20042af85360aba07cc3f901f12b2e0cc82fa955b068c5654aa5833e2ab254bc19515492a5614f8a96950b06945424a93851a2a4a536c3f9152900c60188a6a937710dc536431187fa0c420edc1a303b5077e0d181de83bb068c0ee43a387f20e8a155c29b05550b5e14f82d685ab0a7c16a4407834a26ea185c3fd06150c261fe8308861f0ff418741bd834206f20f0c1a303c108ae0d2822a845f0694117434785420d1a15dc29d05750de61fd837884670694119422d834a08b2118c1a50461078e0d181e285730a7415c42b5853a0ad215bc29d056d0b6614f82d885b70a7c16d43ab87f20eaa1d3c3f9074d0e961fc83a487530fe41d443f787ee101a15ec29d05792afe0d18abe951f06945474a6f806229ba570c1190bce16862fb85a095bf12c410c45d98bd217622e1c5f70b85011e023817a95bb064405f4adb86c603ca56cc45b08a614ba511c48d0922109a15ec04f08ba0af22f5c0a3013e007a154c2990551178e082825c8baf04b40a445d186ae0d4c511436f8b060fcc1cd833b0bb6177430586010bc6175c200816506dd0f162c183c5159e06042f581490b5b17442d6439b826214dc19d839a95af064409442af80560aba56ac4ad0956109a569c10504b12b462f385f58bee17d2567c3ef03020f142004acd85ce0bfc48f49e992f228ac1a88a429297278c4a5835113d12b2e14f8481084d2b260b5817302512b1e22d84570af12b1614e845105712b0e48b8303123d2b0650b8303143d2afe240807703c12af62be84ef0aa106be0cf8443035d2aee10b8925897212d421342fb8b2e0a52175c2fb05d62424173892485d70bec17582e512192ae6167842b05512ade0cf825d03790bae17582fb923a246c17d8904956b0bdc17a82e314352ace01980ee9453136426e827685db0bb41748a289563067c1008aac955f110c27f4aad805e06ba555c2890a012aa621d855d09fd157e2af83610a012a9e21984530a752a9604d80bc954714ec2c3857895431224242880c84a30a3c128459d8b3a174a54fc29d0092029c15e4a9d87f6043c00f813302f52a6e2f285a78c02169a29dc53b0a72109a049c195013602fa047c08f000a024a54cc591052903060ca80c0861b0ff4053830c952f01bc16d4a958a7e0d041d34a938a6e04c413545458a8a12ac2bc4a9183320a52547c4e701aa08ba2fdc09b032a02ea2cec5fb0b392a362b0849c9517055405c808895131474088825c950f13242638578950b13942a382309507168c2f485f895030da40794a7f895e133a53ec16f02da086c2ba825e94f712c410d4527851e03f428582530a4e29e62df860b0be503e629e83a681e703e400380f294ef01b4044452d88da134e295852d0af11336266856d09a529d606380c502f50c3625d830c94e70ff425d831094e30ff418645ef820e05ea2ccc5990bdd0ab614d8445055929be14d8437055929b61b3829b055d29ae14d82ac94d3067c0d744a181960d7407b410f8216043c00f449d8942103424e4a67821a042400f4a658206040400f4a63899e10cc2684a618b8e182c2fe49bb819208ba283c05900be007a0eac1d504311406283840f0a0123664c088d903f226ea4c0c1f503e6079c46f48c7918e26540f88980932f26d44cb81f711a9297e26284c31419297652e8a0905fe27fa52ec2ef05d2280a0d4c1a1002610640de419b833606a252dc1a1082e08a40de4a5994a6295452bc845065e1dda52ac32706560c4c3be4a5386520cb418b883e94a315bc527c047009605ea526c02d01ed) (q (ReplayFast.packedGroup 6 0x261e4c3898a91a726340f488d2910307ac44048c583ee07ac462488790ea221a5bfc4ef16fd27ee0a08137051526ae399821d0f69207e026837705751dde3bb821d103d170e2d085c30bea094408c823d0a4925a611382508c9725a4325897c92f71314261897a815f02bc4fd479d8afa13bc29240af815e25742b68acb052a2eac0c98469135626c43f882670f3926c625d8a589357130c4d149a7936226ac16089a6973f05640474b9782a2022258fc02d173d283e24287fe92bb130c26289b0902301ac0a880908f3b1c94110879c8fdb00145cb47d38fda1d3225fc03b004102be2b68575088610e425f80af0a5e0a544078193031a1e9c3e9826701b2283c4ae84ef15b62c7c40840af898602ba5d2c27d046112fe05784bf13f715b45658bab116b2024203c32f0ea50556144808e815f10e4221856d0aea05542978a0d015e203c13386010f4d02be2b68bab0872110c52585750ada14bc506840f174624a414a860102da101c12f81bf175222cc05782670e49101e11b824313f6101c4bd41ad94ea03ba0aac56d098a2eac22184390aea15b4297880f0ea606b401481550c021e9c13380b311fd06b63a98439088615d42b6852f101e06b40aa8ba70a4222d20aac56d052a18040aa87a7173e2e943e940bb82f202ea50ac2c9059e28525d5c19505292ea63aa87f10f5206cc3fa8261174f228405788fe974b099c06c895e974715b414a8ba182aa023a3f6c2210fd91fc63aa82210fe12e7e0ac80ef002a0222576c0d902fa2bb25cec15f011d22d649680af11692e6e0228ac4973301b40464b97801a01925caca3114820ba44964b93808a0ae20c5c18b01752c9e00681de93db084c0ee417f966205fa200c57d08010956025825483f307e44f649e583022792451c57f164d0e76098839c8bef165414a410d821a228a14cc2990bed2e460b58175017928de004800b15a9284e53a80f6889b1134227857884a3142c12849fd838e10e40e749f780da01a410c4977826e0e9a1a2c419082211b20b0c17302da0582007c00f02160d124b6c4550571254e024817a914f0c9c19583290f19228e0dc825e8c970d541ab8976858f0b1c451864b058a229a451c8a3058f0b3416348a38c96228a165c2bf059628da456c8ad047608e44b648ad92a209144fb42d185a227f4122895285a308ec11c897c858f0b441638a128c970b2c15f88ac87fb0ff404e817a8c93192432584268497089c12544b38966109a1d0c07507420b6a5c7c06d03c12c7e2b685730ac50fe61fc8b1e971b16443004afd83122bf4031808501022e2e5328128971306040a44b8784de097258cc159163100c62228030970b00b40ac80ee97071074207849e970301b40ef4af182b2293242ec0c915e22c123f5c85d0fd52dfe278885890bb21741da885e96fb11dc0f04b7b800a07825bcc47709312dde064823096eb00a45344b6f84022dba1afc43d00610aae21e835f05552dce0068ab6855b00dc1564b71865a1f0a5b7c443154905c62b7817105292db601981ae8b9314dc2e48a9296d711dc24e827d03c12da60648ab296cf080c5b2c43f16092d8e23a82d4856f011415b4b618afe15525afc207011d2b461e3852515732b4457148838342067c0e44877809e2ae2200c3ef078613b42008ad10a4921d643b823b047a21d243bc877048a220a5aec53d07452d6e23b81fd093d2d6623b849a96af11d416c4b5587ca04dc1f64b53826e0eaa5a8c3970a220e3a428c51d10a12d3e01680f7169b0054048459d802a0232230c007002a022a224c561093d0156224846080430084154859d00a92cfe0ee8b3f03b52d2e013812500c92d2607f82ff168f2a0c08c4b458876156c27e4b43883a13fa41fc22d0456105c00781bc8b37166c52a883f06321dd25a0c45d009e06f259fc415001a06f259ec00d01152cee28f83969673011415d4b378b8a168c08c4b3588ea125a4ddc437166500d601a89ba888310fc1028aa486cb01b40ed42af88820d941574b33805629aa4c4c28d0a6a16ba2dac5b50335261e4c382c113110d1620b82b906892cc60d181a1042d0d161a2837889cb165430044e189ca13820eac5350aa505fe00f85eb03a9052e03e817f0295164e2c9819707ed10262bf84089627025c04c801e80bb017402b801e954304b429a826a8b2f06642cb4a8b832a2a62136c1d304d927961e5814a8b9317242b349e193ca0b0c4f0485390a62a844044993830204bc1da88eb95162b8a0fcc8eb03f207dc4c948eb91d607d44684a5b94b6238c0fa88ca94b707e40fb8990947b23fc0f989a293db26c44f681f31251214e550848b10bd2146088837885ff142429240d385d60bb450d82ff1479033e06980cf02f51f961e383c907621f92421c56d05291dfe421878f062a1dfa421c32f063221423b9c77310a6212c192884290a70c7c19b88528ee71e4c3bf831d0ef1095652d82548b53077c2598b128b4b11dc0ef459b862a0cbc1938772822f038c075801e815b009404440ab825a0a340bf80ad028e02ac05781690b42045a056c5a90b4a16842cd80ad022d2c8e25d8b22965f014c08e4b2d88fe0782595c0d902fa0522576caed029d2c7606c82270a6a04b41358b1d02912a162b88a8504b92ca601f806493ab089c4ea4a93844e2a4a593c3c3030a102657184090aa1) (ReplayFast.packedGroup 6 0x1d5440584af06462012165c2cb0ea21e942b68295031a1f440b687ef101212bc40083f50306099c06c86850fe603f428584068d0b1fbc40484af10020fd405786850d0e2b5425684ab0aea043412e84e704521fdc05580ff11fe201a203c0ab0fee09f440687730afa1ffa165c7ef080e12bc16543d187a2237a4cfc57d133d26b6083838c933f060449a47ef829e1fba4c0c3cb023125fe01680ee92ef11c424c496981b20f2408c49378342069412d45a188f62e0208cc17d15c6179c2f285a10b4e2a7c08c49358796159627785648bbb14d42fe85508acf17742b348ff8572214247dc47109351fbe18e84b795961fba259c4b70965200e114825c8ff318041cb431d863a12c43fc84b10976200c18d87fc8ff32b2c404468d80160064048419983322a62345c34112ed0fde1ef83f6863b2b2c18e44e7834a0a842738426863b12ec345868d063a2002346c3330d1712ec34541b3960606cc53e468b8ff60c843fc46378c6e18e4213467f8d161a34213467d8cfa19fc213474f8d0a1a1c2134619830a036c5708ace8c2f186430b842685970ffc3a740af85961394057474f865e1d3a47ac07103bd237e2a888db8b5a052246bc4f312fd231658b81d486570d641d542cb829e0caa162c2cb145e0b1450b48b58afa0f1c0c285658812159456848a383ce22422dbc57d09da16da3e1c1dd0f0326044624401830a1004276856511450cae05784670656133424887c30bc212bc3bf84af0e9e15b402088b50f0215f427785550e5a0c5439847818f020c543c848b58e86221e18a873c8e9f1d3c18a87508fff2d1c292455580fe03642aa47c388ce1f0a195c32b043a02bc25784b10bc21ffa3d1c0d90f451ffe197831910411f0e266843b11351e9e40a822710351e8e2be84ef0aab122c1e9811f0b5a15523d0c56d00810cae0578467095e02cc266843b11361e9c19587a106321e8a3d0c0af08ce1334248843b17461e823d3c31910091e86133890109de1ffa392c3ab06b20fb2057c56d0c02053c05787250f4e1ccc4d584bb0f860c7c3df47258ada2eac3928223043e15b430080af0e561c9c25d831d0e591c962b68bab0ada180405787a1066e1c923f0c0d901ba1f822a7c4a304f60a243b787910a6a2624277854e8b930a3c2e448758ed6203a3c6c78d10111fc64c781e911a91d3654d8ae285a30b443a687f1136505360a688868a4f1da43b880fd12d102be43a814f0a4e044c057843f086610ec2b6889b116a235c0e881c9052a2ca40b689ed1062232a46bc40f015e10cc21f814f022615b42ba810d03a20a54032816d000e09745d2849c9197235c46581e711b5235e0f981e913091e363c6821d105922b63a2821d0fb51fc611e8245133d1dce277880c8a4f02bc219843b029e149c44d87f109761dca44dc56d0aea14ba3f8c7f10ec3087c11187608a4f02bc219843f029e149c43ac0af151a165a3e9c21f04461d5a293c52713621f4a293c8750a4e06c40e44875839206cc3f7c7ef06661f4e3e9875b843e088c3ad47ef90ea088c11087ee90eb1d7c10f87508e9713c44f445278a4e1d2c11183330ecd1d2e19b874a856303fc158460f81fa09421b8c1810c1d0ac6158850906e11d3616889368e9322b449a452788be149a2dbc3cd0aa916ce58d8118844b297447f88f705ce23ea0b1c41308222e2a057c0af029f15b45d5411d8b0604745418524815f02bc5d1840d0ada089425d816303ea26040f981dd03be180413d826f000a005447a80ef029d058e0b1875315960b363fe8335101108965658a58841b044412f419b833616cc2db822482c7083421a89ad02c508360b181f303ea131449441638986226c2b68601059a070c565840d041a058c25d87d301660ccc3a8420d91ae058c5b984bb11be1f4c10683370e910b3644d843710ea21c448682cd016a1d3244dc4c3098a24a443ac32901661d32293c5810a4d0c964948871059224520b2c8b3145a0b0c51a416382c61fe4192874c82c70cdc18e874e829f08e4461414d834e21d443f82391135047e0a68163029d046e08f816502352a7e0b38148935b07d44c081f3135a09bc496823b11e926b6207840d03ea26040f981e1125a005411d823111e9153e2fe854e857b0af454f82148e6b0ae40518214815f15b42ba80af0e6a0a545d5860102da2e844d688c5175a27b40e4825f08d220c24f6c40d081615d4021821313da2e1c0de4ba18ada0a540b6860117562b2c2ba8443087206fc297825f135a20c45d0840d16e71fb452c84bb03bd20c639482230f751e4e0f58984827304e42834735815e1034205856d0aea26b414a8bab02da064c4fe87350872231410989ed03be09bc006825d03791cd64fe856d0aea0744221852f16e62e8439a87bb036626ac133876b906208743c947358446087c39481b30ec2099c39347298e6a099c13187288e6b1dac130873496e710342058575042627b41378b7303bd2e865d088ff03d227125d7c90103ee28425d6ca5b13452e860fb81eb11b526b62b6829517562e8241cc73701b21c9a3ddc83904ce098c3dd4839907209843e648d3941a22841678a02918b231446948c9916e08f4464499d847a24ba49ac9ad126a08f44ce4ba9906608743ca4b9780d62e5a5d3c02b00c92ca63f68025172e1fb42bb80250bbe2ca24c6c48b1099))) (q (q (ReplayFast.packedGroup 6 0x233a2e6ca4506a225f22a9c5cd0aa6252a05dc0bb04bd025604a85b28c27231c0f788d88bff219c16788f68bdb21ac160886e833b299456b406792ae25841a7895a807b00f41ab8351141500f650283531401000601e819d00ce00022f3c5e710f221f41a7887e8bcf179c1ab83511161179e4558353114917364a5835306ae277a2e4c007169917162e28899112a0b0444945c593c20b2416789da8b7b0e5c1c6810706f116e62d886df065a1b8a2d8c32706521c522bbc31510810b2e3c082ca8ae726b409440178012005c048456394a621122aac973069e259a1dac12f076a2e222a9c5ff128d0f6e161891286030e5c19f839485fb236c2a942ed86820fb2135c5bd04950946128816704d50bae1ed856281a70bac06982ed06020bf450e454f862a188a273c3b70a6d016e2f9879c809707440e4805b0379011e2bb804b008e06f225bc02500c912b627784f10f0912ae53c879c823f16ac08f449380062cf218ec31d062a0c9c36b446788ce124c266413d8796231208cc17d023104e609e813888f712145244479898a130c459440789ba08ba200c09d0615012e0258168878b099c4cf43c388aa0ad205dc16d01750efe37a83130dcd0e3e32183130c890dc60b68750863b1bc418986e082d315cc2bb856d02d10a3e23c82d884db1374557406b80d601a40bd424d80920ae2124c8a31109091e23d81de845301cc0bd4169958e06f2020c56d0c0201020a4c16b1629051e255849e82330364095410d87c2164a020c14f008103e61ef8592815705b4343404181560104165821d0c2e010416580ab043a087c07c873281b70f2c13680db0b9a07dc2d5837081f312bc18a872c815717b402080ab15961eca055c7270596088c3da84af06461eba020cacb0bda010425b80ab10e9036e1368a6103a902ae257877e80f703640be857d09de1e92020cacb029e010403d85ed01560a24165821d0e86099c06c827d0c321dbc0e982cb015e24f458f8b05119502ae05584af00820a24165807b043a036c44340ab80820b2c03d821d096e17b42b68bab0f1a160c144874502fa15b42ba826701b204641d683b5071e1e2414a816b02da09f407c80d504b90106055807b0082053c086412b8a660efc0978148821b0b2c10e84af0efa0fd4057862b0c522b543c8857d0596128c13384ef021a1d9c285812b0a9e09ec0fa876f044e26242dc8248825713bc2be85550e8504362b68147025502ae02087a1096e217c277857d059615543f34041815601ec25b856d008212ac25784ad17560b2c057856d021a04ae14a818d051504362c1818507de087414884a304f6184c3a386150e7a109c133824d012a051c39f87390a1603f418e85e70b6205a4571853302560eb45368740808315b45d582cb043a15b40208744815701ec0a782cb043a12dc05582670596087405783c30219051e2b6857504520a540b6825c821b160c0c280d9126a04643c286310c660eb41da8ad50d0a1e2a055c583030a1e54133893480f701ec14485ed05960a3c3ec817d04ce0364055881501fa09f440d87a7025a09442e285c10b5616ec0a381f3048d02ae2f6828f096e20b4257807b015e12b4255856d0aea02ac5d5875e815720841fa82890fb20364133810d052a05b413e825d1036139c05580ff11fe20a2147c07b051217b406d84b70fb612bc3ea856d17560a241918736823b24bc0f5893881b7099c203407b8ada2eac13384b70bda02bc2b984a301b619e403d828f095e047435286a7105e1f64410881515aa15f413d83f50a160f1440d85c910550476257811d0cf61d8a08ec583030a15cc08e861d0c361cdc3ab8ad5063a09ec1e285cb0eb22a4c3ae411d880203f4285818509de02d408e4401895e0c8c409428f905a1f6c419881707de06142c1827b051e142c40e8535063a16c203dc2cb00f6100233ec3cb0e9a279203dc67d0ebe20bc03d87a28cfb19f44cf87628cfb12bc4cf867b8646208a33cc56d0cf619e402080af0ada15d432d865915aa0a540b68803051519ee2008145059602bc2b68575052a24dc0b6828b04ba09bc1148a3715aa29a400c808911951006416899f1065036e2f6856d01b619ec14a818d0fba10043ec467b80821f5a33cc0410fb5036e2f681450cf2036c079850109e2258233cc17d104a209c2c189348787160c1e144b78ada17b45d584b68c3311ec0ee461795961cc22f6cacb096212ec0a78a588b8707d40f988c28b5b00bc53b452794b628f226dc1f503ce24fa1e1c61902ce0f0a1e2c3dd0d150f0e06d83c4871f1da413280d90f4a1da407e84ef0f2a0a2413e87450a4e036459b431d81fa142c2e142cd82de0a52126c1850afe0f0c57185e50bda179c2de80dd09e62d840fa824c85970b2c5c682cb059a0c74057846b095a12bc255819911360e3c27b86790e9d0e3e54c818d02da05ac44d819915160e3c26d85ad0e9d136e2ba84f509b60a2c1bc8a29164e0ae22d6c617066a16b233cc67d063616b633d8679084d0b361668a8b05950b363f782cb0ea6066416645678342067c0e34343868613a2165c2cb0ada180229bc3f5073a14dc2b34149829216b455e42cb95960b2a3d2c0fd0a161ffa3b9c3db14d90b2e2b68bab05951d562bf80d913011d460bc80be8d0f05e405e468593f629b2203c58312d10b2e3f782cb101e) (ReplayFast.packedGroup 6 0x162a2d9c019083e167e3e082088a9f129425386f10fe21a9a110c22100a218f45c686ac8a871bac1f0866287eb1b641f0866087a30144350438f8da60504388417782ee15e2182c51304b50b46028869e82cf1b0c428870a82370a7c150854280f70a7414f87dc80a3153c414882d032a2a64005801d05a203bc211807b04f208c43f8841105360a7415084ff00a21bd433787210da6194c146812d02fa03640d986c1044e2c7413080fd12a20eb41b583f50846104427f829f09c625c418285b280a3002c00e82d101de01ec13c8051023606cc325411b89c6108c20884ff04f20a74150811b0daa1b24320857d01be099c0be8b4910062144365411b8846007413c82310366046c4038654823704b40be80d912aa089c35c86c30a6a15f41e8405185a21fc41c78423082213fc005801d05a203bc14d82a106d60eb403d827904ce059c2fd80510366192c06c8803023604b42cf85a71655192e32f82fd8ce2016c32e41678016007416880ef05360a841b583ad00f609e43f880790c9607ec548857502ce198c18b866c82cf099c14e82a102fa036457680fb02ce03fc1bc86cb0e161c2429a857d090a0bf2168c07b0136180457a856d03f62a4203dc07b00c620aa03dc195153206cc3f8800b003a03bc211841109fe08bc53481950bee2b2c4178841068a01ec168845f0cc101ee168845f00f6098c35a48418dea0c8438c483384de2052417c71f0e2e1c7432883c50cd901ee14d829d0e2a1d2416882c10d6a1b9c374807b0c8520b6114854e90571a342fd43d787ae1ffa414c54f0032107c142827b03c2209e0a78a90904b02343cac29f0f29208e0c685f6904310440058a690846007400c841f02be09ec0f082310b1619d440a8638903709e4118881490330a143374815832604143e4825c90270414542454f9596153c3f887f6901f19340a08640901b0a7c15086c502821b72405c5610c611af635e88510e0d161616986ea8a9f153c565862a8a9f1fc42a745818b021c642c2871c8b0316042c18716900f016c31f4805831a2a62401c6b30c821b4c03d86d490031974428866689370a1c24d47ff853e0a845ae47f7865e0c6437847f382b20daa1e8c0df09e60f421ecc3d9026d1fc625d829d053e029c18847ef8026002c3f3c4e500c91f7625783088fb715c42de4137826e0e923ecc3cd076e1c4a3ebc29b053e034a37cc6b910a21be23eac4e314911f46289825d02da2a6215bc87716460ada03fc12d079201fc15a47c184f2078a3d1c7c10c61116622c851116711c5638a87a2886311c42398578804710c401147c98ad60a5227cc7e101be1e6a27ac40d16850aa627a84f9084d008e01182a88f8f05bc10c45b5898a1f1a154c5b505511f1e2618a2c8f8b098440c41fd83fa16923e0c09d012e0b62268c4cd0082127c2c484d08f5f27dc04847a78136086a3d2c065005207220ffc47703fe2e3a3d1c1a7135111f60c9868a80e328440388900873f11f41cf82da856712bc159830e87f70fec583470182e21c023d0c7a10f960c5c3e047a1862a2dc20ccc1990f8a1e84197872e83331e8c0cc87c88f472b2c59d47a1832a0bec2fb87c5065a1f1a114c58d175507c62ca8baa80e307c44e3406783b601c4114403d807a019a17cc2f9125a0bcc48747958536171c31845cb85c60bd44d242f985ea0be4518442f88ea0b6a216c4210826127a11cc41b082611b20d3c1a70e2a27d411c896a885710b4215842f1495171e20f8411092d16fe20a840d08d9094621e8b3480b7098c113850b0a6a094402d44098b2a132a128c5bf0b8e0942135c2271542037c13585ca87730f2c0c0840887370ee41cd44fb82da0a5227bc4fb09ee109a3c6cad509a10ad60c088ea827f114415a413b827e04ea3abc0250ead1e26272846c8a8f151c187478588a22ce23bfc43509f904ee09d801e86170c2418585750a8f05e41bc45438a7a0eaa0a0c1410a8d14fe29f8543084d1df604e830e8edf01d416d4767889e1454213475f805e0222224c47508911d7620a849a8eaf01bc00f475380d201bc5384751813a11160ca80bc806f00dc2228a6888bb123c57c404f809e11723a6c5110a5d1d160578a628e831fc40f981e711c11676003859c8e73293c0de47158e2a091411d894e8e6f27244e582c911151cce491891105920b044368ba71211117622e82b8867f0a8419f85ea8e5b09d45964715926608f44cd470189c208b2271c4e30e0613c439044e389e613bc38044df89c6137c2bc44d98a2a15e4271837889af081c5ce42e5923e249c172890e849b2b14228824d009e29ea076c4d909ae15e2072c0e501da17aa36fc43308d9143e287850d084d192e0fd894485f7065c17d418383062cba2e8c99d1305113622c857887871134236413590ee086c25d83c281cf039c07085eb02f604d42ea45cd8b9a1744325468b820a04a2343c4a70b5d17362e68a2e8d0b105c12646138816105424c40498576012453842d588fa0b52307c47309310ebe2fb816f14f50956066825486df0ebc1b7458b8f02184a1fbc58b07ed1476132860e801f1454007420d8a3a0832318c63105e60be417089048cf70b844ff4613918e184c46c81ed11d919e6384870f06761bfa318c63105c60bd450e4631921a0b7448e46298866126a30bc329064e0c4c427461585ba)) (q (ReplayFast.packedGroup 6 0xa4637b83130dd107561e983cf0e05052e148829f05420c640ea857102960e8a18cc29f054215a420183a283ab0a4418f83a502970bec0a284230822022403f84fd02ce006414d800b053a0a7c045879500f6052c31286330c4613b456182f51581052e03f879500f60eb4096808900fe059c14d829f0c62120c0a585ab0c0a0c64381857d03a90c6614f829b0c62120c2db83190ded0c7e14e82a102e60de4044860107250a4603f8089053a0a84148411b811201fc0a283ed0fad01fe03f811b02d60f5c044829d05421f242de42c58546198203fc07f058a165a17fc16701120a7415082fe858b01fc572829b053e03e4405407f82ce0b1438683350b0601fc1448668862f014435142c5858a059c044858307620c5c0b3808908460074208829b00160a8414483e70a0603dc3a54317850e1a0403f82890cc90b1616280890dfa0edc13484230822006420f8419053e01440f186a700f61bc4169828705121d3c1f381d3139d0bfe284850b0df10b16162816701120a7414f82a1062e0bfc18f86ff0e2e1c3c1b7830b0e110c7e19683310c550c5e18b8332858b0b1417f82890b020ccc252831f0e1a19a403f8335850e1a0a199c3150e2d0c8e14e82a10a12142c35d431f862a0a340b380890d7a139c37e42ff8de20cb437942c581120a7415080ff0aea16f2148c7db053e0a841d58b550745065e1ab891902b625ba078c38301e1059e0b3807b077d059e38e829d053e059c20083170de9059e38e83310c5d02260b3808881fb163430040958d6a014c30f4089853a025414f82a10616022418e40f9850e1a3204ac395011303f4044837b0db6025407c807b0c4e0c7c376409581fa02241c3837b0db60d141fb80130536002c14e8197012903f607e8167870e0a440b3862b070e1c1438b83370dc10a46193816703070cbc31041678452022207fc29d053e192a07ec0fd0512022207ec08901fa007414d800b053e0a84077836b050e1a342ae863081fb0db404483df0729025603282c68113108c20884ff01fe1c84162865501fa099c044868f00a21ac414881830e160fcc191816705fe1c6c1f083d50ce21c4c06c8565025e025437b416781fe0b140c181668647007414d800b05420dac14280ee83070dec0c1431b925e24ec11d894085ff06140be871b07c219c2044c1e50032107c02881df0822002c53480ff0e420b1432a826705fe16542fb8bab031a02240f6c8cb03d90bfe0f28019083e01440ef86b108221c7c24c821f137226440f789d8858b03fc1c381838e36043637487c106661c7a07fc2ff01fe0dfc1c3810d0846104427f818309de0c6c162832306720cd43f886e4858b0a6c14e82c50c410c6e14e829f08020c720c1c2ff01fe0dfc1c3810d03061b9a158c29d053e10020c1c29d053e0cd418d862f08021bd2095c423003a206a086c2910e321c1c35e86e10afa13bc1f98183021a17cc291845f0255060e2a7812b89ca1c5a086c29f054216bc4c485330c8103fe17f82910256108c208841f08320e3c07f8653076615f43ce85f3021a193c1bd864907e6060c2d789890b65060e25384a90ca201ec322410d87661e742f9857d05220a7414f83ef133e18d41ee864d0a6616bc25184a90d8103fe095838f0846104427f83b5103203fc0c282850afa007414d800b054203bc365836b0f3a0eb455c40ff82560bfc1da88190afa0e3c1058423082213fc1a4801d0536002c15083b901de1b2c335836b0f3a0dec1ea83f50bf217cc36986670bb2168c34380ff0aca0ac408681830e790ee6142812a876b108c20884ff001600740a280ef02560e3c3aa80d912c22b2c2778718871f0a7c15083b90ca62b2c14287190cde15fc0c283cb01b22b8c2f285a7076a175c1c743b989de099c565864f050a18d41dc85350b6714cc36742ff8c720bfc028863d04ce1ab217fc5b30c7204ac028863d09de15f414e829f0d3218fc353837b0d4203fc17f85f90bb2168c15881830d36100430e463f80a218f41e282850cb518e6211841109fe0a6c14e85b309de014434c82c58f120b122d9c0510d59159614e829f00f6100432f87948767108c208841f08320a7415085090a161924428863e82571fdc211841109fe007420f829b0832002c15083b301de0dac2b286390cfe195c1e2817d01b21d3c09583d50d051596208800b076629a400c841f00a2077c208800b093e02442c541ed937226440f688e2876710440c683dd0fee108c27f87f30032107c02881df0822002c534842308322b2c14a857b0b2a12642c585b30c7219fc34181850766099c2b247f385360a840af87f28fef1adc211841109fe03a43c4841f05360a841b5849f10021fda3c4c41108321e22400c113049e20823fbc411001629a4028841900951fc603d86d68f830c6c03d86f68e23018c56b43dd87ba04da382c07b0fed1af614e82a10a12142c35e46d387e60fc4382410d80f6043433183130cc11b3e14f82a1101d1ade208841f05360a7c24f868d0c610ffe14e82a10d6e2144376416787fe0e5207ec29d054203fc07e81668d0f19bc32d86690cda1b2c14885330d0d1b2e14e82a10a12142c40046bb8e0a214435d46c18612191234fc29d053e0c8420086d68cbf006400583e10115192e04e83108c831c340a086ce8b67108c2088019083e10642d9874f03be) (ReplayFast.packedGroup 6 0xa6c005829d0cba03bc06c8879057e21ea03fc51304bd01f613e827b04f21ada03dca8b0003000414f82a100fa01ec03f839902821b1c189880c80ff01fc03e84230822022406984fd01fe04bc045807b02ce0a7c15083eb018603c417a80f7147604b448f40f7853e0a841a7819681e30a6c14f8a1f09da0a42061c0d3011201fc03e8423082213f407f812f01160fac03d816705360b74170811f09da030a045c0190536002c14f8ab50256164c0c782dd01162422069c07d00f60c74069807f0112108c14d829f054203c407b82f501f218c448c8b45069e247a07cc0f700fe0a8c069800102361b1207bcae505360a7c07b80f90c6103de14f829b01e20a8450c8ae501a601fc0448423003a002c5a28a1f06a603dc4b140f195ca0f5c069807d00f601fc00080890846007414d800b053a0a7c15082dd05c6043408d86311206241c5a28303121e1bbc1a9833b117a03c437640d381a601f400c829b00160a7c55a812f15ca164c045891b05ba2422097c07d00f60c72096c35102b625c2095c29b053e0a8450d8a39069e28fa08fc71305a61bda08dc3e30032002c1408090821b1b3416986c681a701fc0008089075a0edc1e780ff0ffe1b34141866880fb0004044829f0542034c368814100fa1c5c0868679053a0a7c150830b062a1bca086c16700fe034c00086d105420a7c0a0870f076e01f42788089053604345108a19144e0f942ad82e1144904360b3807f09e2022421184110a060a7c15082dd147501f603e82a1053e000406986d1028201fc0b380890846104414d810d0cf22b9427e871f0b8e13b452382f3144d0436069811b021a1bca08dc0d3023501f6069807d0de6046e18986e480fb034c150829f00021b440a08089056219b400c829b00160a7c150808b0c5a01f40868679120e0b7448c410d853a0a7c150830a81ff07541e6811f0ce1034e0698411083e043407f8497053601fc150855301120074005828901ed043604484230822140a07fc07f02ce13c414d829f13ce27bc17389e281a7000414f82a1021a046c069814101fd034e0868acb0112104420f829b053e0a2407c83e70936034a08dc21f00a209f434b410d9596059c03f80890846104414f82a109fa171c08681410fb20f9408d832d0e35046e276847a821b108c208808909fa059c03f800105360a7c36a84ed090a290416e8a3081ff0a1c33b407f811201fc381800104fa1b2203fc08900021b2403f827b0cc901fe07f808900021b240b3857d084610442a484fd00fe0a8414f81410df60eec00c800b028a0fac096813d0116164c2e387d481ff022400086c90a920a8414f814107ca108c20880890a9213f4150829f00021b240a086fb0776138c09b407f85420a7c0a086fb0776152414d848309161a0407f86fd07ca034c03f8079025e0ad207fc4850dfe120c2a482a1053e050400c829b001618c407f814507d6164c04540ff89161a0403fc27f0cc900060b38089051a046c086857d0002199417f813107b21bec1dd807f090a1bfc03d86eb0a6e12a4168407f821a0004044811b0cca04c41ec86fb07760fc417f81670afa14d4211841100fe13f414680190016138c09b854d00b6180c30285fd0d7217d42e785af0a4a0e7425182670a86191c03d80ff02562092098c0010112046c0868423082201fc27e84e30dfa0f1c332829b026e052c09880c3818628c2098c29b053e120c0af813082970a7c16e814b02be2b320a5c29f0186290209bc411083e0a6c14f8a3f14560ba417382e51492081c24f4131972a2b3450f82ef121d030e208841f026d00060b3807f0236043409882fd04d200742118233079a13b4208808909fa004c00c841f052e0a6c20c829d053e0a8402881e3037a052c51f8a43145628cc4fc89d1136e135406182a5054e112c23780008297104420f829b053e057c3188137850a127a098c13702620a741508851021a0f340b384ed0afa14d408d84230822022403f84fd051a066c1ec866707e6052c2d784a305360a7414f83090cc60b14560419b853a0a844288089071904de098829d054221440b3811b0112007414f86cb07b22d4c40983908263093c08683cd02ce13b42be853508461044044807f09fa0a6c14f81370a120c8c098819b143e0b4c1ff807b05c2171c518419b85ba2a9c2ed85fd05e6153209bc29d05422144369810d079a059c276857d0a6a108c208808900fe13f4134828d083e0a6c14f8137147e28ac17482e7054a0a9c1728a490a9a07fc24f8497040a17f44e881e5097a27ac4d785af041e066a09bc29d05422144086816708461044044807f09fa0fac09b815f0f2904de36983cd0afa14d4146807b026e1bbc0a585af09520c5a0a5c4ed0afa177209bc3cd09da15f414681370dda14dc25483d0826f0f3429a829b053e0a8419d839b144e28ec2ed82e70bfa153208fc3ad026e1f62086c07f021a2b2c38d410d80fe043208dc3190a6a01fc0a2808902960fac0ea8423082213f40b380190016047c37d811b025a04f417d808a827b0a7c3ca891b00f61612096c07900fa1e542c9862482370c640b3857d025a022437e8181027a19f424180790235047e2be829b053e0a842768a3f148628ac2a882e906a2047c3024319828a108c208808900fe13f400e829b00160a7c38180f709c6037c4b882dd12d5)))) (q (q (q (ReplayFast.packedGroup 6 0xae623c811512f50ad647d8216856715d42b680af008211c44bb80010a5d0ac63bd822310990aa620581bc854f10cc5ac42a58fda049e091812702f502b63f680ac85471d7423642a183ca127214fc003005a1a2c0de40df8192007a06ec29f01ba037c391429f8e5e036439f429d83460e8a12fc07f04be113c236428186fa0de42b585710aea133c14041d5819a05ea0c4c01503a904ce47282e313b9042608480d6820f05bc57d40bb9756071c4fe856b156202ea073c1070312039c2f7812900c204ca14dc29b053a25d41aa8964853b0d2c1a6896a853715544bc42978aae127a148c5130a5d089e1138a0f0ff9089e244898c825710cc095860e82e305c4113404d82e201320f7c17103dd08160b88204835b05c40d6428f82e210c2146c17109a5019e0b88066850705c426c428182e20f0a073c17101cd01ae0b8806a84ff05c426f40ed82e203b2135c1710e7109a60b88a1284cb05c427040cf82e2033a01fc171007d096e0b88ac6823f05c408f425982e22a1a128c1710a89093e0b8852c849705c453a424582e215e20bdc17102f508ee0b8804d057101562cc805484672e042068aa48337000c590418388ce04bc0cd84cf08c6060a118c5890929089e2ca84de844303245c240118b2a29fa004c221002200243f38566844308840088009171a01942b34221833e104c0d0841b08da0722107c5b10dc50136026895280ef01dc24081de840f029400f420588ea10f42288a6b0006001415c82bb05b60c1c0ce81a3150e15e4236858704a107fe2b7856d02f62944082810d13ee06f20f7c4550899000600082a883ab000459241d3800213da0d4c0010ead068e000853e833b00043b3413b800204ea0cdc0010f19039600080e4832f00045844133800204ca0c7c0010a1d039e00080e68307000422e417f8002067209cc001027105f600084b282cf000457e415b800205fa0a5c0011625051600085d4822f000408b413d8002249209bc00115ed04c60008a22825f000456a412d80022aea095c0010be1047e0008aa28237000454e4113800214ea087c00114cd04360008a6481ff000408740fd8002141a00fc001003d03e6000842681ef1d843b540d381a6265a07ac8b9048a2382078c8c911a9036e10982090595034e0f981f51259030e29e82ea812b0294159408980da022203ec0010416005c2f5407b8c2e158a02ec57f01b5011e22b804680af182c15e4053813a29c200ec1a503422b4a00bc017003706840d18b31042a15b4166401780ae19cc00b82870d5d005e02b8673002e0a1432c4017802e014c348801b04c218ea00bc01b0c7605f40298691002e007434a805b163a09ac355805d0d39015e0298691003618ec02b86ab04ca005c00e8695044e016c28e86af0b820a242dd865901b2092a02bc0530d22006c31d82611516186c0cf81a101e21aa411180530d22007434a81a513a9014e0d281a100a3096c12c856b09f5006e0d281a100362b4c348401b971a005c00e8695084a06940cf81a30d56089c02d826313e626f44cc86af15520a1c4f881ef0ce5005e00d86af09de1aac00b8659031a007434a81a5033e104c21081a1060a1a4414282270ce617dc3548499090e27c412089a08037005c1448658802f014c31d80510d5e051427581a50036067c0d1800901b203bc18d8057050e19cc49881e9002e22da02bc1a3034a13ac0cf831b04760a1c33981e71285014e02880fd0d5d01460a2801b00120144029863b01de015a02ec3cb070a1a9202bc01d0d2a06940d083050d22098411380d91299014e5c6805189de1aaa00ec27b04fa09e4339819f0346005c216858a803300040c8801900ae017457b8b10803300040608add01322bda009c00100c60672005c4bb051d000600983290032004c00080530dc1000600984bd0002108c00e841100160e2c1c283d701ea190c36c86e90a0a171c06e848511ad00660288001003a0a6c00582a100f60e2c1c286db0dba1b6407a864301ba0cec00c82dd12c901ee370801300a71a7c0c140518026000414e829f05420e0418586d706421b8200cc019053e2562009c0f70226034c009800b00a201ec032862d00a60252028c051000211ac03e8013083206f40e7800101ee044c06140f780fa00040098419001601440de8a8b1532064c328806508d6073a078c46b0391034e37280d309ca190a069c6e500a201f40098419037a0004235800b02262a2c03281ce812b006414d829d01ed02260fd872c80fb0004289800b012a2a2c044868908d601f40d787ef03a1022613c8088812b034c0008a8b01e2025414e801900020a6c23586510c5a1b9402980f7913a0afc44f40f18002034c0f285910a26002c29781af03a1034e00080950187004c0058a8b00c900660008b8d00022a2c06980c30032194419b861081a700042c88bab01a6030c009829b00160a74272846b00ca1712069c0190002147c21180130822107c20c800b00a216445d58b8d0c22019431e8221043a194431b846b04f2073c04481a8818700643218095971a000203ec58f08d614ba00cc07b00a201f400c408b859e273203ec07d01130004211801d04621f4200cc07d04c2004c00c841f03c6002c08980650d66025435a86930112104420f8289031a1b0c14285f70cea126435f81d3090e2242044c113003a) (ReplayFast.packedGroup 6 0x24e2c88290807b022c00081e5032a2a2c0e8819f005e2dbc0188ab108822eac05d81bb081a2b2c2b585690b1a06e45c0815504f602040af815902ce043c55b80d506d6039401e81990f96024c3e6403d86d600f442b885910aa099c5bf88b481cb0dac000821f042616d43d882f101c905564088091051601ac12a82768117022c01881d081a7257426184c503ce274a045c1e5049205540f281d1005e09245cb8b99011e1274046818d04f620140358ab101a6102c0458377046909260ca81d1005e00040f288111562102c13581ce846b013415d4165800600345878a68828b05940fb814484270ae452f420b882a0b12049c3c10125075e12481f5110106d60b788f5082a09aa0d8c1e50f022c6408e418b8ae209c412e4145828a17b416783da82830fb41f48359028106261a3831682c717244bf41459206242c164886881f7269c0f5898681cb0a6c1ab89e8819711cc04fc54101f101f61fd851901f101c65a8836b06e60e52000c00109622bfa02bc05b108d00ae39d877b0e560f143bc402984ea0a2a010c27f06d500060f2802b03ae032c0148001006e03ec0d98805031a09ec14481cf008206dc0da82190042015c083883105c2034a02bc1e50082086404f820b002e2db40728145061620c4038402183ca010410c809f02f205d401b820b002e00bc5b78ab102b201f4214840f02c608b441880d7027a0c2c183833f00ae022c19b81eb138222244df8021138504f64e381eb142103ee014809b15220af40c5408b811607ac0b24029805206fc10b80af14d1000606581d70056082c00b81e50366073c0db81b501f62a640b5816f043202bc44d813d000228a414540fb904e2b2c0f280370c16082c00b8041043205d40b7809f052a1d7c2b585690b1a0a2c13b8a8f04da0d0c0278107022e16f2000c20b002e010425a80011135032e01581e5019609ec07d8029037e062207dc1e50056032c402827b051200dc1918abf008206cc2fd81cf04220b8c06940dd888613d45bd8a68819700ac0f28acb01962c8c0e782ef01362962065c1e5005600dc0d981d7036206fc0db83390b5a032c5b6844314d2001439680dd0c022e340c981290b1a03ec40f826d04260b840b281f7066608d443288f1059e23ca109c31306320ac428582630956094a06ec21304222b2c14988310b2209140768511155a21dc5398a588197079401581b3037e0ce42d681b7159600dc0eb80cb053218045c68193025215cc2c6881f06920a2c13780dd03ee0594189831904c608f206ec2c701ba0ada14ccacb052620c42c8874d0a5e2d4443b834905a207dc0b2829904c20c62168c2c705a10a4e15982e10655032e0f2802b036606fc0da83390b5a084c1088acb006e075c0198b0504d20cec214840d06922acc1498015018e032c2b5857103c209f41a1874d15b621dc1d3832503ee059414c831904c20cde5038a03114200845064325864a0b4419b87330a961fac11184c10e8e1e444c9878a85a30a6418c826105a10c96486887112520c940108914868720c45d782e101b90ce610981e506710cee3008193021a1634145429380662acc0d6801505261cb4122426981e6064c13443398bf600bc3d74337922e243c1618872866b068c1a143339182218c16788bc85c30b840fb88d2856f243c439892b056e245a0c4c20b002e29a420680af0312078211ecbaf056608f44f881f711dd0c8e1918ab085df00a40df82ef14d100f614d85e7022a00f217ec35106ae2482168c8f711fa219c47c82b788560082159c8bb03ee257a0ebc1e5005610fc105801714d200140eb82a10ab20acc3e3829483af0b4413e8b7c83a723dc0f489be81cf270c0f488fc81b722ec0f4893c812700f42e6852113d100ee28d851701f100ae105801703ca0bf404981c903a22b2c0db81b506060ccc3c080db14b2039c5c68591100a1fb4032872d00560914286845914e61204556803b03a6111a073cacb14b2149c3c081b30416005c0f288310c02064c030858d021a0a2c55f80e7056e29ca086c20b002e075c139810d02f50cce01284b7172e18040c981fe86570a6406c87df04461cea14cc72b04461efa06ec31309de0ac2069c31306320ac402d883d04461db202ac5010616034a01dc0dd01e60c82010c03b053200842e9822300a9047626d811c8607029c52c41d98bde21da049c09300b2018c02f8a8b032a2b2c5d5858d152e07940208a910136082c00b89f7072a065c18181d905150c8e2068b8e8643170c45b81f712710c5e1b5839085fb07940e8831f062e0bf430043179596079418b87ed16d50c7e0f2831d832a0bf414a4319906e088c3b243178c16296218ac98b03d2234207ac1e703e603d2189c7790446212a185c30706161e0c1118856861712b41118b7e860f13cc278879704462182181c20b002e078407f8302860b09cc0398b7c860709cc0bd40dd81ba088c3f084f903310bfe2ab855904890bf62ac849c85df02bc10d42eb90ce23dc16188f885d308341ca417382e604e4033416582ca285445482c1115d022e39b82e901162232174c2c10586223a173c49f0a7203e2172c1970729063e0c7852e85c729c402782c685c317fc47e42d380ea2d5a159c4b905650b4621f8b7884af099412b828f01f10b2e1f483ed03460caa162c17b021e09aa15ec0af1549)) (q (ReplayFast.packedGroup 6 0x5c114828a802f00040e18a8b159607940ca85f7013e07141ca820d028a017c5d585690f76087c261801700c204e411f8243002a09dc20389b480bb2b2c11481950bee00040f28567011a071c229805d0102054413d8085093a0d94162804b013a1e8202ec08d175615ec5658229032a17dc03c81e501e20d9402e849d009503c611481950bee079424e808d038e06542fb8bab0ad62b2c0ca800102920dc41fe80c504ba09bc0a281d7023a04543d0405d80ba03c410f87b30f721eb40c083cb090e181a078c05d043e1e62077c4391609039e47a87808127048404940d38e921c540a684bf0e921c54161814c819727f455881c6818b114c13540af91f60a3204fc4330545022604485a105190236000806588722ac2025c1d7028a045408e4045848a094404f403f81960fea018c2eb03ee280c45082c3140d000601881e5008a00040138025172e049c034808c804f009401f4001804e133401380650b1201140048031000207942ae84910aae1234073804b015e0104122803b09ca0a2413e870101e2066c5a540af804e0194248848d0aba16240228009031d02b62c480f30489019601384cd018a009a025c5a5060a11dc47a82a4808b0794545804115fe009a021c2dd1235009e0258b8d0096079400080ef100a164401880af008a072402180ad00ca14a4013803d01a60c82022c04b000203bc54c816d0062035405781bf0f4a01fc02280f584c2022a077ca8b0095039e01881e51619034e2ae843b051e1262057c04b151602ba056cad90a5e144c0de40ab8102065a025c0310002079402580ad0156018c07b86010ad616340b380d3037e2ba40458b7504c613bc2218bae81a7064c018800103ca1e040e4812300ce20cc13981b502f502ae00080ab01ee035401880ad009603940df87a504ce0116018804501a600040f2803702ca039a069c0010eb6034a072c2670a4d02ae56580aa81b3098c3d540ab83ca00c406c8b75081602b402f8883175615ac1ca8195172202ac22283fd02962e4c180837881b30e5402580ad032a1e0429380d904de2a243dd84c503f101763cd87bd0f6a1f2c02e87ce81b300040f2878103922cfc0888066819b11fc07240ad809600c400081e5004a02b403180f7021e064c300856b0b1a059c277814704c6022c5748105037e01ac0d8823f019a1404157837f10ee036407d80d281b300043ad8487134d034e0008776819b03bc4da40ad815e08a405640af806200940f2803f972e1fb425b85df007d02b601881e500b202e405b80ad033e2b2c057828b01020b92057c1e5015a00c45ba840f175615a456580af037e067c05b80b9027209dc0bd80cd05d208ba057c0ad03ca000411940ad806202dc05c8059004a012c00081e51106072405780d3175602b42b48154815f02dc05c802502e62e04036820a815b02040af8597072a083c0cb4061827203fc0bd404b806200040f2831f01ee02b4025855d04fa2c3458080d88097079401880f500c22c2c0f28001063e03d430980ad01ee012c05780d908ee20cc0ee40f583ca00c458681e500020c7c01887ed03fa02b407b80af01b102b60f2831f00620a842ac82890c0202b2073c1d301ce0b0447c81e9138103c63a080f501e207a42e841618f02149c13782610fa2022a0a3c1e5021e04f45b78145828a27140f389a2828b07d43c9410f94ee01b413d81da81df07d40f5898b130a14844c740af887613d424c409380d60242018c03101de024c004800103ca0744087858f099602bc097889b09ba29a40e780030fa205a2087c03101de0794020840881b31d0406c852103d903be0498009006203bc24684910b2a07942ae818f09a103ce0f782bb0a2a04c2077c031018b079406240e584ea077206cc31503ce07cc46e40579076015c41a40c58b2a2bfc3a28146812703040f28031012610245458040812711040e84031800207940188093031a09ec144849d018a2a64087816701ee0744277829501ca06242b580d504ce04f41368b6d04ba157c0b040c581260a2413d8001021e022c0b3880501ee030e02d80bb81761dc410e881c8177088c10f8758812700c400081e50176043c0e880c50b1a09f43008189007a0354061826701ee1f4404984dd01b22e92061c1e5006e036c5b28033160a2db407780f3044a103400a80c305b5031605d8001021e074401881e5093a0a2c0b3848b028a03dc5c687d1007a031413788c303d224fa0a2c1e5006e13bc0a2847d16da0be20a2c1e5007a035406280c784ce0aca05dc0310002079408781450b1a09f4300803d01aa022c13080c70312036c05d81ce8313076c0ee8005081a29a2063c14504fa00040e5883f018d022e3e9808a818f000408781450b1a180401e827d006207940e580c7167e15742ab825b037a066c07a80f103d20c6a0a2c001021e00c40f2849d039e07445a08037028a1d6c3bb41679752088c10f8762821f00c406040e588fa2054582840f16ed036600381ae81ab26ac111821f0e4d02ee582819b055100f601e80ba818f00040f281cb167e1e02062c033160a2da4077840d002a031406381df031609da05dc9ab01b222b2045c769043a205a01ec223043e20e2018c1e5011600f40e88acb005e2dbc5cb8093011e16745ce808d031a0564037803115620a54035847d081e15a408883a90311) (ReplayFast.packedGroup 6 0x27e0ab815302f5023e06881d4811b126c24b408b8f461112044c341053901fe0be830e806307ec018401b803604b2020c2f305ba282201bc037008101f610481e304de082203bc33d050101a6034839480af015c4244073834613a2038c27f053901a602f80fd01fe033c1bc40438e4a0fa2020c041156a010a033c4910b1204c408983fa80c301f4122405d80ea0b5a02dc1ef0469010655a8908807f04ec3b740278b96009c466403d8afe182201bc2f705be0bc448240278b96185200bc13305ea0b744734007817202aa000c00103ca001c01b803d002e070c219803f0569005e01b80070002079402d8001007a079400b8037000e10cc02081c3038a035402e8a99004e05b40f6825f01e9017601b800103ca027c003403d807a00dc000800703ca016e5c6809e808301045bc403d83ca000401b8007007a027c21981c7025602ba020c27d160100f601f8007000207040f2803708660ad401f800716ce00040e081e5006e10cc00b80d5013e2a64402816d04be022c046803d04c2036a01fc00700020794153803789ca00dc01f80010082071423581c31596232c1d78395041a036202ac463098e10cc004805501f10106272800108c611ac01f8007098e1324219801700122b2c14a816d02de2b7c1ca804100aa03e40ce8265050609745a04041800211ac5658395000e132414a816b1046118c2638433002e00240f281c700b6010407c405b96ce11ac23184c7099210cc2468475055a0b2c030405588ea29c42cd403f80aa17dc0c98001002e0024003816f14f6114c0b6843308ee03e40008a7b08a62b2c00384c70992005c00481e508d600fc141839480ab001c0f2800108662c0413e8b5a80a300ec2f1404b833a16f201fc4c7099210cc12680a7061a00fc09a4041852e0fea01bc1e50002005c00384e5163e135c2cb846b09ca0e5c1af8463098e13242198009005a03e41478aa900e100b60b880ed06d500ae09281c6805300ac3ba40078002001c2348465005a017400b800903ca00dc02087810a562b2c4028a5909760a3408f80288083001c402808c806f2b2c000802d03822c8c00b805d14b1001e5658006806309bc116841d171d001e016805d002e000401880410c0216340c98007006e1e0401681c704220004229805d002e07942df8a5908da10dc025810d00aa03ac01c404b84222afc0f08a7300e60762020c007006e017400b8527005a06cc4184037802e079401b827b011d00de0f28041005a017400b80010b7e0c0c5c782188063070c5918a58800f0794020802d00ba005c0008439038a0704582821b1646085c0b780a3020e06cc14a858d019600dc41882b3158a00c4003827b0655001e0f28001087229a4003801710622c1406e822b047900b656581e5002e0174000802d038a012c54c8b8d0b221fb40b780270f0229640668077048e0c4422c82448097000401681e5038a005c02e804100961e04293807700a2064c2df80f314b223d413983110bde1e12028c01701ee099c06a404b802e017407b81e5000200b40e181c5004a043c0a2804b0c0215ac57482630115012e0f28017004d00b60f2801700ba00040168b8d01aa012c0288781019a0a340b0861880a3012c02e801703ca00b45c680d5153205b40008469100a0704582807f011600f413082b28097017400b81e5005a2e3406a800108d2119455881c700a202240254051971a2c64110800d0fa206f2016c02d03ca0004028819300b6071c3c080690242019c4198273018901a6564868b0189016e02e801703ca0144300858d02ce15a42b5802d01ee000421c81c1160a2ba4564808b00b609ec061405b800210e400b816701ee0794534828b09de098c0028baf04da13d45734051805a005c02e80f701aa039402e801701aa00b407b81e5000210e40e08b0500d20a2413d8167031202ec277826700b604f4045826d00a101a600b80d5007a031a016c01703ca0024000802d032618040658453053e2e5c0ff80691632041a016c01700ba00040f280d5019607040168b9f009500b600b80d501ee07940878b8106ca00b4206841d04f609f401e816709fe13bc1338960804303b401040d9802e1ca410e80d904ce1f1206cc0d90f6d017600081e508d60172030c28b00c201c402240e7818a071a046c1e5002e023a032c2ed07d1005e00081e51516010400b8065011a03c42728af50b7e027c07780e681e300040f28a8b008201940468017032a17dc078827b01de03ce00081e50b7e027c3e140f1832a17dc00081e515160104032808d002e00040f285bf013e03bc3c081df11ea00140d64065802e00040f2802d02b2019407880630ace071c079809b0676209a079c19515ba05240a580c501922052078c01702b207940b140ab816e092c07e401783e20794114849d00022a2c0208017011a16fc06081c50f0223d4222408d8bf6070c3d34017802e018c03cc10715b9018621a80ed09fd017602085e8802f07945458041032a00042fb8bab0ad2005c41387a7036e017413d8b8f081a093a02ec001002e079454580410f4e070c53781950bee06dc0e0882701362eac2b48acb045202a4145826f04e605ec127881f072e10a421a834901a5005e56581950bee2a2c000805d00b202dc1ca82390156000454581950bee017405b81e50b7e2e040e2809f023a))) (q (q (ReplayFast.packedGroup 6 0x5602081af129208fc4ca4011959607c4025400f81fa02dc0474003800607c40088acb0b35003605e809d00310016002807a801312bc002c1f10b35000e002800303e2135a002c003000a15840ae836315960fb2002c4c9000600140ab8294800b132400184330ac200140f880090306118c07c8475001a2b2c165400d82a60a2c2f08140800b132400284c70866118c23580030ac2010c132841d0742054c006827f0556013c00b8014801b05d453881f1001201245628515001e003402280ba800b000c2b084c70992099413f846b008610cc0f8800908c60aac0278017000a0074010881f01ae008c01c804d02ae1014165402397260b34538402189f60a0a00ec4630092005601381a70e92028c01140058866158400280570c020e4c1ea8394800b0994076827f0a2a0fec19a82d5073e151c00280150142207c026809f080a019200bc1e50002112400b40038006005400680050b2e11ac2318433098e13240f8800914d60074247815b0042166c0508a7103e2016c0144021886606f401d8069072900760f880090866118c0318003000a00540068597098e166c01080c7015a2e0a001c59708c610cc26384c903e200240018063005610745c1801d05b6166c03a8a710fba02ac052401d899210cc231802b083a000c0368b83009e165c23584c703e20024038877300ce00740ba830f040a00b2015c1f100060024219846300c6165c010c25903e20024231843301f211d426480550b3605d40b780510fb9000e142806d099207c40048183098e000c1af8aef0041000e02784c903e200240c1848f098e165c23584630866000c010801d05b600f4024859b012a00d200ec35d0346019c1d3806b02ea02ac187839510ee00aa001c48f0866131c26481f100120d6c5358003006e15c400e803d00ce01dc1d3403d891e131c0f882db0612166a01bc4331666123c26382310992120c0f8800900d601cc16d80b10b361f74024837f00c214c401b87430f0e1e3c39881190f2100de19380af007a1dea01ac4c703e2002421980f9099200d408b8395033a01ac16d803680eb131c17f406d8b2e11ac26487f880d7068c0bb8a6c80d32a2405a820c80cf105c53682d30111015e02b80c316c5013e156804e80c711cc1734023857e008a00dc8771512006a02dc07505490076030801c80a30dd402d404195020da45554033951607c42df803308660232019c051013a00cc0a7830e80670104028809d03862c8c0f882390b7e01640e287850066065414a81370ada042c02983f91529014602081f1047216fc56581c3038a2e6c028801300c6082405b80b901060a542b5806880c707ec0194051829e1e9a020c1f10b7e18a411c8acb0026070c0e2805f008201ec04e80510b1602e4408817b072a03fc421875280a301443a8404183e216fc009805f159608e44dd8629011602e405b80590082018c0334041808201bc1ca811b0c19018e0098acb03860ba2027c1c1038a00a2025c04b009d014604e8b2300da16a2027c7fd065a1fea025c3270652202200cc1f100f5004e03180130032030403c80e115e100ce22280970b3d00be206807e803b07bc15d401383222a64009809d0136026404b817902ea00740318019032207c409482fb0ace0e340178033035603742508a89009e073c56285bf0095013e0de804f08b616f2017c1d1038e00bc2df845315121b7c0648a4d00f9004e00e806315e6021c2b3808300260064134401d80c60072017c0e703a100760608019032202fc5a781068033018c00c80c101020214074856702fd00660318019020a0644059806b03e21c4400e81170372073c4fe825e803300bc092802f00a2038c2b3801880a300bc07580b30322024a017c06301662b5c0808103005e159c09b403183e20c72017cac9020e06440598031005e29a406586010816036a018c389159206441bf80b3014e0d240f880a900a2032c0e88453018a11b44138429086a00c406940b380c60302053c06303220dc41b3812880a3029c43b81cc8077014401d407381a21f943f483bb0fc501961f4806500e502c605980b080a302d4028407b8c2e01ea06ac49301a903461e480d0811b07c404640dd834a037a06dc1a103fd01560f88054805b165401640d983420b1205ac1a504ad02ce05a80b310d902be0c280ae81a30f4c06840a582de0292038c41700e1033645380cc8163225c05888e8818f031c18740d5801211840d4401b9682182c00d804f08161cd2068c3bd10b5033652b8331065a1dd203dc07b065a15da00dc60b009e006c3428214818f028410340c3861e028421740ab8ad602aa05dc335028502ae2b8857500c1019e033826104ce1fd2052c17500b500a62728028809b01340bd823b0142007a01dc03b15d101de0ba830e80af04fc15d800d014a10bc5384029959600a2021c361015500a60e7846b0086071c10180290b2a07c453f8a548053010c1438279050a0ba40f88029065e015a033c79f04c61ea2021c1cf00ee02ec2fb816b0866208c23184c703e200241ca8067008502ee41181f116bd01de4fe81c703e200241cb839514d2000c2ca85f7099e29fc0b6812f12da01da021c49f08e611d40218036815f061c0c08722815703b43bf4049809204fa020c0410cf6280a053c4510469028e16e82f505fa22fa02ec13b00b9) (ReplayFast.packedGroup 2 0x9403780d5012200cc05b80590172003c44181c9000e07ec00d801100160862008c011082a107406c802f00b9004600f82d9007e1df40848046801f02e40d2800e800307c456582290002089c193885280032a2c009801100022b2c018805f13b20e5400a89ef0482090c11b89951292275c0df820d10b9)) (q (ReplayFast.packedGroup 1 0x457580048003001c000400380060022003cbab0ada2b2c0ca81f1050a00341008083000a16e4029809d017e03f4067800680132b2c0048afe800f) (ReplayFast.packedGroup 0 0x1596000c0668acb032a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16157 : (runProg 6 (evenMask 217) (s16157,get4 s16157 0) p16157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h40 h84 h88 h90 h92 h94 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s16157 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5393,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1119 94),(R Z7646 u92 92),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2477 u44 44),Z3875⟩,⟨⟨Z275,Z6749,Z275,Z275⟩,(R u94 Z1535 94),(R u113 Z2745 113),Z4288⟩,⟨⟨(R u79 Z539 79),(R Z6981 u92 92),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u38 Z1944 38),(R Z3014 u90 90),Z4668⟩,⟨⟨(R u15 Z762 15),(R Z7188 u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u108 Z2274 108),(R u63 Z3269 63),Z4882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,Z7755,Z1192,Z1192⟩,(R u113 Z2536 113),(R Z4012 u100 100)⟩,⟨⟨(R u79 Z341 79),(R Z6827 u92 92),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2805 u102 102),Z4348⟩,⟨⟨(R u108 Z595 108),Z7026,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u40 Z2038 40),Z3086,Z4732⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7225,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2330,Z3434,(R Z4942 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5765 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1303 26),Z7817,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2575 113),Z4076⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z6898,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1821,Z2874,Z4464⟩,⟨⟨(R u79 Z660 79),Z7081,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2115,(R u127 Z3163 127),Z4763⟩,⟨⟨(R u84 Z1000 84),(R Z7425 u92 92),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u38 Z2359 38),Z3574,Z5032⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5872,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u26 Z1397 26),(R Z2670 u20 20),(R Z4152 u100 100)⟩,⟨⟨Z486,Z6945,Z486,Z486⟩,(R u40 (R u38 Z1927 38) 40),(R u113 Z2953 113),(R Z4576 u100 100)⟩,⟨⟨Z719,(R Z7117 u92 92),Z719,Z719⟩,(R u108 Z2174 108),(R u94 Z3223 94),Z4811⟩,⟨⟨Z1074,(R Z7528 u88 88),Z1074,Z1074⟩,Z2387,Z3756,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1125 u88 88),(R Z7665 u92 92),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u49 Z2524 49),Z3880⟩,⟨⟨Z294,(R Z6781 u92 92),Z294,Z294⟩,(R u96 (R u94 Z1542 94) 96),(R u38 Z2769 38),Z4304⟩,⟨⟨(R u79 Z550 79),Z6997,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2024 u104 104),(R u63 Z3024 63),Z4684⟩,⟨⟨(R u79 Z785 79),Z7193,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 Z2284 108),(R u127 Z3292 127),Z4895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1274,Z7764,Z1274,Z1274⟩,Z2541,Z4034⟩,⟨⟨Z353,Z6846,Z353,Z353⟩,Z1736,(R u63 Z2826 63),Z4358⟩,⟨⟨(R Z612 u92 92),Z7034,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u40 (R u38 Z2042 38) 40),(R u108 Z3100 108),Z4738⟩,⟨⟨(R Z887 u20 20),Z7256,(R Z887 u20 20),(R Z887 u20 20)⟩,Z2345,Z3454,Z4950⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5785 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u26 Z1310 26) u30 30),Z7851,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,(R u49 Z2597 49),Z4098⟩,⟨⟨(R u65 Z440 65),Z6904,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1828,Z2896,Z4488⟩,⟨⟨(R Z694 u30 30),(R Z7093 u88 88),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2136,Z3177,Z4784⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z7444,(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,(R u38 Z2363 38),Z3591,Z5040⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6721,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1447,(R u84 Z2688 84),Z4172⟩,⟨⟨Z498,(R Z6955 u88 88),Z498,Z498⟩,(R u38 Z1931 38),Z2961,(R Z4588 u100 100)⟩,⟨⟨(R u15 Z741 15),Z7134,(R u15 Z741 15),(R u15 Z741 15)⟩,(R u108 Z2178 108),(R u127 Z3248 127),Z4835⟩,⟨⟨Z1079,(R Z7556 u88 88),Z1079,Z1079⟩,(R Z2398 u102 102),Z3763,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5416,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,(R Z7687 u92 92),Z1167,Z1167⟩,(R u113 Z2528 113),Z3976⟩,⟨⟨(R Z298 u102 102),Z6791,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u63 (R u15 Z1573 15) 63),Z2790,Z4318⟩,⟨⟨(R u79 Z557 79),Z7005,(R u79 Z557 79),(R u79 Z557 79)⟩,Z2029,(R u127 Z3050 127),Z4704⟩,⟨⟨(R u79 Z789 79),(R (R Z7203 u88 88) u92 92),(R u79 Z789 79),(R u79 Z789 79)⟩,(R u108 Z2291 108),(R u127 (R u96 Z3297 96) 127),Z4900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1286 u90 90),Z7768,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u49 Z2551 49),Z4046⟩,⟨⟨(R u40 Z366 40),Z6873,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1770,(R u127 Z2841 127),Z4368⟩,⟨⟨(R u15 Z634 15),(R Z7039 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u40 (R u38 Z2046 38) 40),Z3124,Z4747⟩,⟨⟨Z917,Z7290,Z917,Z917⟩,(R u38 Z2350 38),Z3463,Z4959⟩⟩,⟨⟨⟨Z141,Z5833,Z141,Z141⟩,Z1364,(R u113 Z2623 113),Z4112⟩,⟨⟨(R u65 Z449 65),Z6914,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u40 Z1837 40),(R (R Z2910 u88 88) u104 104),Z4504⟩,⟨⟨(R u94 Z705 94),Z7098,(R u94 Z705 94),(R u94 Z705 94)⟩,Z2145,(R Z3200 u30 30),Z4795⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u92 92),Z7485,(R (R (R u84 Z1022 84) u88 88) u92 92),(R (R (R u84 Z1022 84) u88 88) u92 92)⟩,Z2367,Z3620,Z5084⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6729,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u94 Z1480 94),(R u113 Z2727 113),Z4188⟩,⟨⟨Z507,Z6961,Z507,Z507⟩,(R u40 (R u38 Z1935 38) 40),(R u26 Z2981 26),Z4636⟩,⟨⟨(R u79 Z746 79),Z7151,(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2214 u44 44),(R u127 Z3253 127),Z4846⟩,⟨⟨Z1086,(R Z7576 u92 92),Z1086,Z1086⟩,(R u63 (R u15 Z2417 15) 63),Z3854,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5441,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z7742,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u113 Z2532 113),Z3988⟩,⟨⟨(R u79 Z331 79),(R Z6803 u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u49 (R u1 Z1669 1) 49),Z2801,(R Z4332 u100 100)⟩,⟨⟨(R Z588 u44 44),Z7010,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u40 (R u38 Z2034 38) 40),(R u127 Z3061 127),Z4716⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z7215 u92 92),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2295,Z3320,Z4906⟩⟩,⟨⟨⟨Z87,Z5650,Z87,Z87⟩,⟨(R u26 Z1296 26),Z7804,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2571 113),Z4060⟩,⟨⟨Z390,Z6886,Z390,Z390⟩,(R Z1814 u100 100),(R u127 Z2850 127),Z4444⟩,⟨⟨(R u79 Z656 79),Z7051,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u40 Z2050 40),(R u127 Z3151 127),Z4755⟩,⟨⟨(R u84 Z951 84),(R (R Z7399 u88 88) u92 92),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2354,Z3563,Z4965⟩⟩,⟨⟨⟨(R u84 Z173 84),Z5851,(R u84 Z173 84),(R u84 Z173 84)⟩,(R (R Z1388 u92 92) u95 95),(R u113 Z2634 113),Z4130⟩,⟨⟨(R u26 Z471 26),(R Z6932 u88 88),(R u26 Z471 26),(R u26 Z471 26)⟩,(R Z1920 u102 102),(R u113 Z2943 113),(R Z4564 u100 100)⟩,⟨⟨(R u94 Z714 94),(R Z7110 u92 92),(R u94 Z714 94),(R u94 Z714 94)⟩,(R u108 Z2163 108),(R u94 Z3218 94),Z4801⟩,⟨⟨Z1064,(R (R Z7510 u88 88) u92 92),Z1064,Z1064⟩,Z2378,Z3722,Z5098⟩⟩,⟨⟨⟨Z247,Z6738,Z247,Z247⟩,(R u96 (R u94 Z1528 94) 96),(R u113 Z2738 113),(R Z4274 u100 100)⟩,⟨⟨(R Z511 u90 90),(R Z6973 u92 92),(R Z511 u90 90),(R Z511 u90 90)⟩,(R u40 (R u38 Z1940 38) 40),Z3002,Z4652⟩,⟨⟨(R u79 Z751 79),Z7169,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2241,(R u127 (R Z3263 u95 95) 127),(R Z4866 u100 100)⟩,⟨⟨Z1095,Z7629,Z1095,Z1095⟩,(R u127 (R u79 Z2443 79) 127),Z3863,(R Z5374 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5394,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 Z1120 94),(R Z7650 u92 92),(R u94 Z1120 94),(R u94 Z1120 94)⟩,(R u108 Z2492 108),Z3876⟩,⟨⟨Z276,Z6751,Z276,Z276⟩,(R u94 Z1536 94),Z2753,Z4296⟩,⟨⟨(R u79 Z543 79),Z6992,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u40 Z1978 40),(R Z3015 u90 90),Z4672⟩,⟨⟨(R u15 Z763 15),Z7189,(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 Z2275 108),(R u63 Z3270 63),Z4887⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5487,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1198,Z7756,Z1198,Z1198⟩,(R u113 Z2537 113),Z4020⟩,⟨⟨(R u79 Z343 79),Z6839,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u38 Z1723 38),Z2806,Z4352⟩,⟨⟨(R u108 Z600 108),Z7031,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u40 Z2039 40),(R Z3092 u44 44),Z4733⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7236 u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2342,Z3437,Z4944⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5766 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1304 26),Z7839,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2576 113),(R Z4084 u100 100)⟩,⟨⟨(R u1 Z426 1),Z6899,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1822,(R u40 Z2875 40),Z4468⟩,⟨⟨Z669,(R Z7082 u88 88),Z669,Z669⟩,Z2121,(R u127 Z3164 127),Z4764⟩,⟨⟨(R u84 Z1006 84),(R Z7431 u92 92),(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z2360,Z3575,Z5033⟩⟩,⟨⟨⟨(R u84 Z184 84),Z6713,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u26 Z1398 26),(R u84 Z2680 84),Z4160⟩,⟨⟨Z489,(R (R Z6947 u88 88) u92 92),Z489,Z489⟩,(R u40 (R u38 Z1928 38) 40),(R u113 Z2955 113),(R Z4578 u100 100)⟩,⟨⟨(R u15 Z726 15),Z7129,(R u15 Z726 15),(R u15 Z726 15)⟩,(R u108 Z2175 108),Z3224,Z4812⟩,⟨⟨Z1075,(R Z7530 u88 88),Z1075,Z1075⟩,Z2390,Z3758,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z7677 u92 92),Z1129,Z1129⟩,(R u113 Z2525 113),Z3881⟩,⟨⟨(R Z295 u102 102),Z6783,(R Z295 u102 102),(R Z295 u102 102)⟩,(R u94 (R Z1551 u90 90) 94),(R u38 Z2773 38),Z4306⟩,⟨⟨(R u79 Z551 79),Z6998,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2025 u104 104),(R u63 Z3025 63),Z4692⟩,⟨⟨(R u79 Z786 79),Z7199,(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 Z2287 108),(R u127 Z3293 127),Z4897⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5499,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1282 u90 90),Z7765,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2544 49),Z4036⟩,⟨⟨Z356,Z6847,Z356,Z356⟩,(R (R Z1759 u100 100) u102 102),(R u127 Z2834 127),Z4362⟩,⟨⟨Z618,Z7035,Z618,Z618⟩,(R u40 (R u38 Z2043 38) 40),(R u108 Z3105 108),(R Z4741 u100 100)⟩,⟨⟨(R u84 Z903 84),Z7263,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2347,Z3456,Z4953⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5786 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z7852,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,(R u49 Z2610 49),Z4100⟩,⟨⟨(R u65 Z441 65),(R Z6905 u92 92),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u40 Z1830 40),(R Z2907 u88 88),Z4492⟩,⟨⟨(R Z695 u30 30),(R Z7094 u88 88),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2141,Z3194,Z4786⟩,⟨⟨(R (R u84 Z1019 84) u88 88),Z7450,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,Z2364,Z3593,Z5051⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6722,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1470 u30 30),(R u84 Z2691 84),Z4176⟩,⟨⟨Z500,(R Z6956 u88 88),Z500,Z500⟩,(R u38 Z1932 38),Z2965,Z4624⟩,⟨⟨(R u79 Z742 79),Z7136,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2187,(R u127 Z3249 127),Z4836⟩,⟨⟨Z1080,(R Z7563 u88 88),Z1080,Z1080⟩,(R Z2399 u102 102),Z3764,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5435,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1168,Z7738,Z1168,Z1168⟩,(R u113 Z2529 113),Z3978⟩,⟨⟨(R Z299 u102 102),(R Z6796 u88 88),(R Z299 u102 102),(R Z299 u102 102)⟩,(R u96 (R u94 Z1648 94) 96),Z2792,Z4320⟩,⟨⟨Z565,Z7006,Z565,Z565⟩,(R u40 (R u38 Z2031 38) 40),(R u127 Z3051 127),Z4708⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z7212 u88 88),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,(R u108 (R Z2292 u100 100) 108),(R u127 Z3298 127),Z4901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5507,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1287,Z7793,Z1287,Z1287⟩,(R u113 Z2568 113),Z4048⟩,⟨⟨(R u40 Z369 40),Z6881,(R u40 Z369 40),(R u40 Z369 40)⟩,Z1809,(R u127 Z2846 127),Z4424⟩,⟨⟨(R u79 Z645 79),Z7043,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u40 Z2047 40),(R u63 Z3127 63),Z4748⟩,⟨⟨(R u84 Z948 84),Z7291,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2351,Z3491,Z4962⟩⟩,⟨⟨⟨Z159,Z5835,Z159,Z159⟩,Z1366,(R u113 Z2624 113),Z4116⟩,⟨⟨(R u65 Z450 65),Z6915,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u38 Z1873 38),(R (R Z2911 u88 88) u104 104),Z4508⟩,⟨⟨(R u94 Z707 94),Z7104,(R u94 Z707 94),(R u94 Z707 94)⟩,Z2146,(R Z3201 u30 30),Z4796⟩,⟨⟨Z1025,Z7486,Z1025,Z1025⟩,(R u38 Z2368 38),Z3633,Z5085⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6730,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u94 Z1481 94),(R u113 Z2731 113),Z4254⟩,⟨⟨(R Z508 u90 90),Z6968,(R Z508 u90 90),(R Z508 u90 90)⟩,(R u40 (R u38 Z1936 38) 40),(R u26 Z2984 26),Z4640⟩,⟨⟨(R u79 Z747 79),Z7159,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 Z2218 108),(R u127 Z3254 127),(R Z4860 u100 100)⟩,⟨⟨Z1088,(R Z7577 u92 92),Z1088,Z1088⟩,(R u63 (R u15 Z2420 15) 63),Z3858,Z5348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5450,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z7744,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u113 Z2533 113),Z3990⟩,⟨⟨(R u79 Z334 79),Z6817,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2802 u102 102),Z4340⟩,⟨⟨(R Z589 u44 44),Z7012,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u40 Z2035 40),(R u127 Z3062 127),Z4720⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7217,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2318,Z3325,Z4918⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5668 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1297 26),Z7807,(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2572 113),Z4062⟩,⟨⟨(R Z400 u88 88),(R Z6889 u92 92),(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1815 u100 100),(R u127 Z2852 127),Z4452⟩,⟨⟨(R u79 Z657 79),Z7069,(R u79 Z657 79),(R u79 Z657 79)⟩,Z2084,(R u127 Z3152 127),(R Z4758 u100 100)⟩,⟨⟨(R u84 Z952 84),(R Z7409 u88 88),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u38 Z2356 38),Z3564,Z4988⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5865,(R u84 Z175 84),(R u84 Z175 84)⟩,(R (R Z1389 u92 92) u95 95),(R u113 Z2635 113),Z4132⟩,⟨⟨Z472,(R Z6934 u92 92),Z472,Z472⟩,(R Z1922 u102 102),(R u113 Z2946 113),(R Z4568 u100 100)⟩,⟨⟨Z715,(R Z7112 u92 92),Z715,Z715⟩,(R u108 Z2164 108),Z3220,(R Z4803 u100 100)⟩,⟨⟨Z1070,(R Z7522 u88 88),Z1070,Z1070⟩,Z2380,Z3733,Z5099⟩⟩,⟨⟨⟨Z261,Z6739,Z261,Z261⟩,(R u96 (R u94 Z1529 94) 96),(R u113 Z2739 113),(R Z4276 u100 100)⟩,⟨⟨Z512,(R Z6974 u92 92),Z512,Z512⟩,(R u38 Z1941 38),Z3005,Z4656⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z7170,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,(R u108 Z2269 108),Z3264,(R Z4867 u100 100)⟩,⟨⟨(R u94 Z1110 94),Z7630,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u127 (R u79 Z2446 79) 127),Z3868,(R Z5378 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5395,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z7651 u92 92),Z1121,Z1121⟩,(R u108 Z2493 108),Z3878⟩,⟨⟨Z284,Z6762,Z284,Z284⟩,(R u96 (R u94 Z1540 94) 96),(R u38 Z2767 38),Z4298⟩,⟨⟨(R u79 Z544 79),Z6993,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1990,(R Z3016 u90 90),Z4676⟩,⟨⟨(R u15 Z765 15),(R Z7190 u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 Z2280 108),(R u63 Z3272 63),Z4888⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z7757,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,(R u113 Z2538 113),Z4024⟩,⟨⟨(R u79 Z344 79),Z6842,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u38 Z1729 38),(R u63 Z2814 63),Z4354⟩,⟨⟨(R u108 Z606 108),Z7032,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u40 Z2040 40),(R Z3094 u44 44),Z4735⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7249,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2343,Z3451,Z4948⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5783 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1308 26),Z7841,(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2577 113),Z4092⟩,⟨⟨(R u65 Z434 65),Z6902,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u40 Z1824 40),(R u40 Z2878 40),(R Z4476 u100 100)⟩,⟨⟨Z671,(R Z7085 u88 88),Z671,Z671⟩,Z2125,(R u127 Z3165 127),Z4765⟩,⟨⟨(R u84 Z1012 84),(R Z7432 u92 92),(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2361,Z3578,Z5038⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6718,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1404,(R u84 Z2682 84),Z4164⟩,⟨⟨Z492,(R Z6949 u88 88),Z492,Z492⟩,(R u38 Z1929 38),(R u113 Z2956 113),(R Z4580 u100 100)⟩,⟨⟨(R u15 Z727 15),Z7131,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u108 Z2176 108),(R u63 Z3237 63),(R Z4828 u100 100)⟩,⟨⟨Z1076,(R Z7536 u88 88),Z1076,Z1076⟩,(R Z2395 u102 102),Z3759,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5414,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,(R Z7685 u92 92),Z1130,Z1130⟩,(R u113 Z2526 113),Z3882⟩,⟨⟨(R Z296 u102 102),Z6784,(R Z296 u102 102),(R Z296 u102 102)⟩,(R u63 (R u15 Z1569 15) 63),Z2781,Z4308⟩,⟨⟨(R u79 Z555 79),Z6999,(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z2027 u104 104),(R u127 Z3045 127),Z4696⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z7200,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,(R u108 (R Z2289 u100 100) 108),(R u127 (R u96 Z3294 96) 127),Z4898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1283 u90 90),Z7766,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u49 Z2547 49),Z4040⟩,⟨⟨Z359,Z6853,Z359,Z359⟩,(R (R Z1761 u100 100) u102 102),(R u127 Z2837 127),Z4364⟩,⟨⟨(R u15 Z621 15),Z7036,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u40 (R u38 Z2044 38) 40),(R u108 Z3114 108),Z4743⟩,⟨⟨(R u84 Z906 84),Z7264,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2348,Z3458,Z4954⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5787 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R u26 Z1314 26) u30 30),(R u113 Z2621 113),Z4104⟩,⟨⟨(R u65 Z446 65),Z6907,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u40 Z1831 40),(R (R Z2908 u88 88) u104 104),Z4496⟩,⟨⟨(R Z696 u30 30),(R Z7095 u92 92),(R Z696 u30 30),(R Z696 u30 30)⟩,Z2142,Z3198,(R Z4789 u100 100)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z7458,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u38 Z2365 38),Z3595,Z5054⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6727,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1471 u30 30),(R Z2694 u100 100),Z4180⟩,⟨⟨Z503,(R Z6957 u88 88),Z503,Z503⟩,(R u38 Z1933 38),Z2977,Z4628⟩,⟨⟨(R u79 Z743 79),Z7144,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2189,(R u127 Z3250 127),(R Z4839 u100 100)⟩,⟨⟨Z1082,(R Z7564 u88 88),Z1082,Z1082⟩,(R Z2400 u102 102),Z3773,(R Z5317 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5439,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z7739,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2530 113),Z3980⟩,⟨⟨(R u15 Z320 15),(R Z6797 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u96 (R (R (R Z1657 u88 88) u92 92) u95 95) 96),Z2794,Z4322⟩,⟨⟨Z579,Z7007,Z579,Z579⟩,(R u40 (R u38 Z2032 38) 40),(R u127 Z3056 127),Z4710⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z7213 u88 88),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,(R u108 (R Z2293 u100 100) 108),(R u127 (R u96 Z3299 96) 127),Z4902⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5613 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1291 26),Z7794,(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u113 Z2569 113),Z4052⟩,⟨⟨(R u40 Z372 40),Z6883,(R u40 Z372 40),(R u40 Z372 40)⟩,(R Z1812 u100 100),(R u127 Z2847 127),(R Z4432 u100 100)⟩,⟨⟨(R u79 Z646 79),Z7044,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u40 Z2048 40),(R u63 Z3128 63),Z4749⟩,⟨⟨(R u84 Z949 84),Z7292,(R u84 Z949 84),(R u84 Z949 84)⟩,Z2352,Z3496,Z4963⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5847,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1381,(R u113 Z2632 113),Z4120⟩,⟨⟨(R u65 Z452 65),Z6916,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1918 u102 102),(R u49 Z2932 49),Z4512⟩,⟨⟨(R u94 Z711 94),Z7106,(R u94 Z711 94),(R u94 Z711 94)⟩,Z2153,(R Z3203 u30 30),Z4797⟩,⟨⟨Z1052,(R (R Z7489 u88 88) u92 92),Z1052,Z1052⟩,Z2375,Z3641,Z5094⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6731,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u94 Z1482 94),(R u113 Z2732 113),Z4264⟩,⟨⟨(R Z509 u90 90),Z6969,(R Z509 u90 90),(R Z509 u90 90)⟩,(R u40 (R u38 Z1937 38) 40),Z2992,Z4644⟩,⟨⟨(R u79 Z748 79),Z7162,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 Z2223 108),(R u127 Z3257 127),(R Z4864 u100 100)⟩,⟨⟨Z1089,Z7596,Z1089,Z1089⟩,(R u63 (R u15 Z2421 15) 63),Z3860,Z5350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1185,Z7746,Z1185,Z1185⟩,(R u113 Z2534 113),Z3992⟩,⟨⟨(R u79 Z335 79),(R Z6819 u92 92),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2803 u102 102),Z4342⟩,⟨⟨(R Z590 u44 44),Z7014,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u40 Z2036 40),(R u127 Z3063 127),Z4724⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7218,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2319,Z3352,Z4937⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5669 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 Z1298 26),Z7813,(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2573 113),Z4064⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z6891,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1817,Z2859,Z4456⟩,⟨⟨(R u79 Z658 79),(R Z7070 u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2112,(R u127 Z3153 127),Z4760⟩,⟨⟨Z969,(R Z7411 u92 92),Z969,Z969⟩,(R u38 Z2357 38),Z3566,Z4999⟩⟩,⟨⟨⟨Z178,Z5867,Z178,Z178⟩,(R (R Z1390 u92 92) u95 95),(R u113 Z2636 113),Z4140⟩,⟨⟨(R u26 Z475 26),Z6943,(R u26 Z475 26),(R u26 Z475 26)⟩,(R u40 (R u38 Z1925 38) 40),(R u113 Z2947 113),(R Z4572 u100 100)⟩,⟨⟨(R u94 Z716 94),(R Z7115 u92 92),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u108 Z2166 108),(R u94 Z3221 94),Z4808⟩,⟨⟨Z1071,(R Z7523 u88 88),Z1071,Z1071⟩,Z2381,Z3735,Z5101⟩⟩,⟨⟨⟨(R u38 Z262 38),Z6742,(R u38 Z262 38),(R u38 Z262 38)⟩,(R u96 (R u94 Z1530 94) 96),(R u113 Z2743 113),Z4282⟩,⟨⟨(R u15 Z518 15),(R Z6979 u92 92),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u38 Z1942 38),Z3012,Z4660⟩,⟨⟨(R u15 Z759 15),Z7171,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 Z2271 108),(R u63 Z3265 63),Z4879⟩,⟨⟨(R u94 Z1111 94),Z7631,(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R u127 (R u79 Z2447 79) 127),Z3873,(R Z5379 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5404,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 Z1122 94),(R Z7658 u92 92),(R u94 Z1122 94),(R u94 Z1122 94)⟩,(R Z2504 u104 104),Z3879⟩,⟨⟨Z285,Z6763,Z285,Z285⟩,(R u96 (R u94 Z1541 94) 96),Z2768,Z4300⟩,⟨⟨(R u79 Z545 79),Z6995,(R u79 Z545 79),(R u79 Z545 79)⟩,Z2015,(R Z3017 u90 90),Z4680⟩,⟨⟨(R u15 Z767 15),Z7192,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 Z2281 108),(R u127 Z3291 127),Z4894⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5493,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1236 26),Z7758,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u113 Z2540 113),Z4028⟩,⟨⟨(R u79 Z346 79),Z6845,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u38 Z1730 38),(R u63 Z2815 63),Z4356⟩,⟨⟨(R u108 Z609 108),Z7033,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u40 (R u38 Z2041 38) 40),(R Z3096 u44 44),Z4736⟩,⟨⟨Z864,Z7255,Z864,Z864⟩,Z2344,Z3452,Z4949⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5784 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u26 Z1309 26) u30 30),Z7842,(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,Z2593,Z4096⟩,⟨⟨(R u65 Z437 65),(R Z6903 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u40 Z1825 40),Z2886,Z4484⟩,⟨⟨(R Z692 u30 30),(R Z7089 u88 88),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2135,(R u127 Z3166 127),Z4767⟩,⟨⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R Z7433 u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92),(R (R (R u84 Z1017 84) u88 88) u92 92)⟩,(R u38 Z2362 38),Z3589,Z5039⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6719 u92 92),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u26 Z1410 26),(R u84 Z2686 84),Z4168⟩,⟨⟨Z496,(R Z6951 u88 88),Z496,Z496⟩,(R u38 Z1930 38),(R u113 Z2958 113),(R Z4584 u100 100)⟩,⟨⟨(R u15 Z731 15),Z7133,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u108 Z2177 108),(R u63 Z3247 63),Z4834⟩,⟨⟨Z1077,(R Z7545 u88 88),Z1077,Z1077⟩,(R Z2396 u102 102),Z3760,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,(R Z7686 u92 92),Z1133,Z1133⟩,(R u113 Z2527 113),Z3883⟩,⟨⟨(R Z297 u102 102),Z6790,(R Z297 u102 102),(R Z297 u102 102)⟩,(R u63 (R u15 Z1572 15) 63),Z2783,Z4312⟩,⟨⟨(R u79 Z556 79),Z7000,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z2028 u104 104),(R u127 Z3049 127),Z4700⟩,⟨⟨(R u79 Z788 79),Z7201,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 (R Z2290 u100 100) 108),(R u127 Z3295 127),Z4899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1285 u90 90),Z7767,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u49 Z2549 49),Z4044⟩,⟨⟨Z365,Z6854,Z365,Z365⟩,(R Z1762 u100 100),(R u127 Z2840 127),Z4366⟩,⟨⟨(R u15 Z622 15),Z7038,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u40 (R u38 Z2045 38) 40),(R Z3119 u92 92),Z4744⟩,⟨⟨(R Z915 u90 90),Z7289,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2349,Z3460,Z4958⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5832,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,(R u113 Z2622 113),Z4108⟩,⟨⟨(R u65 Z447 65),Z6909,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1834,(R (R Z2909 u88 88) u104 104),Z4500⟩,⟨⟨(R Z697 u30 30),Z7097,(R Z697 u30 30),(R Z697 u30 30)⟩,Z2144,(R Z3199 u30 30),Z4791⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z7464,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,(R u38 Z2366 38),Z3613,Z5055⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6728,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u94 Z1478 94),(R u49 Z2719 49),Z4184⟩,⟨⟨(R Z506 u90 90),(R Z6959 u92 92),(R Z506 u90 90),(R Z506 u90 90)⟩,(R u38 Z1934 38),(R u26 Z2978 26),Z4632⟩,⟨⟨(R u79 Z744 79),Z7146,(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2212 u44 44),(R u127 Z3251 127),Z4845⟩,⟨⟨Z1083,(R Z7566 u88 88),Z1083,Z1083⟩,(R u63 (R u15 Z2411 15) 63),Z3794,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5440,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z7740,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2531 113),Z3986⟩,⟨⟨(R u79 Z328 79),(R Z6802 u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1659,(R Z2800 u102 102),Z4324⟩,⟨⟨Z586,Z7008,Z586,Z586⟩,(R u40 (R u38 Z2033 38) 40),(R u127 Z3057 127),Z4712⟩,⟨⟨(R u79 Z793 79),(R Z7214 u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,(R u108 (R Z2294 u100 100) 108),(R u127 (R u96 Z3300 96) 127),Z4903⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5614 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z1292 26),Z7795,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u113 Z2570 113),Z4058⟩,⟨⟨Z380,Z6884,Z380,Z380⟩,(R Z1813 u100 100),(R u127 Z2849 127),Z4440⟩,⟨⟨(R u79 Z648 79),Z7050,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u40 Z2049 40),(R u63 Z3140 63),Z4753⟩,⟨⟨(R u84 Z950 84),Z7394,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u38 Z2353 38),Z3547,Z4964⟩⟩,⟨⟨⟨Z172,Z5850,Z172,Z172⟩,Z1382,(R u113 Z2633 113),Z4128⟩,⟨⟨Z455,Z6930,Z455,Z455⟩,(R Z1919 u102 102),(R u113 Z2940 113),(R Z4560 u100 100)⟩,⟨⟨(R u94 Z713 94),(R Z7108 u92 92),(R u94 Z713 94),(R u94 Z713 94)⟩,Z2156,(R u94 Z3212 94),Z4800⟩,⟨⟨Z1063,(R Z7499 u88 88),Z1063,Z1063⟩,Z2377,Z3718,Z5095⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6735,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1499 u95 95),(R u113 Z2733 113),Z4268⟩,⟨⟨(R Z510 u90 90),(R Z6972 u92 92),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u40 (R u38 Z1939 38) 40),Z2994,Z4648⟩,⟨⟨(R u79 Z750 79),Z7167,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 Z2224 108),(R u127 Z3260 127),(R Z4865 u100 100)⟩,⟨⟨Z1092,Z7604,Z1092,Z1092⟩,(R u127 (R u79 Z2437 79) 127),Z3861,Z5359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5470 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,Z7747,Z1186,Z1186⟩,(R u113 Z2535 113),Z4000⟩,⟨⟨(R u79 Z340 79),(R Z6820 u92 92),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2804 u102 102),Z4344⟩,⟨⟨(R Z591 u44 44),Z7015,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u40 Z2037 40),Z3071,Z4728⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7224,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2329,Z3433,Z4939⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5764 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u26 Z1302 26),Z7814,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u113 Z2574 113),Z4072⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z6893,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u40 Z1819 40),Z2872,Z4460⟩,⟨⟨(R u79 Z659 79),Z7080,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2113,(R u127 Z3162 127),Z4761⟩,⟨⟨(R u84 Z999 84),(R Z7424 u92 92),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2358,Z3572,(R Z5018 u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5870,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1392 u92 92) u95 95),Z2664,Z4144⟩,⟨⟨(R u26 Z478 26),Z6944,(R u26 Z478 26),(R u26 Z478 26)⟩,(R u40 (R u38 Z1926 38) 40),(R u113 Z2952 113),(R Z4574 u100 100)⟩,⟨⟨(R u94 Z717 94),(R Z7116 u92 92),(R u94 Z717 94),(R u94 Z717 94)⟩,(R u108 Z2173 108),(R u94 Z3222 94),Z4809⟩,⟨⟨Z1072,(R Z7525 u88 88),Z1072,Z1072⟩,Z2386,Z3739,(R Z5154 u100 100)⟩⟩,⟨⟨⟨(R u38 Z267 38),Z6747,(R u38 Z267 38),(R u38 Z267 38)⟩,(R u94 Z1534 94),(R u113 Z2744 113),Z4284⟩,⟨⟨(R u15 Z519 15),(R Z6980 u92 92),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u38 Z1943 38),(R Z3013 u90 90),Z4664⟩,⟨⟨(R u15 Z760 15),Z7172,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u108 Z2272 108),(R u63 Z3267 63),Z4881⟩,⟨⟨Z1112,(R Z7644 u92 92),Z1112,Z1112⟩,Z2454,Z3874,(R Z5381 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16157 ok16157)
