import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s15956 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105558754033728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 7453286337776762372134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16644907238) (lf 810743601377476654)) (node (node (lf 10035172900632860393480) (lf 122608834625572) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 55531042086981) (lf 120958627840056) (lf 55531042086981) (lf 55531042086981)) (lf 136905775456441) (lf 981891933633462330)) (node (node (lf 10478164998020239958042) (lf 1044953873624399960) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 133605361377491) (lf 134154512400466) (lf 133605361377491) (lf 133605361377491)) (lf 3490065) (lf 119859854573658)) (node (node (lf 2617548809) (lf 909834881834975244) (lf 2617548809) (lf 2617548809)) (lf 51133398294605) (lf 3482023) (lf 7379535397975390371892))) (node (node (node (lf 4630585349) (lf 1008916274136907848) (lf 4630585349) (lf 4630585349)) (node (lf 12953526453) (lf 8560262118987189125158) (lf 12953526453) (lf 12953526453)) (lf 202318730371182) (lf 95668451278894)) (node (node (lf 1286291) (lf 1099000915765919782) (lf 1286291) (lf 1286291)) (node (lf 8486430125394151096454) (lf 1098986069003108412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846119099) (lf 981891934036115520)) (node (node (lf 1826977) (lf 7969741112153366380552) (lf 1826977) (lf 1826977)) (lf 64327403610181) (lf 3457327) (lf 9150548910053085855760)) (node (node (lf 11142328850567594852390) (lf 91263491948580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1827035) (lf 3506559) (lf 9150485879449511854132))) (node (node (node (lf 11208417415) (lf 1008926169741606996) (lf 11208417415) (lf 11208417415)) (node (lf 35738222026781) (lf 945853783786094642) (lf 35738222026781) (lf 35738222026781)) (lf 2007157) (lf 98966986162228)) (node (node (lf 12282159239) (lf 1044940129259290680) (lf 12282159239) (lf 12282159239)) (node (lf 128107668906121) (lf 1098999263142838332) (lf 128107668906121) (lf 128107668906121)) (lf 2105535) (lf 117658683621452)) (node (node (lf 6510092321) (lf 107761266884616) (lf 6510092321) (lf 6510092321)) (lf 53332287348809) (lf 3178821) (lf 900805692481929244)) (node (node (lf 133603213631667) (lf 990893079265738788) (lf 133603213631667) (lf 133603213631667)) (lf 1990887) (lf 963877532305375248) (lf 9150593965840568942644))) (node (node (node (lf 111061010333835) (lf 1099000913752653832) (lf 111061010333835) (lf 111061010333835)) (node (lf 11806492703664705601568) (lf 9003056040948131495986) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16712130791) (lf 981891933365026870)) (node (node (lf 3959660571) (lf 1044943978019749958) (lf 3959660571) (lf 3959660571)) (node (lf 51132458639373) (lf 8560262135479863541828) (lf 51132458639373) (lf 51132458639373)) (lf 8657969217) (lf 113260637323342)) (node (node (lf 1466531) (lf 134148203511820) (lf 1466531) (lf 1466531)) (lf 1117015867454570696) (lf 3473755) (lf 9150548916650155622428)) (node (node (lf 64325524299813) (lf 990902974870536228) (lf 64325524299813) (lf 64325524299813)) (lf 16040927463) (lf 878307490923020316) (lf 900822185156345914)))) (node (node (node (node (lf 1335429) (lf 963875879145603136) (lf 1335429) (lf 1335429)) (node (lf 4362543159) (lf 101166210285606) (lf 4362543159) (lf 4362543159)) (lf 7181262891) (lf 864786796906020910)) (node (node (lf 9731956873) (lf 115461539381284) (lf 9731956873) (lf 9731956873)) (node (lf 13423386818) (lf 8117513249515194957880) (lf 13423386818) (lf 13423386818)) (lf 136904835801273) (lf 107214866874426)) (node (node (lf 120957017759898) (lf 828737101985054728) (lf 120957017759898) (lf 120957017759898)) (node (lf 981902380672499858) (lf 8117540285406610391122) (lf 981902380672499858) (lf 981902380672499858)) (lf 3359007) (lf 1117015865977405536)) (node (node (lf 7046750217) (lf 1098986069003108364) (lf 7046750217) (lf 7046750217)) (lf 53332555767837) (lf 3342709) (lf 7379562419573154644020))) (node (node (node (lf 1122437) (lf 9150548940839411433544) (lf 1122437) (lf 1122437)) (node (lf 1531963) (lf 12348489770) (lf 1531963) (lf 1531963)) (lf 7852679219) (lf 819754099167117364)) (node (node (lf 1482885) (lf 1004403883919212594) (lf 1482885) (lf 1482885)) (node (lf 48933166964805) (lf 990902974870536252) (lf 48933166964805) (lf 48933166964805)) (lf 2105565) (lf 107215269527616)) (node (node (lf 1237135) (lf 7969795155348894924808) (lf 1237135) (lf 1237135)) (lf 48934106587207) (lf 3424567) (lf 810733700471226396)) (node (node (lf 16040452263) (lf 4026875940) (lf 16040452263) (lf 16040452263)) (lf 53332555800609) (lf 878287698908119056) (lf 98963563315252))) (node (node (node (lf 1122313) (lf 122604673400840) (lf 1122313) (lf 1122313)) (node (lf 532543) (lf 1098976173398392882) (lf 532543) (lf 532543)) (lf 13724904574675183108148) (lf 837769597188259894)) (node (node (lf 1515671) (lf 1826876) (lf 1515671) (lf 1515671)) (node (lf 8560262138234951729288) (lf 111063828348996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2056383) (lf 123156241842252)) (node (node (lf 15100813469) (lf 7969885227341442498568) (lf 15100813469) (lf 15100813469)) (lf 66526963769429) (lf 3162439) (lf 85767544733724)) (node (node (lf 8929061900174174208146) (lf 118753161871396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1990819) (lf 89619862257680) (lf 864791189650931766))) (node (node (node (lf 1171471) (lf 122606686879780) (lf 1171471) (lf 1171471)) (node (lf 1153027620231119008) (lf 7453367412465659838520) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16577880247) (lf 107214598438966)) (node (node (lf 10537361547) (lf 1004423676739420234) (lf 10537361547) (lf 10537361547)) (node (lf 12322920488879339945998) (lf 7748542346939895201862) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2105537) (lf 117660831105108)) (node (node (lf 1368103) (lf 97860561813516) (lf 1368103) (lf 1368103)) (lf 104576584825608357357895706) (lf 3408225) (lf 810743596075876398)) (node (node (lf 16443187381) (lf 972892974139195428) (lf 16443187381) (lf 16443187381)) (lf 16040911047) (lf 107212853313564) (lf 102262098198586)))) (node (node (node (node (lf 1335431) (lf 9150593972437638709312) (lf 1335431) (lf 1335431)) (node (lf 66524816023605) (lf 1044926379994873894) (lf 66524816023605) (lf 66524816023605)) (lf 7449731119) (lf 927848737299611694)) (node (node (lf 1269907) (lf 127556167467044) (lf 1269907) (lf 1269907)) (node (lf 98531217785703672605851654) (lf 8560280143281303289912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9187586568371679461560) (lf 107215269232704)) (node (node (lf 778273) (lf 9127100424) (lf 778273) (lf 778273)) (lf 51133264076883) (lf 3260709) (lf 810727103401459728)) (node (node (lf 7046897673) (lf 14093533196) (lf 7046897673) (lf 7046897673)) (lf 14832853149) (lf 3539321) (lf 864790092018352180))) (node (node (node (lf 4764803079) (lf 123151745450060) (lf 4764803079) (lf 4764803079)) (node (lf 32439015923739) (lf 134148203708458) (lf 32439015923739) (lf 32439015923739)) (lf 16443662547) (lf 98966985867316)) (node (node (lf 5838659603) (lf 14966734898) (lf 5838659603) (lf 5838659603)) (node (lf 48933166964745) (lf 16375513148) (lf 48933166964745) (lf 48933166964745)) (lf 1056879) (lf 109964249694280)) (node (node (lf 1826959) (lf 7969822176946659196936) (lf 1826959) (lf 1826959)) (lf 8191327264458147414166) (lf 3277117) (lf 819740899189112860)) (node (node (lf 1433745) (lf 11945787428) (lf 1433745) (lf 1433745)) (lf 12987084341976450695200) (lf 878301992559493136) (lf 963869282075836468))) (node (node (node (lf 13490004103) (lf 860288693024784392) (lf 13490004103) (lf 13490004103)) (node (lf 1581247) (lf 9002893911361545863218) (lf 1581247) (lf 1581247)) (lf 136355885498548) (lf 100066497495094)) (node (node (lf 1515681) (lf 1004413780731969604) (lf 1515681) (lf 1515681)) (node (lf 50033081294923) (lf 118760409858116) (lf 50033081294923) (lf 50033081294923)) (lf 1958111) (lf 136350381572172)) (node (node (lf 12953329809) (lf 7969939270536971042824) (lf 12953329809) (lf 12953329809)) (lf 15101272279) (lf 3457359) (lf 1116978477548535836)) (node (node (lf 31339638579237) (lf 909834881834975268) (lf 31339638579237) (lf 31339638579237)) (lf 7047258149) (lf 783715955829489692) (lf 8265042165009354391606))) (node (node (node (lf 9731956875) (lf 122607492284452) (lf 9731956875) (lf 9731956875)) (node (lf 614467) (lf 8117450199120411656248) (lf 614467) (lf 614467)) (lf 2039929) (lf 900827140340645946)) (node (node (lf 14698111123) (lf 14497079384) (lf 14698111123) (lf 14698111123)) (node (lf 1071978770998051014) (lf 115462277578826) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3187075) (lf 136352529055828)) (node (node (lf 127005875364007) (lf 990893079265738764) (lf 127005875364007) (lf 127005875364007)) (lf 8191345281055680184474) (lf 3514795) (lf 8265042160611307880494)) (node (node (lf 93696104730989123407855654) (lf 1098997064119549988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15503777959) (lf 963877533110681628) (lf 1116994970223018042)))) (node (node (node (node (lf 1597579) (lf 109958679593032) (lf 1597579) (lf 1597579)) (node (lf 12416639157) (lf 9002893904764476096550) (lf 12416639157) (lf 12416639157)) (lf 131407076245678) (lf 981880387217866798)) (node (node (lf 14161207443) (lf 122606687060006) (lf 14161207443) (lf 14161207443)) (node (lf 127008023060679) (lf 945863679390810172) (lf 127008023060679) (lf 127008023060679)) (lf 2056435) (lf 107215269298240)) (node (node (lf 1319067) (lf 6567788562548890320904) (lf 1319067) (lf 1319067)) (lf 64327672045651) (lf 3162411) (lf 963849490866536464)) (node (node (lf 10994736881380117200906) (lf 990907372917112844) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 778331) (lf 3359103) (lf 900818887158333492))) (node (node (node (lf 11208302727) (lf 1117015860944044108) (lf 11208302727) (lf 11208302727)) (node (lf 137451705688242) (lf 828760191998033970) (lf 137451705688242) (lf 137451705688242)) (lf 16846315731) (lf 963877534721294388)) (node (node (lf 1499287) (lf 12819300408) (lf 1499287) (lf 1499287)) (node (lf 57729259970569) (lf 1098993765584617532) (lf 57729259970569) (lf 57729259970569)) (lf 2105595) (lf 109964249923656)) (node (node (lf 4362346525) (lf 972852292208787464) (lf 4362346525) (lf 4362346525)) (lf 1777753) (lf 3473729) (lf 864776895999770652)) (node (node (lf 32439284441139) (lf 101159096746020) (lf 32439284441139) (lf 32439284441139)) (lf 9445746397716005191840) (lf 89619861962768) (lf 1116991671688134708))) (node (node (node (lf 900799099506311300) (lf 909832137216704520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581121) (lf 134152364916786) (lf 1581121) (lf 1581121)) (lf 7986896951) (lf 107214598209590)) (node (node (lf 1777849) (lf 1004421477313478724) (lf 1777849) (lf 1777849)) (node (lf 119860392116362) (lf 7969939303522319876164) (lf 119860392116362) (lf 119860392116362)) (lf 8658034801) (lf 981897979403911246)) (node (node (lf 303139) (lf 8560280116893024223240) (lf 303139) (lf 303139)) (lf 136904298930377) (lf 3424599) (lf 1008892084881096732)) (node (node (lf 64324987412517) (lf 1098986069003108388) (lf 64324987412517) (lf 64324987412517)) (lf 1892455) (lf 819744752848519196) (lf 9150593966940080570422))) (node (node (node (lf 11745222795) (lf 14965768228) (lf 11745222795) (lf 11745222795)) (node (lf 1663171) (lf 111063023042616) (lf 1663171) (lf 1663171)) (lf 66527500640313) (lf 927848738104918074)) (node (node (lf 8043618171440365453450) (lf 16376389748) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8781650092016033906830) (lf 8117513259410799607882) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3178765) (lf 1117010368419266646)) (node (node (lf 1035923583015338118) (lf 491532) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1810525) (lf 3285391) (lf 819754093328646196)) (node (node (lf 7010591510958326464662) (lf 91263491981350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7584161865) (lf 89620667564060) (lf 900825484228100160))))) (node (node (node (node (node (lf 1106053) (lf 1008911876090331200) (lf 1106053) (lf 1106053)) (node (lf 1515577) (lf 97867675353126) (lf 1515577) (lf 1515577)) (lf 15638249672) (lf 819750800632234030)) (node (node (lf 1224996691971784716) (lf 122609103093796) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 97926681079912863791333380) (lf 127555697705016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141303956283577) (lf 1008908582051905594)) (node (node (lf 85837127663781805736280076) (lf 1098997069152944216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 133605092909203) (lf 120960775323736) (lf 133605092909203) (lf 133605092909203)) (lf 3522833) (lf 1117012567442522202)) (node (node (lf 7046750245) (lf 13153894412) (lf 7046750245) (lf 7046750245)) (lf 51133398294557) (lf 3506545) (lf 8264979113515059462196))) (node (node (node (lf 2483134469) (lf 109958679658568) (lf 2483134469) (lf 2483134469)) (node (lf 16711622837) (lf 8560280133385698639910) (lf 16711622837) (lf 16711622837)) (lf 1657395039200723048) (lf 107214061568046)) (node (node (lf 1482899) (lf 122608700391466) (lf 1482899) (lf 1482899)) (node (lf 8486466154191170060422) (lf 909835981346619452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056437) (lf 1008911880586788928)) (node (node (lf 1269911) (lf 8117315064743311228936) (lf 1269911) (lf 1269911)) (lf 64327672045637) (lf 3506479) (lf 9150593946049359642640)) (node (node (lf 11142328850567594852366) (lf 11140382756) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1827031) (lf 109964249595939) (lf 98961684267060))) (node (node (node (lf 13355901063) (lf 123152819290196) (lf 13355901063) (lf 13355901063)) (node (lf 33539064504349) (lf 972875381952970802) (lf 33539064504349) (lf 33539064504349)) (lf 66528306045013) (lf 107214464221236)) (node (node (lf 14429642887) (lf 1098983324787834936) (lf 14429642887) (lf 14429642887)) (node (lf 1044953874296258756) (lf 1099005860212703292) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2056439) (lf 117660831105100)) (node (node (lf 1319069) (lf 7748515291257270468616) (lf 1319069) (lf 1319069)) (lf 66526963769431) (lf 3195205) (lf 900805693018800156)) (node (node (lf 6863008549520194945170) (lf 1044936275599491108) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892547) (lf 981891930814890000) (lf 1116991671688364084))) (node (node (node (lf 15944059559947) (lf 14965571596) (lf 15944059559947) (lf 15944059559947)) (node (lf 11806492703664705568800) (lf 12348522552) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16712130775) (lf 1008906383028650038)) (node (node (lf 6107144219) (lf 14966931530) (lf 6107144219) (lf 6107144219)) (node (lf 1495245658989871172) (lf 9002983993249698086980) (lf 1495245658989871172) (lf 1495245658989871172)) (lf 8657838145) (lf 113262784806990)) (node (node (lf 3557072901) (lf 91263491948556) (lf 3557072901) (lf 3557072901)) (lf 51133398278219) (lf 3490139) (lf 9150593952646429409308)) (node (node (lf 12416622771) (lf 14496235556) (lf 12416622771) (lf 12416622771)) (lf 16577798375) (lf 900809546141335580) (lf 8265042167208377647162)))) (node (node (node (node (lf 1597573) (lf 1008911876090396736) (lf 1597573) (lf 1597573)) (node (lf 66524816023607) (lf 882796790993616934) (lf 66524816023607) (lf 66524816023607)) (lf 1957999) (lf 878307492130979886)) (node (node (lf 87970662170760) (lf 122609640030244) (lf 87970662170760) (lf 87970662170760)) (node (lf 109964384813188) (lf 9002956965054864048184) (lf 109964384813188) (lf 109964384813188)) (lf 9445854497302812360920) (lf 1116994973108994106)) (node (node (lf 270363) (lf 747672307484622856) (lf 270363) (lf 270363)) (node (lf 1089988771729391762) (lf 9002984000946279481426) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3490079) (lf 136352529055856)) (node (node (lf 3825508361) (lf 13556596748) (lf 3825508361) (lf 3825508361)) (lf 53332555702301) (lf 3252619) (lf 864790089602433076))) (node (node (node (lf 13221568645) (lf 9150593976835685220424) (lf 13221568645) (lf 13221568645)) (node (lf 33539064487979) (lf 107756703416362) (lf 33539064487979) (lf 33539064487979)) (lf 7718199347) (lf 837768497676632116)) (node (node (lf 98966516678788) (lf 122607492366386) (lf 98966516678788) (lf 98966516678788)) (node (lf 57729259987013) (lf 14093533244) (lf 57729259987013) (lf 57729259987013)) (lf 2007261) (lf 1116998271643877440)) (node (node (lf 1564823) (lf 828737102253850632) (lf 1564823) (lf 1564823)) (lf 47834326425623) (lf 3473719) (lf 8264952078723155656732)) (node (node (lf 16040452239) (lf 344100) (lf 16040452239) (lf 16040452239)) (lf 12987084341976450695256) (lf 810737552788455440) (lf 1116991671688069172))) (node (node (node (lf 4899086345) (lf 105012487553032) (lf 4899086345) (lf 4899086345)) (node (lf 516155) (lf 7305793456577180106802) (lf 516155) (lf 516155)) (lf 16712114419) (lf 864791194952532022)) (node (node (lf 1777815) (lf 127556167467068) (lf 1777815) (lf 1777815)) (node (lf 1044953874296258696) (lf 7748542345840383574084) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 2023663) (lf 123158389325900)) (node (node (lf 1319057) (lf 7969903241739952013320) (lf 1319057) (lf 1319057)) (lf 66526426865737) (lf 3391821) (lf 981870486714155036)) (node (node (lf 8929061901273685835922) (lf 120952453562404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1597603) (lf 107212048302096) (lf 9150449851752004452406))) (node (node (node (lf 3154255887) (lf 12818137124) (lf 3154255887) (lf 3154255887)) (node (lf 1597507) (lf 107764488110136) (lf 1597507) (lf 1597507)) (lf 16577781975) (lf 1116992774085738550)) (node (node (lf 12550643867) (lf 1044946177043005514) (lf 12550643867) (lf 12550643867)) (node (lf 12322920488879339913230) (lf 118760544075846) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17249018081) (lf 119859854393428)) (node (node (lf 3691372583) (lf 882806686598234124) (lf 3691372583) (lf 3691372583)) (lf 121510733439131) (lf 3440993) (lf 9150395804158429397038)) (node (node (lf 134152768102578) (lf 990907372917112868) (lf 134152768102578) (lf 134152768102578)) (lf 16040911015) (lf 927848736091652124) (lf 1116994970222952506)))) (node (node (node (node (lf 1597575) (lf 109956800544840) (lf 1597575) (lf 1597575)) (node (lf 8120639541) (lf 107763280150566) (lf 8120639541) (lf 8120639541)) (lf 16040911055) (lf 95668451049518)) (node (node (lf 1466515) (lf 134153237332004) (lf 1466515) (lf 1466515)) (node (lf 98531217821732469624815622) (lf 891820483057057852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9445854497302006923448) (lf 927847087293972544)) (node (node (lf 221207) (lf 972852292208590856) (lf 221207) (lf 221207)) (lf 48933972369477) (lf 3309861) (lf 9150395787665754980368)) (node (node (lf 1333122668064718856) (lf 14496235532) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 15101304989) (lf 3187075) (lf 9150449850652492824628))) (node (node (node (lf 4765048839) (lf 7516880972) (lf 4765048839) (lf 4765048839)) (node (lf 94905178124558541550665754) (lf 13153894442) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16443662515) (lf 107214463926324)) (node (node (lf 3691175943) (lf 1044940128856637490) (lf 3691175943) (lf 3691175943)) (node (lf 57729259986953) (lf 972892974139195452) (lf 57729259986953) (lf 57729259986953)) (lf 1007727) (lf 963880284506996808)) (node (node (lf 8191210140627507527822) (lf 8117396129536604045320) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9076798002144061571222) (lf 3350935) (lf 8264979100320919928860)) (node (node (lf 1581201) (lf 972875381952888868) (lf 1581201) (lf 1581201)) (lf 12987084341976450662432) (lf 837759150552727568) (lf 981883680853753908))) (node (node (node (lf 9731907717) (lf 105012487749640) (lf 9731907717) (lf 9731907717)) (node (lf 1564859) (lf 8117477217419641045042) (lf 1564859) (lf 1564859)) (lf 2023543) (lf 107214598144054)) (node (node (lf 1777825) (lf 13154902084) (lf 1777825) (lf 1777825)) (node (lf 50033081278475) (lf 120959433146436) (lf 50033081278475) (lf 50033081278475)) (lf 1958079) (lf 136352529055820)) (node (node (lf 15100813457) (lf 8117513223126915891208) (lf 15100813457) (lf 15100813457)) (lf 136903762043081) (lf 3424597) (lf 927827290783072284)) (node (node (lf 64325255864371) (lf 13153894436) (lf 64325255864371) (lf 64325255864371)) (lf 7852564549) (lf 878297595318222876) (lf 9150485880549023481910))) (node (node (node (lf 9731956871) (lf 105015708942372) (lf 9731956871) (lf 9731956871)) (node (lf 680003) (lf 8560172056890246201400) (lf 680003) (lf 680003)) (lf 66528306077785) (lf 102265520750650)) (node (node (lf 12550627467) (lf 14967046232) (lf 12550627467) (lf 12550627467)) (node (lf 999912930287337614) (lf 118760812511306) (lf 999912930287337614) (lf 999912930287337614)) (lf 3293443) (lf 981902379597906006)) (node (node (lf 127005338427527) (lf 1044936275599491084) (lf 127005338427527) (lf 127005338427527)) (lf 9224371956933029675162) (lf 3539297) (lf 6863008549512073887796)) (node (node (lf 93696104730989123407855638) (lf 1044956066809085988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1908841) (lf 981891931620196380) (lf 9150548933142830039098)))) (node (node (node (node (lf 1335443) (lf 1117002666804346952) (lf 1335443) (lf 1335443)) (node (lf 12953526455) (lf 127554489745446) (lf 12953526455) (lf 12953526455)) (lf 1657395039200723048) (lf 981891932828155950)) (node (node (lf 12013756563) (lf 1004410480183771174) (lf 12013756563) (lf 12013756563)) (node (lf 118210990497927) (lf 972885277557686332) (lf 118210990497927) (lf 118210990497927)) (lf 2056411) (lf 963875884313002048)) (node (node (lf 1319063) (lf 6789149491433807593480) (lf 1319063) (lf 1319063)) (lf 64327135158341) (lf 3244331) (lf 1008885487811330064)) (node (node (lf 1433647) (lf 1098993765584617484) (lf 1433647) (lf 1433647)) (lf 778327) (lf 3383707) (lf 7896107282434980642868))) (node (node (node (lf 13355786375) (lf 136347495825484) (lf 13355786375) (lf 13355786375)) (node (lf 1126004372998078618) (lf 101167015591986) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16846315699) (lf 981891933230809140)) (node (node (lf 1761431) (lf 14966784056) (lf 1761431) (lf 1761431)) (node (lf 57730333745161) (lf 990910671452045372) (lf 57730333745161) (lf 57730333745161)) (lf 2105591) (lf 1117002671837872200)) (node (node (lf 6509830173) (lf 990866690986704904) (lf 6509830173) (lf 6509830173)) (lf 53332287348821) (lf 3506497) (lf 8265006121918684200988)) (node (node (lf 92487031319405306755432466) (lf 882806686598234148) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1153045214564941984) (lf 107212048007184) (lf 8265105214304626065460))) (node (node (node (lf 5033517067) (lf 14966390792) (lf 5033517067) (lf 5033517067)) (node (lf 70922862567457) (lf 8117540267814424346674) (lf 70922862567457) (lf 70922862567457)) (lf 7986798647) (lf 963870386754863158)) (node (node (lf 14564139145) (lf 1044942878508122180) (lf 14564139145) (lf 14564139145)) (node (lf 51132458688581) (lf 8117513256112264724548) (lf 51132458688581) (lf 51132458688581)) (lf 8658034785) (lf 981897981551394894)) (node (node (lf 352291) (lf 101158828146700) (lf 352291) (lf 352291)) (lf 15101272265) (lf 3539287) (lf 85769423847452)) (node (node (lf 33538930286629) (lf 13288128548) (lf 33538930286629) (lf 33538930286629)) (lf 7047274567) (lf 878301993364799516) (lf 864793388674187322))) (node (node (node (lf 11745222791) (lf 107764957872164) (lf 11745222791) (lf 11745222791)) (node (lf 1728707) (lf 8117477220718175928376) (lf 1728707) (lf 1728707)) (lf 113643749955258445950943320) (lf 102265520816186)) (node (node (lf 1286173) (lf 1004421478253002834) (lf 1286173) (lf 1286173)) (node (lf 1728595) (lf 9002956974950468698186) (lf 1728595) (lf 1728595)) (lf 3244301) (lf 1008926174237950042)) (node (node (lf 1035927981061849222) (lf 115454224334860) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 53332555817045) (lf 3375473) (lf 819754093865517108)) (node (node (lf 9076653869361651925158) (lf 11140415526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8121032777) (lf 107212853608476) (lf 7896107289032050409536))))) (node (node (node (node (node (lf 1138821) (lf 105560633081920) (lf 1138821) (lf 1138821)) (node (lf 35737953558581) (lf 8560090982201348735014) (lf 35737953558581) (lf 35737953558581)) (lf 136355080093896) (lf 878301994572759086)) (node (node (lf 1224996691971784712) (lf 1564708) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 97926681115941660810297348) (lf 134152767569976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136905641238713) (lf 1008913531397734458)) (node (node (lf 14832345243) (lf 1099000919121363032) (lf 14832345243) (lf 14832345243)) (node (lf 133605361344659) (lf 127557845188696) (lf 133605361344659) (lf 133605361344659)) (lf 3391773) (lf 123156241973344)) (node (node (lf 3825524745) (lf 945863679390810124) (lf 3825524745) (lf 3825524745)) (lf 51133398229021) (lf 3539313) (lf 837768494254080052))) (node (node (node (lf 4630618117) (lf 1117002666804412488) (lf 4630618117) (lf 4630618117)) (node (lf 16711688377) (lf 97860561813546) (lf 16711688377) (lf 16711688377)) (lf 202318730371176) (lf 1116988376039227438)) (node (node (lf 1286277) (lf 127556167467050) (lf 1286277) (lf 1286277)) (node (lf 8486466157489704943750) (lf 945866977925742652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056413) (lf 1008913531800387648)) (node (node (lf 1269903) (lf 8560036922513145774088) (lf 1269903) (lf 1269903)) (lf 12544200349672429731908) (lf 3162419) (lf 7084360458003596869660)) (node (node (lf 11142328850567594819598) (lf 972868784883023908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1827023) (lf 13086851107) (lf 981883680853688372))) (node (node (node (lf 13356032135) (lf 1117015860944044116) (lf 13356032135) (lf 13356032135)) (node (lf 35738221977629) (lf 990889780730888242) (lf 35738221977629) (lf 35738221977629)) (lf 66528305913909) (lf 1116991674574110772)) (node (node (lf 14429905047) (lf 1099000916973879352) (lf 14429905047) (lf 14429905047)) (node (lf 972888033719779464) (lf 108864805060676) (lf 972888033719779464) (lf 972888033719779464)) (lf 2056431) (lf 119857706909772)) (node (node (lf 10805813393) (lf 7969876220142187741192) (lf 10805813393) (lf 10805813393)) (lf 66526426882121) (lf 3293509) (lf 8043681221830785957916)) (node (node (lf 8929061901273753084066) (lf 1098979471933243428) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1892515) (lf 1008895936393117712) (lf 7379562420672666271798))) (node (node (node (lf 42333143965709) (lf 122607894986764) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953526433) (lf 1044936275599523896) (lf 12953526433) (lf 12953526433)) (lf 16712130743) (lf 1008913531129298998)) (node (node (lf 6107389979) (lf 1004418179181199434) (lf 6107389979) (lf 6107389979)) (node (lf 1695823) (lf 9003002007648207601732) (lf 1695823) (lf 1695823)) (lf 2105593) (lf 1117005968225271886)) (node (node (lf 6778429477) (lf 11140382732) (lf 6778429477) (lf 6778429477)) (lf 104575551798932480008470554) (lf 3318163) (lf 7379508373079091216430)) (node (node (lf 134702591025331) (lf 15570108452) (lf 134702591025331) (lf 134702591025331)) (lf 15638257863) (lf 900827138327379996) (lf 102260219150394)))) (node (node (node (node (lf 1138823) (lf 1116998268757901376) (lf 1138823) (lf 1138823)) (node (lf 8120639543) (lf 11140562982) (lf 8120639543) (lf 8120639543)) (lf 7584211023) (lf 95668450983982)) (node (node (lf 5570453523) (lf 118760074313764) (lf 5570453523) (lf 5570453523)) (node (lf 13222035588) (lf 8560262128882793775160) (lf 13222035588) (lf 13222035588)) (lf 9445854497302812360888) (lf 900827140743299136)) (node (node (lf 270359) (lf 828737101985251336) (lf 270359) (lf 270359)) (node (lf 1089990970752647314) (lf 9003002015344788996178) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3178789) (lf 7379508356586416799760)) (node (node (lf 7046897701) (lf 945866977925742604) (lf 7046897701) (lf 7046897701)) (lf 51132995575837) (lf 3424633) (lf 864790090139303988))) (node (node (node (lf 1613957) (lf 117653516222540) (lf 1613957) (lf 1613957)) (node (lf 33539064422427) (lf 118753161871402) (lf 33539064422427) (lf 33539064422427)) (lf 16577896691) (lf 864790095440904244)) (node (node (lf 1237015) (lf 882810542271004722) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 14764703804) (lf 40136939708425) (lf 40136939708425)) (lf 140754267570396) (lf 1116999922857476160)) (node (node (lf 1826967) (lf 7231952413996934955016) (lf 1826967) (lf 1826967)) (lf 103367511432038939215151126) (lf 3522871) (lf 810733702350274588)) (node (node (lf 1071961176664227982) (lf 828760191729549348) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12986944728738600517664) (lf 878300893047848976) (lf 927840484922605620))) (node (node (node (lf 9740205138888510980100) (lf 105012487602184) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 516151) (lf 107764085456946) (lf 516151) (lf 516151)) (lf 16443662517) (lf 878307492667850806)) (node (node (lf 14563860617) (lf 134155384815676) (lf 14563860617) (lf 14563860617)) (node (lf 1044953874296242312) (lf 7969903274725300846660) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2023647) (lf 10939662412)) (node (node (lf 1581217) (lf 118756383326216) (lf 1581217) (lf 1581217)) (lf 66526963769417) (lf 3359055) (lf 1008892084881031196)) (node (node (lf 1482805) (lf 127550328635428) (lf 1482805) (lf 1482805)) (lf 133056343589026) (lf 1116982327450206224) (lf 900819986669961270))) (node (node (node (lf 5301739535) (lf 14965620772) (lf 5301739535) (lf 5301739535)) (node (lf 565315) (lf 7748515317645549535288) (lf 565315) (lf 565315)) (lf 16577781943) (lf 864793393975787578)) (node (node (lf 14698127515) (lf 1099000918181838922) (lf 14698127515) (lf 14698127515)) (node (lf 131405532717255) (lf 127556637229126) (lf 131405532717255) (lf 131405532717255)) (lf 17248821441) (lf 123158389325908)) (node (node (lf 3154436103) (lf 12348489740) (lf 3154436103) (lf 3154436103)) (lf 120410684874907) (lf 3473761) (lf 7379562416274619760686)) (node (node (lf 30239992635415) (lf 990910671452045348) (lf 30239992635415) (lf 30239992635415)) (lf 16577781959) (lf 89620667334684) (lf 963872580610719802)))) (node (node (node (node (lf 1204363) (lf 981894675969966152) (lf 1204363) (lf 1204363)) (node (lf 8120705081) (lf 7748515307749944885286) (lf 8120705081) (lf 8120705081)) (lf 16040911023) (lf 107214061338670)) (node (node (lf 1728659) (lf 134155384815652) (lf 1728659) (lf 1728659)) (node (lf 118211393167559) (lf 909834881834975292) (lf 118211393167559) (lf 118211393167559)) (lf 9445854496202495295672) (lf 927848738507571264)) (node (node (lf 221199) (lf 990866690986508296) (lf 221199) (lf 221199)) (lf 64327403610195) (lf 3326245) (lf 8265006115321614434320)) (node (node (lf 32438747488267) (lf 14764703756) (lf 32438747488267) (lf 32438747488267)) (lf 123160135155868) (lf 3219847) (lf 900818886621462580))) (node (node (node (lf 9597689991) (lf 136347495596108) (lf 9597689991) (lf 9597689991)) (node (lf 138001260109979) (lf 15570108458) (lf 138001260109979) (lf 138001260109979)) (lf 16577880275) (lf 927840490224205876)) (node (node (lf 5838659591) (lf 122607895019576) (lf 5838659591) (lf 5838659591)) (node (lf 57730333745221) (lf 990907372917112892) (lf 57730333745221) (lf 57730333745221)) (lf 974959) (lf 981894683016511560)) (node (node (lf 1318945) (lf 8560117987306438590472) (lf 1318945) (lf 1318945)) (lf 9076798002144061472918) (lf 3375425) (lf 837755300114546716)) (node (node (lf 12886327440) (lf 990889780730806308) (lf 12886327440) (lf 12886327440)) (lf 1153045214564942040) (lf 864780748316999696) (lf 1008905279020630068))) (node (node (node (lf 13490004101) (lf 882810539452432392) (lf 13490004101) (lf 13490004101)) (node (lf 1564855) (lf 118759201898546) (lf 1564855) (lf 1564855)) (lf 8121147479) (lf 927841589735833654)) (node (node (lf 1515657) (lf 14966882372) (lf 1515657) (lf 1515657)) (node (lf 119860593516738) (lf 127556503011396) (lf 119860593516738) (lf 119860593516738)) (lf 9445859000902036996286) (lf 113262784577614)) (node (node (lf 15101075617) (lf 8117540244724680163336) (lf 15101075617) (lf 15101075617)) (lf 14564384969) (lf 3359063) (lf 963856087936303132)) (node (node (lf 33538661834789) (lf 945863679390810148) (lf 33538661834789) (lf 33538661834789)) (lf 7852564517) (lf 810737553593761820) (lf 1116992771199696950))) (node (node (node (lf 11745239183) (lf 122607894986788) (lf 11745239183) (lf 11745239183)) (node (lf 1614019) (lf 9002893914660080746552) (lf 1614019) (lf 1614019)) (lf 66528306077753) (lf 107214866579514)) (node (node (lf 14698111115) (lf 14967079004) (lf 14698111115) (lf 14698111115)) (node (lf 1071978770998050958) (lf 120959835799626) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3482023) (lf 1008923977362178134)) (node (node (lf 819750800901554310) (lf 1098979471933243404) (lf 819750800901554310) (lf 819750800901554310)) (lf 9224371956933029609626) (lf 3162467) (lf 7084369478396991160372)) (node (node (lf 101717107957927) (lf 1098999263142838308) (lf 101717107957927) (lf 101717107957927)) (lf 66528037642313) (lf 1008895937198424092) (lf 9150593969139103825978)))) (node (node (node (node (lf 1597587) (lf 963880277192114248) (lf 1597587) (lf 1597587)) (node (lf 136902151184567) (lf 8117513239619590307878) (lf 136902151184567) (lf 136902151184567)) (lf 1657395039200723048) (lf 1008901984982138926)) (node (node (lf 14161240211) (lf 12819152934) (lf 14161240211) (lf 14161240211)) (node (lf 8486466157489772093634) (lf 990899676335603772) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056379) (lf 963877535526600768)) (node (node (lf 1319055) (lf 747672308961034248) (lf 1319055) (lf 1319055)) (lf 51133264076869) (lf 3359023) (lf 1116971880478834704)) (node (node (lf 25841409253391) (lf 990910671452045324) (lf 25841409253391) (lf 25841409253391)) (lf 778319) (lf 3408255) (lf 8265042163909842763828))) (node (node (node (lf 11208351879) (lf 1008923970718318676) (lf 11208351879) (lf 11208351879)) (node (lf 137451705688218) (lf 9002839868166017318962) (lf 137451705688218) (lf 137451705688218)) (lf 16309182643) (lf 1008905283517022260)) (node (node (lf 12282159251) (lf 945860937456959544) (lf 12282159251) (lf 12282159251)) (node (lf 128106595147913) (lf 1044953867785797692) (lf 128106595147913) (lf 128106595147913)) (lf 2105583) (lf 113262784528460)) (node (node (lf 4362346513) (lf 1044909887320457224) (lf 4362346513) (lf 4362346513)) (lf 48934106603593) (lf 3522881) (lf 864776897878818844)) (node (node (lf 102816619602099) (lf 12348489764) (lf 102816619602099) (lf 102816619602099)) (lf 1153045214564909216) (lf 927831143100301328) (lf 8265123228703135580212))) (node (node (node (lf 13624270987) (lf 1044940126038065160) (lf 13624270987) (lf 13624270987)) (node (lf 11806492703664705601592) (lf 9002983983354093436978) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7986667575) (lf 963877534855512118)) (node (node (lf 972878685320429704) (lf 1099000917779185732) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 42336231399437) (lf 9002956971651933814852) (lf 42336231399437) (lf 42336231399437)) (lf 8658034753) (lf 1008919577168183374)) (node (node (lf 417827) (lf 4026826764) (lf 417827) (lf 417827)) (lf 16711950553) (lf 3359067) (lf 1116978477548601372)) (node (node (lf 64325524332597) (lf 13556596772) (lf 64325524332597) (lf 64325524332597)) (lf 7047274535) (lf 837759151358033948) (lf 8265006138411358617658))) (node (node (node (lf 13892968591) (lf 122608700391460) (lf 13892968591) (lf 13892968591)) (node (lf 1613893) (lf 115461069619256) (lf 1613893) (lf 1613893)) (lf 113643749955258445950812216) (lf 107214866645050)) (node (node (lf 51131384569869) (lf 1044950575089516626) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033618231379) (lf 8117540281008563880010) (lf 50033618231379) (lf 50033618231379)) (lf 3375377) (lf 1008926176385433690)) (node (node (lf 8486322024707295297670) (lf 127550328635404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 53332555817037) (lf 3441009) (lf 9150404814656219037748)) (node (node (lf 9076653869361651925142) (lf 1044926379994726438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 136904835915977) (lf 1116982328255512604) (lf 8265042170506912530496))))) (node (node (node (node (node (lf 1204357) (lf 1116998268757835840) (lf 1204357) (lf 1204357)) (node (lf 3825655861) (lf 9002812839971183280166) (lf 3825655861) (lf 3825655861)) (lf 16644907208) (lf 837765199141748782)) (node (node (lf 1224996691971768328) (lf 1826852) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 97926681115943859833552900) (lf 7969939296925250109496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141303956185273) (lf 102265521045562)) (node (node (lf 14832378013) (lf 1099005865245966440) (lf 14832378013) (lf 14832378013)) (node (lf 1089990970954113218) (lf 134154915053656) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3490077) (lf 123158389456992)) (node (node (lf 7046897703) (lf 972885277557686284) (lf 7046897703) (lf 7046897703)) (lf 53332555767885) (lf 3309941) (lf 9150422829054728552500))) (node (node (node (lf 4630814725) (lf 8265105225299742343240) (lf 4630814725) (lf 4630814725)) (node (lf 1116998273120780468) (lf 101159096746026) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7852679251) (lf 1116999921649516590)) (node (node (lf 1482909) (lf 860288695843356722) (lf 1482909) (lf 1482909)) (node (lf 1646665) (lf 972888576092618812) (lf 1646665) (lf 1646665)) (lf 2105589) (lf 105564055928896)) (node (node (lf 1826971) (lf 74770817564680) (lf 1826971) (lf 1826971)) (lf 12544308438262711230546) (lf 3227955) (lf 810733699934355484)) (node (node (lf 11745419407) (lf 990883183660941348) (lf 11745419407) (lf 11745419407)) (lf 1843297) (lf 734172510832263184) (lf 1008905279020564532))) (node (node (node (lf 7305658333200028598407) (lf 136347495825492) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1423172670715281460) (lf 1044932977064640562) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 112434528969722038816768052) (lf 1116999922052169780)) (node (node (lf 1237129) (lf 107764957872188) (lf 1237129) (lf 1237129)) (node (lf 1044945627757707400) (lf 9002902928456405270596) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2056415) (lf 119859854393420)) (node (node (lf 12953329821) (lf 108860778528776) (lf 12953329821) (lf 12953329821)) (lf 53332287332425) (lf 3342661) (lf 8265042150715703230492)) (node (node (lf 8929043885775664726162) (lf 491556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990851) (lf 1008913528579162128) (lf 864791189114060854))) (node (node (node (lf 9887580933094851559428) (lf 127558314950668) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 17248559289) (lf 1098979471933276216) (lf 17248559289) (lf 17248559289)) (lf 16577880279) (lf 100066497790006)) (node (node (lf 10537361555) (lf 1004421477716131914) (lf 10537361555) (lf 10537361555)) (node (lf 12322920488879339946054) (lf 9003056050843736145988) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2105569) (lf 1117005970372755534)) (node (node (lf 10773348927598900822020) (lf 4026875916) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 104576584825608357357961242) (lf 3375457) (lf 810743595539005486)) (node (node (lf 16443154611) (lf 16375513124) (lf 16443154611) (lf 16443154611)) (lf 15638257831) (lf 89620667269148) (lf 1008908577555447866)))) (node (node (node (node (lf 1204359) (lf 9150548936441364922432) (lf 1204359) (lf 1204359)) (node (lf 4362543157) (lf 990883183661121574) (lf 4362543157) (lf 4362543157)) (lf 7584210991) (lf 107214061273134)) (node (node (lf 1237139) (lf 120959097602084) (lf 1237139) (lf 1237139)) (node (lf 47834058006599) (lf 9002983986652628320312) (lf 47834058006599) (lf 47834058006599)) (lf 9445854497302812229816) (lf 105564055633984)) (node (node (lf 270351) (lf 74770817515528) (lf 270351) (lf 270351)) (node (lf 8929206034056095482002) (lf 9003002018643323879512) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3227941) (lf 810727102864588816)) (node (node (lf 7046733833) (lf 972888576092618764) (lf 7046733833) (lf 7046733833)) (lf 15101305051) (lf 3449251) (lf 8265006135112823734324))) (node (node (node (lf 1105927) (lf 119852807913548) (lf 1105927) (lf 1105927)) (node (lf 67624059232299) (lf 127550328635434) (lf 67624059232299) (lf 67624059232299)) (lf 16846332147) (lf 900827139937992756)) (node (node (lf 3691175955) (lf 1004410480989077554) (lf 3691175955) (lf 3691175955)) (node (lf 57730333745223) (lf 15570108476) (lf 57730333745223) (lf 57730333745223)) (lf 1056891) (lf 109964249628744)) (node (node (lf 1564815) (lf 101164197019656) (lf 1564815) (lf 1564815)) (lf 9076798002144061571270) (lf 3359035) (lf 9150395794262824747036)) (node (node (lf 1581231) (lf 97860561813540) (lf 1581231) (lf 1581231)) (lf 106390194929471084095537184) (lf 819744752043212816) (lf 9150512901047276126260))) (node (node (node (lf 9731907719) (lf 860285394489851912) (lf 9731907719) (lf 9731907719)) (node (lf 516143) (lf 7748515314347014651954) (lf 516143) (lf 516143)) (lf 16712114357) (lf 900827140072210486)) (node (node (lf 1319049) (lf 1004411581708681284) (lf 1319049) (lf 1319049)) (node (lf 1663051) (lf 8117477227315245695044) (lf 1663051) (lf 1663051)) (lf 2023615) (lf 13087146060)) (node (node (lf 1843361) (lf 127552476479496) (lf 1843361) (lf 1843361)) (lf 123709622509769) (lf 3408207) (lf 85769423781916)) (node (node (lf 33538930286643) (lf 134148203708452) (lf 33538930286643) (lf 33538930286643)) (lf 7047258181) (lf 1116999919636250640) (lf 7896107283534492270646))) (node (node (node (lf 5301985295) (lf 105015306240036) (lf 5301985295) (lf 5301985295)) (node (lf 581699) (lf 7969876246530466807864) (lf 581699) (lf 581699)) (lf 16577650871) (lf 878307492936286266)) (node (node (lf 12550627475) (lf 14966997074) (lf 12550627475) (lf 12550627475)) (node (lf 131405532684431) (lf 8117513257211776352326) (lf 131405532684431) (lf 131405532684431)) (lf 3162371) (lf 13087146068)) (node (node (lf 100617059360903) (lf 945857082320945164) (lf 100617059360903) (lf 100617059360903)) (lf 9224371956933029675210) (lf 3490145) (lf 900815588623450158)) (node (node (lf 93694038668630720082395158) (lf 1044953867785797668) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 16577781927) (lf 107212853379100) (lf 1008908577555513402)))) (node (node (node (node (lf 1335435) (lf 1008916274136842312) (lf 1335435) (lf 1335435)) (node (lf 106115288719541) (lf 8560172046994641551398) (lf 106115288719541) (lf 106115288719541)) (lf 16040714415) (lf 963877534318641198)) (node (node (lf 12013723795) (lf 801731999512805414) (lf 12013723795) (lf 12013723795)) (node (lf 113812943986823) (lf 13153894460) (lf 113812943986823) (lf 113812943986823)) (lf 8255135803) (lf 105564055699520)) (node (node (lf 86441664369572614215221262) (lf 1044909887320260616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 51132995625029) (lf 3424553) (lf 900799095412162576)) (node (node (lf 58827831894059) (lf 16375513100) (lf 58827831894059) (lf 58827831894059)) (lf 794719) (lf 3416479) (lf 7600959377255090946100))) (node (node (node (lf 10134560903) (lf 1008926169741606988) (lf 10134560903) (lf 10134560903)) (node (lf 104466155454618) (lf 990910671452045354) (lf 104466155454618) (lf 104466155454618)) (lf 16577880243) (lf 107214463991860)) (node (node (lf 5838921751) (lf 891817741928415288) (lf 5838921751) (lf 5838921751)) (node (lf 48933166948361) (lf 1044950569250865212) (lf 48933166948361) (lf 48933166948361)) (lf 115457138689183988937637950) (lf 1008916280780783688)) (node (node (lf 2214830097) (lf 882780298319200264) (lf 2214830097) (lf 2214830097)) (lf 9076798001593970114710) (lf 3440961) (lf 864776895462899740)) (node (node (lf 1466419) (lf 1098976173398310948) (lf 1466419) (lf 1466419)) (lf 1013431976714764448) (lf 878307490117713936) (lf 98963563380788))) (node (node (node (lf 13490069641) (lf 891817738707189768) (lf 13490069641) (lf 13490069641)) (node (lf 1564847) (lf 127555295051826) (lf 1564847) (lf 1564847)) (lf 8121147447) (lf 927848737836482614)) (node (node (lf 1777801) (lf 1004418178778546244) (lf 1777801) (lf 1777801)) (node (lf 113263322349706) (lf 134153572876356) (lf 113263322349706) (lf 113263322349706)) (lf 2105473) (lf 963883583041880142)) (node (node (lf 1335331) (lf 8560262102494514708488) (lf 1335331) (lf 1335331)) (lf 16711885015) (lf 3408215) (lf 981870486714220572)) (node (node (lf 64325524299827) (lf 972885277557686308) (lf 64325524299827) (lf 64325524299827)) (lf 6778560549) (lf 878300893853155356) (lf 1116992771199762486))) (node (node (node (lf 13892722831) (lf 12818284580) (lf 13892722831) (lf 13892722831)) (node (lf 1630403) (lf 108863999754296) (lf 1630403) (lf 1630403)) (lf 66528305946681) (lf 927843788759089210)) (node (node (lf 14698373275) (lf 15571083368) (lf 14698373275) (lf 14698373275)) (node (lf 1071978770998018190) (lf 134153975529546) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3211529) (lf 117660831318102)) (node (node (lf 1035927981531652258) (lf 108856349261836) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 9224371956382669815962) (lf 3309923) (lf 7379517383576880857140)) (node (node (lf 101717107957911) (lf 801731996492840998) (lf 101717107957911) (lf 101717107957911)) (lf 8121098345) (lf 1008913529384468508) (lf 900825483691229248)))) (node (node (node (node (lf 7158066364012550996100) (lf 981894675970031688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16711622839) (lf 8117540261217354580006) (lf 16711622839) (lf 16711622839)) (lf 202317723713640) (lf 1008913530592428078)) (node (node (lf 14161436819) (lf 14966636582) (lf 14161436819) (lf 14161436819)) (node (lf 7896134315035445444742) (lf 1044942872669356092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846315739) (lf 981890282822516800)) (node (node (lf 1564833) (lf 91268592222216) (lf 1564833) (lf 1564833)) (lf 64327672078421) (lf 3440943) (lf 8265105194513416765456)) (node (node (lf 61026049810471) (lf 801731996492808228) (lf 61026049810471) (lf 61026049810471)) (lf 1843423) (lf 3473791) (lf 900818889037381684))) (node (node (node (lf 13355835527) (lf 1117010363385823316) (lf 13355835527) (lf 13355835527)) (node (lf 35738222026805) (lf 11945869362) (lf 35738222026805) (lf 35738222026805)) (lf 9224480056519836713138) (lf 1008913530995081268)) (node (node (lf 14429642899) (lf 972882535221231672) (lf 14429642899) (lf 14429642899)) (node (lf 128106595131529) (lf 1098997064119550012) (lf 128106595131529) (lf 128106595131529)) (lf 2105567) (lf 13086916684)) (node (node (lf 6509830161) (lf 7305793433487435923464) (lf 6509830161) (lf 6509830161)) (lf 66526426882133) (lf 3547567) (lf 9150449837458353291292)) (node (node (lf 133602945179827) (lf 972878680487821348) (lf 133602945179827) (lf 133602945179827)) (lf 106994141370981130044981282) (lf 107212048072720) (lf 9150566944242804670516))) (node (node (node (lf 13624369291) (lf 1098983321566609416) (lf 13624369291) (lf 13624369291)) (node (lf 96718788228421268288241696) (lf 9003001997752602951730) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712130803) (lf 981884785264377910)) (node (node (lf 1269787) (lf 14966898758) (lf 1269787) (lf 1269787)) (node (lf 51132458688525) (lf 8117540277710028996676) (lf 51132458688525) (lf 51132458688525)) (lf 8657969249) (lf 1008919579315667022)) (node (node (lf 1368227) (lf 111055640756236) (lf 1368227) (lf 1368227)) (lf 16711885001) (lf 3391835) (lf 8265105201110486532124)) (node (node (lf 64325255864357) (lf 972888576092618788) (lf 64325255864357) (lf 64325255864357)) (lf 6912794663) (lf 864780749122306076) (lf 864793390553235514))) (node (node (node (lf 1187857) (lf 108864469516324) (lf 1187857) (lf 1187857)) (node (lf 46734412161093) (lf 118759604551736) (lf 46734412161093) (lf 46734412161093)) (lf 113643749955258445145505848) (lf 963877535123947578)) (node (node (lf 10478164982626875817996) (lf 1099000918718709842) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 50033618214931) (lf 127557442535506) (lf 50033618214931) (lf 50033618214931)) (lf 3457297) (lf 119857707090010)) (node (node (lf 3825524773) (lf 134148203708428) (lf 3825524773) (lf 3825524773)) (lf 53332555816989) (lf 3457393) (lf 7084387492795500675124)) (node (node (lf 9076653869361651826838) (lf 801731997163995174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 136355080093896) (lf 1116999920441557020) (lf 9150485886046581620800))))))
set_option maxRecDepth 524288 in
private def p15956 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14f629f853c8a5b14fc29645038a7e140a08bc571022d141e2b885068a6715c42b145018ae2140228ac5330a2900062b280008aef16042bf45518b021542290c5810a41154e2c785528ab3163c2ac455f8b2e157a2a5c5970a9514262cd850889e7166c279455d8b3615722aac59b0aa915362cd854c8a5f166c29745318af214c227dc58b09f50efe2c983be89df164c27744b78b3e12da2bac59d096d142e2d084b68a13166425b43bf8aea0efa282c577077d045e285811689e7142408b400189e60002277c4ef00010e6e1cb83b10ad2165c2828b8c8467092c119436787320d9a196c39b06590b9e1ce82e685d70e7417543af872e0eba1d5c39707550eb61cb83ac97470e845d14b9782822e5a5c3c253170d0a2e13a828a963b0e8458e426984a209a25b6c15f16d906661d1819896e309ec5b84b6384422d8a5cfc13f16a52cae2718b2a80b7102402d4495887a125258ac391162906b612b81ac85f30e9417c436f87420dba144c27505110b5613c82d48e3b058438e42f3874a0bca178c3a505e10bde1d282f683f709540fd41ff84aa07fa100c25504010c1e13d83068473094c11c423784a608da0bdc15f02f505de0af817682fb057c0be41c382c2070a0e3c161038d0c3e13d830e861309ec184417582be05d2151c27705450cde1d18336866b0e8c19a433387460cca0fcc25503f107f612a81fc839705840e541c582c207120e4c16103910a9613b82a4854309dc150429d84ee0a7214fc277053d0b5e13c82d685b309e416c430d84f60c32197c3a3065d0cc61d1833087730e7c1dc437787420dda1b9c3a106e50dc61d0837086eb0e841ba49b784f226da1dbc39f076d0ed61cf83b487770e7c1dd4b9984ee2e7a5c8c21f17312dde1aa8b9096d709ec5b543cb87962dda58fc3a3163d16560b08594805b00b41464bab962605ec1f382c8975301a4045417987e205e228bc58f0a2d14a62c78528974f035406c82cc974b0a142c3c5450b0d2e8e07a8b1c974300e402282c8973f01141f882a4973b058424e8499039501ee03d8079003d0a16136828497370f0c0098b3a9733095423280b903f92e5e1cb84e3075d2e4e1208b92972b126c1c884ac97270e245bc4b91817620e25c7c13904822e360708100971703d403881328aaf136c1cd8b8905fa15742af859b0b2e159c2ab8b57021a0cb25acc13b16b12de60a08b789713039424b82fd06cd2e1e24e823887670e5c1d9428b80560a2a5c2c3a3073e0d825c1c255017207e25c0c13b07120e5c26d8b5708f62dfe2b5858d8b1e16325bec39702760e241d74b7b87ce100241cc3a308d60a6419a475190721d8c1c3875090730e241c6883896f30e5c27183af165a09825bbc3c3002605ea5bac39f06b6053c27383b88477094c11d4b73861a0c1c05f835506692dc604a830c93ab275418b831113ad27564f4831d13a92dbe0e5801f01e608f25b6c03902f52dae1d083a3060d0fbe1f783eb09a91fc63ae87f104822032185c27b012a0c2a3f5c8070ea209043f5426989d209a25b4c27b06152d9e05c81fe96cb057c1f3817696c709440a682688a9301ac126840f09be2cc4211851d8a9214725b0c06b034908f6129823c96bf094c24e823c96bb03ac0844b5b882a0f320ccc0bb0665016e0ad805b033115162b2854496b315a42cb850502012c4e1f88b1296af0d241d744ed84a213b40aa826896ab13b41dd4b53872e137c1d84b51967a139426a43bd89da0ef25a7c481090e135202ec1ad00ba01f416b45258b2614921dec39f02aa0ef25a6c14b169701dc045454388960f3224ac09f061d07ce12681f2809b0084141804d092a150a595c249165505e60af8045035205e25a4c59b0a39047e08f812f825e022a5a3c397076203fc5a2c5691687165c2824b418176037259fc5490a992cf624c83cc9677057c0bc4b1382be2c4a59cc25104d12cde2428400966b038c1b44b33881e108a598c40f02d6069217ac3a500fa0bd2597c39702822cac1d88b2d8a7615be2b8856e965705041314b298172053410d80dc8b2b10f404f81c689ef03bc00f44958b2a13da248c495097612420b3c1590046059a593c15903c2059a592c15902cd2c8e006800500b12c8606780c702652c7e23780c506652c7624d837281230e7c1de408f8122023c09942f5882e0bd2534c16103ce29a258dc3a505e92c6625b84230b3215262cd857a89e313c42a4428d84ea0a3228cc5930a312c5e1ed82908a4f09d4145451b8a4e162c28d4087810e13fe2b680c38b0213fa060c0bf0186007a05ec0c1017a007a58ac49b01da0dca589c04502f5098612482608f97103c26f8399027e0ec427ac56d09ea15fc210471d83c6024c0e3471b841e084c10387ca8e331c7438d83430e3129ee53d8311063a29b253dca6f062e2a1a534c0930866071a524c11b024604224e7c9cf14e20b7453d49cf85be0b8453449c5828602e406e49b781d203b416c411d823a049408449ad86460c5c54541d3935a074c4e2497f962625fc0e781db136125fe51f81d1138d25a64b4895d03b225fa0e9c1d3139e074452449ad935a07740e781db136d299e3638a3d85fa1b0a0e9c1d303be26ba51cc3630d8d271651c89ad938a075c0f089ac938b27140ea8a3c947326e451c81d914cd2c4e51d89bd03aa298a588c14104bd) (q (ReplayFast.packedGroup 6 0x11e444680d710ee1dcc43544759122224c5f3803708e611d444680d910e504ae444812b04aa09443bf858917aa089c42e818b1181162626084cf0b1212323bfc4c1099e1dfc5ef825504a2089a3bfc4c1099e123401b8bd5031e217c23a88508257222445f888f17d6214c024877f055a063c09580d911821e04452412b8256133c19a82c912021e6c1948bd911f91e06024877311951dfe45f818f11c11dce129825504a208ac3bf87730f02082c16488ad86be00da429c8bf115a214c48148ad97aa2172429c88f17d622fc12982ab031a214c5ea885101b20b24426822b0f01223e46d826f831e09ba444c1cd10aa222443d88ad03aa231a444c1cd10aa2fb44378bef10e616245f681cd10aa21bc5f781f110e513e627784f900cd07c645f887f17aa212c018802111220aac1ed812b099e036419a888d0956223c18e82850a8213c40f8832917b222225f7c1cf10ed2fb60e68beb03aa214e5ea88cb031e214a5f5c8551166063c5ea884e8b130954128858890b3094c12a825702ea003c0e583c102ed2156129825504ae07140e183c1001e05f2137cbd510a900be45f825504ae05d45ea802f001a215c42c82d705560b941374907917e095412b83d907b605f401c885692072f5442b4003913a095412b828d000605d245fc25504ae0fc4022817c88ef22fc23b890308ea240223bc47908ee241a45fc8bf118211cc4614b6584aa095c5b242f5850e2fac2a3410185ea0402287c09f087a072a27dc4fb0a1d16265f38226857f0afc1454447888e16245f5c51516492fa62188b7097cf13042678be5891a2f7e06c848a97ab095412b803902e92ea6207842096db0c0c19b4437887610da0d2c3f3034a0b22507c07100e6007a0a4c4eb0291158e029804f003d1406280826282ab05542b147c386fa0b4457a414982920ee23e0c15301211efe09f83b28f73031419b47ab88aa11f204cc09d013204ca3d0c0eb04790bde20b807d05ed1e4e0e6864703a51e1e0a08b6c8ed703ac11b472f886611422cac50917a90dce1b980f103850dce2ca81c508760dca323c09303851916062833489ef02ec19a437184f609e41b8436781e204ca0d2c049010906860718366822b24ec5078181139503365a481a0806f04540668145036606c43c9876b0f860e4c3e08141006e0692066c7a10e5e04540d9879304821e1c24e82530f8606c43b587ab0c8e19143dc87c1073e054c27380910f7e022402980cd009e04cc07984f68f7f0454045812504791ee609c838b03491e863d5872f022a06cc0d887930ed61f0c09c84e116aa14e42bb8b3307f21e843d787c1071614123d7c4e7162d069620784e3022a093412485670ada2d242bb8b3302960fe40c387a1034a015c5d44713929e24440c1891e822b1f0c38981150f562f7c3dc87af0f0e050c5ae47b987261ee43e047af8e2604543d58bdf07261f043d787bf01da2f1a5efc3930f820de41c887bf0f5e2f4c3c347af973e159c2ae849701ca2efc2cb83690f5e2f7c3b54be38abe15a25e3c14302111df609f84df178d00de01b87aa8207098408182f58a0e14ea08ac1150f261c4c39787ab00ca25e412087870efa1eac5af80f701e61efc16c898b05ea0b443d7477d836a0456389872f026e06bc3e1876b049e01ac08a87c109da1eac032808309fa2d24598821b0ef9045638981150f552f865e082848727139c1c94bdf859e0bd25eec40f1662147421040e781ce03a400f403786f20df401b4bdb81da04225ecc43106152f5e2af854e97ab15ec2104bd381d62d7a5e3cbc7173d2f4623384d4979f0b4420882e8886f10dc26a4bcd8822068a5e5c53b0ade0eca01bc03702112f26035840f0b4104561c58065026e137c5cf856d0186020c08a858a978f15b42bb80c30ace2d24035840f166615940c48084978b09fc5644bb5814a2ed25e1c1410a092d5e5ab8420976f13845db4bc18a2a151a5dfc49705a20da205ec0bd03fd2ef62508376977702e40fe4bb9881e2ede5b7858508412ed6050801e97670f9c5d8c03916752ebe1f38b3a975b03b41ba4bab822a2e3620682e8971704940454b89829e0eda5c0c0e302012dce02b8b4c8963053c1dd442589960cd220fc4250962107a5b7c13916ab138413045018a0214ea3dcc3870f710e4e1c98b5496db138c130450589c614125b3c57708452d160818b450499161629e858496c3054c1dd4b578b060eca5aac149077500d601a8058968f09342c1c56f0b052cd62a684fc965f0f9c5b64503810a140c2114b2785ba274a58bc35b1623053c04847cb82920242282c2610a7615bc126403781da1efa01ac035006e04ca000c0010a09021e0438b9e8b43020c21085038a0616122cfc09f087a07222cec003001e02aa2cdc16116dd166613d8b728b2f0df43e5459382be2eaa2abc4550aad163e12a8b668b1704ec5a3404d84da013202ec27900b916061a48b808aff136c5ab424984922cba2bcc3a1171515c61cc8b888acb093c5b04563873e2d521d8c399166909be1378b1685270f5459342638492098a0d1c24f034509361cb83b083e309bc14941a5849e06920f7c24d03e106ee12681ee8343093c0d0415d82ba06ea29fc2491621097e124825e84bb092412e428384da0a0a143c26d050d0a46137829086cb0e641b2436987320da2174c39d05d1) (ReplayFast.packedGroup 6 0x136c22a834310b1027e04f830c837f11340df81ea89a3134c2688097113523a61e284188f2309dc3c848e594b207544f347df938e28fc0ec8ab08f2309e4474873d80ee0bca396c72d0f221f7c121873c9113137444442bb91ca0ad415d893691cb2a7c15b893c85732af454d82b912711fee4a68ad1055a2baa3c2c94d15a20ae458247358ff623941a2833f0ff11cb639a872d04821e1239ac245047e1cd2474c3c30831239e34685e5048a18ba472c7ff067a20323fdc80f0ff60d2c404447d869211f2470c1bd046e048c0fe429d853a0b0a1f0c3e10805236e00882a091b3028c0548a0e9147086445148d7860210fa468c4a10729233e1ce886f092e233a1acc3590f8108ee07581bd047507ee0af816103f5233e2af85748827104c1e648cb82c209ec21e83cc914706fc5dd447d89b611141c3847c865f0cd4451832e85572c1456882ab15d5231e4378bd710ed23065418a77055629aa23ec47d075522fe1c88bac9167031410048af816e0cb2455cb59049915f61fa857c914b0b44578441b89b2106a451c0bf061922860de823686eb0dd41b780f116d10ece26f83b2913f137c1d5489d852a106244dc09b0265226607b80ef061913fe06281fe810313fc0404893837228fa447c04102f522362cf82009117011459d488984be09bc23f48838552276a2bec4d90af9220604981c690b321641d9487f88ae11fa3bfc2bd00761dfa2bec4570837106c23f858d0af921f601d82a085cb10ac172459996d61662060c467018111ce207847290f713845dc45578686155a02ec25700b91eae09d87aa85eb0f5c17a4287804a0a1a43bc06f179d21be0728bbe8a0b04fc282457f872e15fa436c24f16610a6e1eb829a90d3119c5b6453f89c614fa433c4e916c5218e1d08b148537009c14140c187920f1c060801f05360cd2430c08f01551916237864487c70f841f184d483cb10cc0f28450906f0f0c1ff403f807e04ca159c863106e21841598ad4906f20dc4a0486390c620dc49f4863958a218615c82ad15d920de4a782ab128d1f2e001818302fe23023dcc43703911eae1bf83ae87bb0d0c1ee472f922624a40ea89388b2308fc120872a8493138c12442f5804e0bd22bcc4e509150d9e0a585790ac60e841b34495828e2ce2204c40d10a10f7626d87aa87b70d8c16f874a87a3213447743bf83ea089a17dc8df074a0e8c5cc889e82b305643e5426d84da07440ed88aa84db22d40ea88a882cf0c5c16d8590810f04fc04341598f7205620adc4570a11056617d815911ee12ac016884b02b5056642584ab11ee05640c6818f118a03544304159804623dc1e8826d005a05641ed85470a2a059c0f0883682b323dc1e8815904da00b446888d710c622bc138842b03b2059c28683bf0812228a136c02d11ee131c0938495012612ac11e815b02b20f44011826d0a1a144c2a283db11a2237446b8863114609c42138409077d0f6e1ed83dd11ca0c6c47643dd91ee12fc2668be510cd09b60b3826d031a060c0e688c50e5e22821edc28711c509b60b3818d030607340f081c3116a07d444c415b87460e9443e88951116220c436826d079e0094213831b050e056c2048541077e0f741ed886917322202433c2dd10de0a0c43382a7170921be16e82b5050521ae0a084e304c62cb45cb486791b2239c48288fb06360a1a432c84b11dd218e1d183a507ba0f6c44d8b99119d217e42588d685f70bec26384bf0959217604981c8906f076445542fb805a23d442e884d098e20dc477831705f520de16f884d098e0e7c09081270742235c1b182fb106e0e24084874a90bb213447288e911a20b8418b839f0242049c1d0882f10620dfc084874882cf0f440b343df8866024c0f381c8852300cc1ef829090b32dfc23f428785ba0a1a24ac3a30742125242ac06f1799213e09d884f0499214e270840d027a14e629c826290a3137c5cf884f8b06108a424c4e104b914e65b385388f97219c3e5886510c6063c06a884890970e8c1d0884a909b10c45b5484b812a0c2224ac27b09291f2e0c688628f730e841d282d4853f00ec14f479b89ce1f2a250c4a101ee08f223ecb7f08f91e0608c8b8a8eff0f94150472f83ea070a17dc2fb06f21cba3b9c49b06dd1cbe1b7836305be20ba2c8c363105d162605d83308acb11bc3dc429d853a0a9401d82cc85cb02340ea815d05ca2c92292c1e70e5d0f661eb802716490b96292850c820704e4081426f8a7a16420f8c2570257094408f81b4805f10c45b44003913a2d94001802f02560f441e7887a8257236c1eb8890805f000c44e888903e200bc5ea88bf11c2236c42e82ad0062009c12a825702ea05dc42c800d07b222cc4528b2511961434115851909e2016c14888eb05ca0b5a017c89d000607c4444812b04de009c1368159031e2f5442c8907109e10a44268b250a1a13c41df8409005d09be001826f113904ae44e800303e204ac0c6818f17aa21440f4885e88eb024c0e54473975214742b241f1825611d444881f1117e21fc43d889105562f540f4889301b22234164832108e6209223cc2090fad11d6448822303e321cc5ea8191109504ae44488bf098209542678251025621ec448887f055611d423c81f110e6124c1af878904121dda0f8c1f110f511e64448037117e21fc43d88910556215443781f110e6))) (q (q (ReplayFast.packedGroup 6 0x19f424b812501be09dc13c86bf06fa06cc34c814109c61bbc521cb3f0daa0be4205893687730ee40538636850f0f4c143445d8cb2159437443b997a607341e383b908a21bc400e827704f619f40e481d301b20354064879b06621bb4374845506861cbc22e865903722974521853f83c226ca22ec20304361a6411f81411112063c4e443b9839a0dc437583c7003a2ab432c81c70ed619f424b81b904f605340a183570d320ee43748205047e1bb422e81130a7d2ab60e683c7003a2e445e981c894eb10e41834a6d869a0d1c40649d18952129426a499384362e0a4c0c13b06fe22aa3abc37d07160e1c3ab495f9302257c01289d09303008c013898087d7054c1f54979955a2a5c17089789183050c460407984ae01e402f8132889329b418a8a7486072e9422442998456281205fc277053202fc19983030799118e57982dd13250d5e05d846306ae0cca5a2c13b06fe09325a0c38b126d1dd61068774911f02e444748b388de22ca56acad517312cc613281b48a031194280486f84822dba2b0c3a317a110de21b81ca8aa30b4424b80e510de2cc42b0810f0aa20ba259fc37d05a22cc61268be306d12cb659f8876964f03b41c88108962b08545954b058d221a3c00f4afd964e277244dc96d113629aa4cdc09f17d207aa27dc3130642266a033c023164a13ec0334aed87861002575c3c508012b5658f8b1289ff191441484fe942f11942c7491f84a609540f181c28b0f113c50b428786360a1c2c3891e83430e0c0d04a9f84ae105426a4a23828a042207ac0f51445085e10b84ec80570b0c01582ca94b310c40cc4a3f897a0bc2511c0f1003d285e2728223091d28460a28b4a85b30b641e6410380ca040a504c2f105e6132c094833686ef126c1bb40f781ee2ef24f9c49f0799279e24d84ac89d713ac1da402b80560a32149c0230525232e27387c087e30d5c46542a1808a0fc4150495988d60cd2223c43703890f561ea844688cf119c26a8439066d24fe1f3817a885f10bc21684d491d70504475491788c2117c1e6414d89ca05341128b3886a704f41a948fb950e2a3c18d8a6e91b704f403684e1081a140a46cc223080d140610f858e86a71404042432f893612642618353065e0a6459e451d87ee13640358b330a3a21b23dfc4d90f7e15ac2b6858d0aee11ec25a842285b3005c16c444b889615e2465c46306690c16182837687db0fb426a43ff87c60ffa1dcc4eb06ba0ee2460c0a50142095c03d813301d22ed245fc15f0359228e09e892484c304f4130488d89b223ea29ac3c511b514be19e86f0807700ec02c449584421252089c5370a6a14a4297811303e503160628645163e20a4446484f829a09a23ebc4dd02822cac1a68bca8f23090412e87358a76141c5c7467b81720802246c14f06ba0fae2758090857b0f9415e8402856b137c42742a384ee279a0a8c93f11b2014c293895907c212340278151097a132c3eb87c103620fac3c8858f054613dc15a87d30e6a0aaa15ac4cb09ee0f842468a7f11821f52151c4cb0b1e0f8424683e90546066446580a703d62e1c22683cd13b61f1c3e989f3122e09fc15a867b0bda1a5c1208aae8aaf0dec2ab435989d60d62445c469114521a624d88be89ff11bc27f482987e2222a402c0bf10d11fa61278bdc8faf035c46c47d58fd22014415833b10511cd639a87d9041208541a387d68f8f1f543e388068fab082410a87d48f8f08343e347d38fa6083410a87c48fa71f4c10487fe93e727cc0c68187134927ce4f7817f1441279e1f483cc93b72a0c50481831379209e56f899d05ba2bf240eca1b02fe2792402c7e90692209a3f4c821104a0d0c40e45178a2e14da3a7c8050fd209043a749a78dee1c0417e86ee92b3035446c42af92b22b141578ad493172b44170899292b30aa415a8aec92af264c57982dd15a124fe02b88d887d700e41f5493985b6262a420c385071621021b6c05f06da03e248bc9d31426060c56a441b87ee106a3ecc209042a1f623b1c7590e8e0d2c3b144f589be13d444f47e784821f9a48ac915122e063c0c08a22926f137c5a3842091b306c446c49239246098a46cc791169a236249ac1bd170d0aee4ab89210306244a15cc2bb057124964918b54908f0fec1fc884692471614476491b97460b5a48ac923122a060c4ac415182a209a248bc9f30312269a486c3d907ae009c5f0490b87b22f0414d4185830a246c48b890b030e243248dc91b031a05fc492491b923624d21f5c3eb1675246e0c1891a923f109c224491d923e24f448781831239247e48f89cd0312268248fc181031e2842483c34506961ba2413c33f104d24164828906830b247c0c881851435247e54181891411241648f89051221247e0c2818b1345241e50489bd030224ba389c9030e2524160bf891e90770fec1fc883a9207240c0c4818f1345240e4f28181143510f60b58a16813f10f404f48e984160922180c27b06022d6a46cc8e911b124061aa8b40905f0dfc41748d98296236404548fd81320c2247dc3f50845098e270826291db13842104583913e160c20f48eb97962caa20ec4e10839123625e84cb089e123208dc11b0252022a44ec27704ea0b122a5c54b0ad1226e16e8a7884670fa444e4113822608ca295c13f00ca0e2c5a245218a4214aa42cc381119d0206040824c89a7) (ReplayFast.packedGroup 6 0x69613a827904f62b2c4c6832109560f62061c6f10dda1bac0a6801909c605041a086b106721bbc5a985670ada15342ae85770972030c36a8bab05cd030e00c81410dde2d4c2b680c304ea09dc17c81230c2a16fc207806b034a214225cc2d1095f1b5417c8ba90c29118e2fb833b0bdd0cf619c84e70f3617bc19e8b170bc90e6e1cd8463067e0d14358839b08e20ce45a6436386860bfe19f86ec84c30bfc13082dd06c5118e1cd82eb08c61bd41a486e888c7139c4838b170d6510160a6801887370e6c1d8c14f07610f6613a827904f62bec16e8adc865309d413b8313062a0ca456343cb84ea09ec27d8985062a26221d8c33909ce02421cdc0fb05d60de400e800b04f60e6c1b48363075a0c4c1908a411572079c05543ad867209d413b86f10dda0d04358814d00320b1402b85050b7d0da607d827904f60eb4378814d003209041b4867c875b03ec13c827b06761c240a6801904820da4342439b81f60de413c827b0df21bd40a6801906ca090433f836981ee0e521b2c14d0032138c1b286f301c626021b2c13b04f209ec07b839b0cfd0d8e13a827704f62a641948a92865709dc13c85050e7a1702130c27704f625dc194897a82030404130432580ae0b1217fc27704f209ec551832915490b9e1b4836509660ca417342eb86720a1216dc40f0dc50b4e09c8b80853709d413b827b149e0ca4525428584ee09ec2c4415d811a08ac0ae851b00b507460e8827504ee0aac0e882a705090a465b1833114cd087635686ea83a3074413a827912ad00ce4138033159a0b7c4c341d183a209d454d827b1566087455f831b0d7d087613d8ab304f22a9c2558abb0d5a28e20e8c21d03a2007400580aa843b278c10e802104ea09ec56c829b0a8e14541ec81db01aa2a1a10ec6af04f2021435f86c305fa21a436341d183a2073413c89e307b2144c2a284630535074613a8ad080670b6c170898e804309d413b87fb004207441e5894d031222741e18405129a088c0194189831228840c089ee8313063c0c489a483a325340108219006729fc0c589e28043227413a8021128a275c13a818f050a2b82010c89d0c5e0f1c00e81d10042193c0e389b3037200cc3384021913a0744010862f043a083c5948018843b26fc13d89e904f2277c31789c9043a08fc14883630d6908761e1804b00322e6c10e89a5080a06244f7429184b221ac473879b0d6d074644e80210c5e074452a81d5031e0a1455e41d1913a00840e8818f031606041428a8d03ea2882142c3c3080508a65cd850083a30f1c00e81c714aa193c31781b90ce20f1c00e81c700670074005876b0155008644e862f078e007401081c70e5d008648981d112620f5c010889d0c5e1cbc44e827704f615943598279129625444a485a3078e007413581f50392248411480330d6a0bfc17e82850a8213c427782d30521074613d8951113a18bc1e3801d04ee074449481c70392159411486b30d6a0bf435840218042009c48942e9881e103430782f90d7907b6207840d0dce0be4313417d898612e424740ff80b20aca043c37d118d006600c8b6704ea09dc13c873d0d2a1a4407f85e110d21a841688087159103fe3488b650d4a006413b8b6704f21cf434a804b0c1601bc20886a9072e093c1e3801d002609d41e1827b02760e2c1d685670a9a0bac43b828f0d421a7407b83770aca072c34c80df02fa193413f84f3142607b4526401996ce0074009801900161a3409180ff1609048e13b82790e7903fe5b286a5072e012c305824f04f61a54208806f07621a8443186ad06ee17841bc869901be04ec09183ad0ad6159c2b485530a9a13cc5a182eb05d2021434e832b01fe0b74192412386ee048c34c8b650d4a09dc13d8339067616da1d8cb650d2a1a94025860b06fa0b4443b88c70a9e1534337855f0ace0ec45e985e087630ec42578b4496cb2d9c2738b650d1a0d6c3e04b6596c61a845b3869104ee09e4153873d0d2a1a641688b6496cf012c0da437784f209ec1bb433181760cc2025c1b100952d96348827504f22f143464b63871e1ab2211c3f90845140e036840d07ee140a198c27704f60d4419846b584f209ec33880f70d692d6633285650de92d562b286528b6316c42b285c0966b2cd438484df0e152cd626c84db0e0d1dce0a38268809706bc02545db8bb615942f846ad84f209ec3b946a9868e1a622dbc3310d39021e13f8698810b09dc13d80bb06aa0cc2025cb350d5216dc04286a1010e012c5ac868c810b2cd435485b705f21a5413a8277010a012c34687af0d4a1ab416483f316aa1022356c35f0d321ab41bd83f708112d6613a8277113a0b1c1af8aec810b1aa417c869500da021259ac6a90b6e0be434a806d0092021c350808596b21a941c985e10d2204dc1688085166a2e325acc0870d4204fc04280c30ada2e7c5aac37b0d31021e13c827b10d2126c2f0836f06f20e3c34886a500ca021a5a6c27504ee2bb416142f9882e09dc13c807d05f12bce5848adf06362c3a556c27b068e0d2c19e870906ae1bd21b8c0ed06e1290e2f783b987720e4c37643b9877203b43758aad0b7e290c5798698968f09dc13c840b081a0be436a4af3835e1afc37785970c29290e1dc8125155a16fc07686eb01d619f424b80df09c604fc13b82790d7e1bbc1be8a42955b0ee407686eb01d6)) (q (ReplayFast.packedGroup 6 0x269c57840e582aa188c0aa80c3072617ec0aa83790186012c0f681a10032090426e80e504ee09e4081873d118e1b8a081c0190206172a0d0c4ed0366172c5cd806512ca05ac10d866882ab0de402581ed04ee09e426c8155043a0684205840d05e21b5210ec1ed04ee09ec10e41a18d7e125c1cc824b0a12233c2bd84ae82ab07b426c837901860e4c02584970732092c13b827904f605542f481a50342142c46785330bd615c450485f0834309dc13c840b081a0bc42f541558186012c0f6827504f6055400c81a1095606cc576829104860cf403282e993060d8c4c8429187ee2aba0d0c4970732092c0d084d904ee09ec174850b08aa115c5aa86c2834314cc14881a082ab09041bc873516dd012e38080c30d8e0e4c27381ed09b217cc375838d02aa0d940a9827504f612ac025824115562a5c18d8ab086cb1b1c2f986eb04ea09ec1b285c282ab03840aa8b610032170c120810280970524041804b0032186c59c840f0406106a1a7c37b06fa1afa19ec8670b590a6e04286b8850b0bf4457421d88aa115c22e415b881a103c14d82f90439030e59a824b03da09dc13d837101861afc36586cf05d21b1c2dd8557072e0dec24b8b9f02b61b0a061c1ed04ee09e413d834f067a030c37787070e02155c50486f681870d3c19e82f9166a092c0f6808306d20e6424b80c305ce1bb419584b70aea0e042bb855f111a15c435b86f506aa0742061c49707320be459a824b03da020c13b827906fa0eac2b782850186142a142c45508ae08742cb828486d31bac37e861b0b860e1c3be434f966a0d3c025837f081a0da437586fd0b860e1c09f8936869f2cd41a783690dd61bf43808387073b050449b437f8e0e1c04043862286e3048c19e837103620dfc1cdc40d0822188a1bfc39d166a092c0f6808306d21bac37e87010c360e1c44f85670ade2d240a4850b036600645bc822f10a9052613b827b08aa115c0a44371873a2cd412581ed010609dc13d86bf0d961b3c17486c70aae0dec24b86c3113e056e2b2856702b6194a1b4c36906fa15421b4c24b03da0b9c42c86ec869f12cc20687070e0205040728b3e867b2cd412581ed01061b5436f86e30db60e5c2ab837b092e0a6c1d584570ade142c207861111d2012a0f6c33d0e121bc4369838701060d3c0d98019172e15b42bb84e30e1607b4210434f8da6173c19e8709027e1bc41c3870b03da24da19ec6f104ea09ec19e86d3072617fc1a785cf06cb01944c8898309560d8e18d8996869f2d8c38184e70da61bc413a827704f209ec39e87c10dce0b445648af104fe0bf435d834f0df10cf637886d309ce2d8c1c98b610e0617fc2e7838100ca2652194c4db0f550bfe02585d285d72c5400c42e784ee09ec22a845716b10a6e13b827b0cae159436b428584ee09ec2d8421d84ee09ec30285650c2d069613b827b08aa115c2ed41498de61594330408386720a1410e833901060a6c27586ed029217dc0d2801d04ea002c13d86ad0dfa0bf41c18adb064202ac2278b0c8537020c19c8b89043a0bfc0d2421d834a0cec1a186f1034a0cec0a485ef034a0cec041821d029a0064122824109ca18dc33e844f04c31274256421d843a0dfc0d2833b074e0a6a10ec1a50676020c10e41a58dd2020c19c81a517121bd20d2c1490be2020c00e8275001609ec13083890156069456d8321161a079c1758ab4834b002c0a4801d0be20e240558261010609d4189831515ca079c1758a9c82930ce4173808302920ca40d286f506e21bcc374837b067a19740538639040e0d8c06a889c86c7020c13a827b15120c4c538433d8a022e6c053804b0c72083c12443298672020c0a4837101f6029c5218083067209d413d833b0dfa18fc17e8329043e14045cd804b041e29ec54443298106004c1e1827b0cca05ec1038329151227ac50e80d50302254a194c33904ea09ec18e89d514f6285406a818112850b9e19e82e70652020c1dc833f16ea1c2219ec6f90106098448386f516ea1aca194c3290d760cfc3584329868a14ba192c44906420c4c545415d88560572173c33b06861bc2130c6e906921be20d2c6e9155a1aca061c40b05e1020e0d2808307620c9406186ed067e12ac19483cb04c20f641b481d705cd030e041834306760c941d8837904f60cf40618462867b0c94041826106860ec41b440c390c6030a17fc2ff0e110cae206840f0dbe0be430f432587620d8c041c339050a0cac37a80830be20ce43cd408386561bd4374833901061acc1a5848d0df1020e13b82790dee0c942e086c301061b5c51f8b16810704dc032806d010613f45b1854d0de60b445c6432584ea09dc192432b8dd206940db837906921be419585f105d60d241b286f885d7053400c82450c72113c11181ea834b0bac1cd81a50be20cae1bc833904ea09e413d879b10d21ba437a86c30de60d2437c814d00320cf419586d705a22a941898a94867b0ce43cd86f506921be40a68019014e18e411f8bd30cfd06961cd833d034a0d8a14dc29b07590d8e365833b0d7d0b9e2fb80a70c7d06961cd833d06c6069214dc3430dd9069613c839b067a118c434837901860cec38486fd05fa053400c8707034a0b4436f81230b8e04f413c88690dfa0b4436f82f90c3e01ac20784e1078e00742d0847312460b740b482030536285c0e3c0a7038d) (ReplayFast.packedGroup 6 0x188457583f714c9040e11086010c4203ac3038625037203dc0b083f702032bac52340f781ee03ac30383c902c2040408186010c42053410d862515d6180c1fb81b908a22982081c221020304044338600820303ac30382430ee6174207bc161088203dc0e980ff83d6180207bc0f70442180207bc14d0c26111431240eb82c22e1a072c3f70185038e26d887e81bf105c16b40c38282103400c40b1899612f424540858ff602c404282a9128d02de24d8b70816b002400d80aa81632504042c2b1056e2b12041c321062a2b6a040c31f063a0c4456e4063827604e409b87148063060c4be402182760e2c0328080803b036c48e401989c214e2005c0190062020c0e8801d0016021200cc0630032053400e4013844a1dca005c08303a2002c06b80208017002c00e827504ee0124159848900260ab4535408586ba1ada010c0830042002c00e827504ee0acc244892e80c7002c041804a809b0e1c124404b89c623aa009c00b04ee29da005c00b0026007411480848027013412c800b036a048c00580630106012c0268141076615b42bb84e101be108a005c3c300960a9c201801304ea002c13b80b080c7007402582a7002609d41e1800b04ee100c0318501173602c60d880fe810b0134104866880c7020c0e8801d06ba0134104866480b7103c59688ec809b012c15380190026002c02681b300b101361e1804b054e100c13a82770565012e00e848d003a00c435b8405003a020c358820f041218bc3278b91037a029c3388b930bc900c6041801d06be0742012c4c50959007600e82a70186016c02581ed010609ac13a827904f619d435f85a50d96038c07b834f010a1b0c0728455006216ec09f857f0ad615642a9804d065a17a41ca80b1016a2b6c4cc802500c613bc2a0828307a60c9a018c01d00b6021407286c301861b2c071834f03da020c018804d0ad602da026c05b009619d407581ed08aa030c36580e3069e1afc04185590aa60a1432988a10c6611141934031803a016c02b807f03da0214361845501ca030c36580e3069e136c13d8279009619d407b82a7010609d413b85e9072a0ca45778adb12a615ac018804d0b1a0f4c1e7847a803b030c02d804b03da09dc13c827b003a19d436580e30d5e17a407b834f0201007602d804b0cea1dac0618083078e007413b827b03a20d842b281c682030e5408085650176194c19b84570976016c0258675093a030c36586bf03da12b4220858107ea1b3a080c0c3010609ec1b080e51611030e198805b01ca1b3c08080c30d5d04060f6827b054e0fd441b8afe81cb016c35f8a3d01c7016c025827904f619d407b86c681870d6c5a640b789b60eaa02dc0e5009609e413d805b0d1203dc38080b7134e09d413b827904f6282437182d101862b2205bc05b04f609e4025868901ee1c0413b80b70dee282445286e2818709fc14d40b783da039402d804b0d1209ec13c80f70e020e0406180e30e0e02dc07581010a4a08da05bc45504f609e407b870101061114321849d0ed608ec0db8669016e0a142ad85550a5a159c0f98b970afe080c00c813504d1040613d8b0081c70e4c061c05b04f609e4025868901ee1c04041827701861c1c07186e305a2074419889a70dee2ba4147835b0d71038e02d827b04f2012c34480f7024617ec13d85cb00ca038c4d3899081c709dc13c827b1411030e02d827b04f2012c34480f70e0217ec07180e5070207b404183a709b62df41ca85670a9a040431188770dc6048c06185ca820309ec13c80f70e020be43e186e280b7040425580e504ea09e40818afd00b62bdc16e8ad680b7008c072804b03da09e413d844508862c94286851900b60c6c16e8af080b709d413c8ac900b628ca081c27504f60ba2080c0e5020604041c0815b02a9040624e8b8716be04640d2801917a61ab407281ed029217cc1c6820b095a12ec27381a10201082e0728bd30d5a17cc1c6849d170e2d7c08c81a5003207b41e3827504f211440f289350cc2082c4e7897082b7040c24e8b8716be04640d2801917a603940f6838105fa056c10ec4e707750696274826903ca12b20adc27704f6056c19586f50bee159409c86650416248a0adc08310d613d4105815a8343020c37e886b0406082c470866082071ab4025868101ca0e0402583c7003a09dc13d815505fa040c33f85650395055613a827904f62be456d82dd1331040e0728381009609d413c82fd0cfe040c5298acf155227844af828105c9040e13b827904f60b445048678820318ec37e821108f90396025867d17a61bbc025867d04f609e407b86eb003a09d4005827716be04945a382f30daa0b4456489dd0156012c33e81ed0106073449a8659121a08342be40df87360b6c308404b83da020c0258b630d5a0de406f80e50366006409c8241042a2de4173870707ee2222072c04b0d5a0de413d886316c607b42fb84db01060eac2b5856d0b1a15dc2fd81a501060fdc23f8b33042a0bfa06fc04b0d5a0de413d886316c607b404180df0bee17a42f785a909b604fc1d785730a7a069407285d7042611f2072c86705d5037e0258b63166a012c356837906ee037c5b180e5003204e412088ab0202171a072c04b001609ec431801d10ce02aa061c0650b15012e06184e70962055436781550186012c13c827b01ca0be4371833105a2)))) (q (q (ReplayFast.packedGroup 6 0xc61c980198022066c00c806d0369006600c813d016a0064034803102be17e406181850bce139c008815f00122c5c10c85ed051a178c2ec83f904fe10f2061c01909ce035c3e0406990ce06f2018c01902c22e1c008815f019a00c42d985c9018603fc0708069048616ac10b814d0b5e17340b583f7053227f207fc011006206da061c0110062066c08981b4806306cc00c8161170e030c1bc838f00621a3c36686730d8a21bc120853b0a0e0b4a061c153043900c60058019027a06cc2738161170e0f241e282d90062030c5b0801909ce058425581eb01b21f02018c15f001200c4506828d155e060c57e40e18032139c09440cd80fe01b40de40c3818619b4122862a81870904121862c80db219c05a401982c22e1c00c806d019a1a0c06185f4819b0334036801902c22e1c34381350bf1036e1fb814d0b99033626f8011081e04ec0368259003224dc066819d0bce03f45e440cd827601b40d98011081e24dc1bc84df07160df407f85a680db01b406686a280db036c00c806d02c22e1c008824f02aa0e5c09d84e301c217742fc822f047e103c08585d50672165422984570b0e17f2070c01104821a1c0e3867281b7036c070801902c22e1c34185f501861a8a06dc0e1003205845c3812301b61a1c35381358486067a06dc0e1024600640368161170e004420781350cda08ac06d82b507e6068209ac01902c22e1c075864910ce0742091c1350bbd042e008840f16ad038600c8161170e03842ee85d9047e00842ea40e1803205845c38241048a1924010862a80330064085813f0bb2038432581230ca103860b08b870c92176407081b30b5e199c26f852b0ca1067e4338640833b1a3c0d985b8827f057c0d28a0c8277050409f813b0bbe06cc2d3410b8032198c2fa810b0022057c0b5896282170044364870500ca103c2e281b3176e1a8a056c28d1415006600880eb00321a8c2fa887b0e09006607580ad02c22e1c00c867301c2179a00cc10b00da00440b0815f033a038411885df135e27fc0cf85f902fe060c00c419d82c22e1c2ee81230cd902b60af801100da02b40ce8a0c81b7177c1c5868e815b0e5c075816102be22cc008824f019a05043c385370a76163408b80ad03f2080410184bb098611945e18379095a110406d838b0bf2103c49240db8d820f7436840cd8022036c2ef40c38486030a036c06d019907462ec82430c5101b60af83c5135627ec0c1806d1469033600880cd0bbe1a8c06dc13b0d4e071c34740cd819a036c120823f0baa17e4008840f0bea050449182090042176206dc9a902c228940af89f9078a036c0bf8183124e289c51782bf0806100459b896714560b042388a31004628b40ec842906420f520e3c40f168103360b08b870d0605845c380cd0bb906f600881b7833606d2066c161170e19b400886870ce6103c09d838b16a60ad41248567030e03320d2c16b0021056e053862c8063057c506803112b904f61e2840106b2100a09cc1b913fd044e1e2806c81ff004403587e901fe044c09ac0eb0bb1044e0a38bda81ff197c075c16102be264a06dc15f13f206044d440c390ce18f2036c14d080101a60af891c804308640b0815f1705005e05d83f0802303ac0d8816102be00444bf8905009201a400b802b15d6053401086a6805701a40af802b13b5008609a80eb01fe05342da86930d1e1a8c316806d09be10240108387014e17b2015c15f1039005e00880690056005a034c15f07e6276c0c3818d1345005e008815f02c22e0c3338209002d00ae0af8161120a2e0c02480eb01fe00ac10485af11b61952015c25901d604e407f816114c628ec51480c30456214c33b401180d2004410f8aea8023004407580ff078a05840af806911660a94004871300b2036c01540698406005c0758139026a03fc0af81af0226240c0d081b7037a056c11180690b8a16f407285cc80d3138407f813d06a6069403486e5117e0fdc2058018837b04d407580ff0b6a1a4c351862d09be04fc11185030d5506de0e6815b0cda06e432541a182c2057c50189b10306295a0adc16109c206840d285b30b56056c2d741a580da0d4a0d0c1610cee195431a815b847e224a089c20301d603fc1f98aeb0186088c0ad813d10a6098c00c86770caa18d425a84b3047e06e4089415b826a03ac07f86930d1e1a8c20483870d2d005e07581af026a1c1436680eb01fe005c16b86a704920e2c1be85f910d21bfa061c13501d603fc2e285bd018616d20aac5f504821a0a0a4c41d0b0a212209ac0eb0362139c09a413982c208dc11c8125098a22fa09acb17078a100c0af8713025300440048b1700b1040e09481ac81ff01f420b88be81ef0d6c3cd40eb81d6174407b83930c3903de07b8609020603fc09a8248826f2b044e581d9148903fe0b080fe826b040c07585d10c1a184c1c383810c3a18642738b9481d703ac303810301ee182431084e102c204e409a824103d6080c09b413581d6181c07b86090c02091409c862109c204d409bc25f0a76141c5c78379020603dc304860d02460e1430e861909ce279a07fc20301fe04d607b860902be084410286250a02180a091c38b1785040e08184ab0c1a00b44bc410381ee18240b08b870c0e08fc1208601014e1742080c161020103de0b0815f01ee264c30140f7829a040c31280f7041a) (q (ReplayFast.packedGroup 6 0x69601e81748347067408841a1825a05ea0cfc56108d6016a05ec0bd11ad0676236846900b5065e0a2806881a7032c069810e832b2c6c15082b283272c4c163406b815a01aa0b6c4a702710186030801e82cf02f41b74165899e1304247416393c62c1c0ec8a54824708240b5812282c3126c07c415b855e0aaa0acc2550172043a0abc4a1013d055605180a9002501d60a58075021d048e0c985171655010600981ac807b010401e810e81cf095c12a8123000500fe073803e8187039c061415381ce111a03cc0e700f1052607389d08017039c005414781ce10da0a2c0e7153d050607388fc827f039c233413d81ce1ee209dc0e707fd04e6073842e806b039c01a413581ce2182099c0e7164104c607383e28133039c04c412d81ce0fba094c0e7169d01ae073806a811f039c047411181ce1352087c0e70265042e0768391178d039e08588f301ae039a085c10b021e23dc17d8183110d043e07383a50efe237a085c10f0552043c0858111121a221a088c10f04fa044418983d0824f0f0420141238fa205ac3b84117868220fa087c8d501ce0afc0ac40e781ce216a013c427004d039e443818b01ce036445d40e791e622ec08780e7021600dc08b810b073e0e8c090c349067e1eea08bc10b073e0e8c089c7b506861ec2073c0e711ea0e7c1d080a70729043e1118159090a043a088c11111ba0c4c42588fe82230c8418a885e821f0fcc47c810f062a2192087c10b01ce04c41cf8121074a1ed43d687b701161024388410d87ca0b12085c159021e042c242810d03ca22c2087c8f911920784443410b8216043c46288b503c221d2087c10b021a22a42638127047a0f7a086c8c903aa221a085c10d02b2080c266812d021607fc1f381fb03fa10cc02d410d821a22540ee8878821b077c0ed88cc8217080c534826d10e2073c43c410187ca0a9207fc3e7080503ee10a847881eb1d64078c75506861d72075c3451079039e1bc84c7097e0e841d284ad05aa213401688e311de059c46a40e581ca0e2441740e58e960dec3a440318f9600c2070c8290c89009e1eb802706360c0a01fc043007d036e1fe805a819b0f141f383e5008e007a061c3e907d9002e00588c0817b002c4f940b5801603d2059c00b01cd02be005832e815b002c48b408d801602f2043c00b0825020e005836680ff002c2b1407b8016283a03bc00b176901be0058b5a80db002c2cd406b80162d42034c00b0a85019e0058b3c803f002c00f405b80160f32018c0031122061c439402b842a0392011c31f0105007607883048037117c22540198126247a009c00b0336004403d4009871a2102000c00102be283400089c7002205b400c801300da21a4004801d00fe00ac00080fb0792058400d815702be05fc0c1805b116600c41878aeb02022adc517897d04e602340ca802309f1016e008864b0cce103c0a4403182be1402004c02b002200c40ca801300fe000400c80fb02c2057c004816b13fe26844b181b900ce0f5c0564031800200440af816b13f100760d98013802600640de877300560004008816102be0884320801d0062199a00ec0eb0379004e0de80eb003206f4008805b028e2c9c3b980130cbe19442cb86630f360894000815f15d60072009c019037a13a402d849500220064034851d002600da034c02b000200440b0815f0061016e0158019037a1dcc000801102c2057c11080eb0b5616bc018c16b027100ae0b08b87005616cc00080110d0e103c45180690cd900ae0b08b87003201ac0088161170e1a1c0d9866d081e00040a08924800300ac000807f02c22e1c339819d047e02bc318402b80320e4c000806d10d200c40d9814502c22e1c02d808716961cf403b82bd08160544015820300de1a1c353823f0c8101be49186a300de1a7a043c0110dc21b7436c840f00df0df449b405b82c22e1c008841100de021c05986a300b61bea059c019002205840af84df126e1fa41bc837d14921a7c32f8923040607e2043c0110d0e1c1404386fe80ef01dc58d406d801600641e483c5136e0b641c88a228063004400081b301661a9c207806d021e05840af803109be1fa432588b301721404100869b0d56114c1a1841a806300040d980310d4502ce00880b5081e02ca05ac01902c22e1c343823f014e1902059c25b021e00640b08b8700221fa41c9810f002223b42bd8b490346096c0a08111049e05840af86830cc608bc05c820108a61652057c0a7003101b600c816102be080c5c1864b040e056a035c3930d0500060de800100d300440b08b870b661a1c07586490a3a05343454001803206f42748495003206f43b98069000201ac075866680d700440b0815f078a06e40b5899f03c2281c59b8a05031e035448c4001837a00643b98069002205840af83c5000203ac2d781b902d6267c0f08a07166e036c50240018022103c00c81bd028e2c9c034824f000201ac26c80eb0cbe19441fb8399092e165c58c866308aa1e6c1a8865a80d700640a38b2700020534075866a8003002c008806b07920f1416c80190ee6080c0dc806d03720044127816102ae057c0b5886d112e27dc4cf8a010a3e148c0cb8195045a05940b182710a52045c0f780b3015e116c22c800080db004403580190ee6080c086816b10da14840dd4069802216ac32081bd01d618a428e814d006d) (ReplayFast.packedGroup 6 0x2fc1d4802b071620cc400823d056a098a015c7390eb61d7407887d7005613dc3a182950ea502fe4c5874910021f9412081f2813b202c421884504e203bc1fb82b4812b029c11182190066036405b80d50406078c064804d00022e1c3a88095070e0e241a487370476038c39840958ea20aac09f838d0ebe0cfc4c5404d809a0c7418f8aa0809b2afc1918a9a8067036405b80d50066013410180bf026e0ac40b5809d077e24541278153022a02540b0415382860aea04ec21f09ca054c12f4095877e02540788245013905ae1ab8b1f044d0586405816b047e2f4c3f740bf8f1a09243da404d83c60132057c0bb066612ec0b0409d901a0d0c404404d81aa036401981cd009a029c11180b70002080c5c387f104e2060c1a1809d0eaa202412087ec813b03241118219013a02bc46c8914815f032441c8401174d02564aa89ed0302287a026cabb1276272c54e82b7121900ce06c80d50002008c01980950286029408480e901da02cc5b88309086a13dc05f8045024e2452019c0d9004608dc05b80d50002080c01981b9056204dc0c183470692013401b825f093602bc53a41b98046027c11b80010406073410c822301be03240c1833b069204fc3f987610482203a0c1c99d146e27b4587886b14b60a4c11585110a62091a019c0d90046027c11b80b701aa0004101821d0556086411180c901a200cc09f830b049e060c58982c905661f5209fc09d03aa06e4200409d82d22c4c0018335097604fa019c8f112aa2b7c4f6803304fe060404e8217143e00f42c9409f8942027c0e2402395e6008c5728313161908de55d8ac106422a7211ac235070e0e2439342358e560e343d341c5847208dc21c8898834b0ce413f85830f120fdc4564195894200220b5c80b048a1d620a9c4c5099212740a940b7844202da0b0c4c30996044205bc1af04ce06cc132825101aa00040a680b7006e086c134816b01b212b426184c50932019c24d810d038a07544148161034a0b2408e89b7032a08c20e2c40707ca2ddc2cc811315e504361c383810f7902de0a6826704a20354000821b01b212b411a84c50932019c24d81c5026e058c05b8b71010203ac0868ba685772d7442e416b8ef61ed43b487b70e2205ac26f847283ab06240c1c183122903ae07587d4826f075409b409d813a0db215ac585083d0ac604f84a10b3d09a63b387790e1e14743d442318eee1e7c3ce870d0eca09a42a441e183c223920eac23113ea075452f41d78562075c29f42b194ba07544f842af8986132c2678110822f0bdc589807c81d7045c075404d8f321e543ce804d0f11055e18c8ad881bf055c287407980ba01e406f42ad965e2c4c161417582de05d2155c8030fce1d320bac0b9001505860bb812d093a05a4001817702ea0694096800d001e0582152c0a1014a041400980d2854306742c742118e8208443f0429b82aa06b214cc749048220020c7ca73125a063c4dd42918e92200412087e4851f0c9447d41218e32048438f833f0e450a1623a81ea82430d2419d8720822700dc0908112833305ec0d640b78222066424c80b6850702ec088813f099629641514281833a05c42c7427d8fa603ec1a3834b0fb2204213dc90912e6063c4ad4113822600da13cc9c3121629ca13bc3e5010901f620b807d035909d6086840084e72a0c497818f1379072601e8bae812f025c0e442718eb2202c12087ee84c309844104183863a0c7c0c1426d902e21ac3fb426190d61fe2106c20d0f1108b6116826d04c109be0ea8a5083072864573818313b109b617089388137133c260848a812f025c04d426b899e1304249404b8f3a012c3c44269806e0fec1fb879e849720ec125426193060b7c56441e183ae07844d8401b803601bc0fe420d8f3e1e5c106879c827f109409f425f89ca12b20d1c255034509760ce825b82a2052212cc46d1761093e1e08400849b0c5c58541fd89ca07f2125c81b07ee206211ec83507ee20ca046c19d011908ee3f583f70e9d08d62748260839710ec0e5401d893e0072096c16902590836206839c818b11bc06240fb81f61f24106880c839f073c4f1423183c2075c4da4077800201da117c2e30a960932116caf5132a0b745694213845a07bc1098806845b07bc3c541fb83de1c94109873e811b07ec046409b8136043a114c8d3055222da075c0eb10890896000807a843b0874112878f04861f72112c591048a1e0a10ec73b0b221cca10bc74710561ff43f1821189ba1e42107c98b1605081653687ff06921fe20ccc2050331082e3b6816b0f89067e1d387d5022f0d1c1a681168223067c088420789a2070a03ac88f029600f403a8b3a840b130c0cf41fd815a06dc251811083e7272417a8a9a83df083c10a80368313062415d41ed83da07bc4e6818b127907be0c68191121d07b653289b9031e24aa077c4dd04b9026604c830c80ff03bc03f41df82fe22120acc15900be01fa096c0030259038607088b283a3000408480290165072e11a809b0395005600a82d6838f24cc548818f138100fe3c0811f169600fa072c75701c904fe09f895900b5023e38d81c68087010c05d82a4803f023c00f41cf9106274a071cb2b04de038a0e3c037042a1dd2060c19d177502fe06080bf100906f60988b368377132c25e848e83730f944ac41b7815a122a01fc03f0549))) (q (q (ReplayFast.packedGroup 6 0x24c4408b9d00ea01341e08125003a066202ac08f006601540e38185095212940d0405596f62412023c1b500ce1ebc02581eb04ae00ac0aa80d30396032c05480d7012600b40238055003a064c14d406b85c226b414840558396095c04984a9009a051c0d48712808f10045bd824f07ca011c036402b805a06d4035802b0096000403280c1049e024c0558055059901ae15387af009600ac04780010b3a01ac440805b03a62ddc089830b004d01ae1e0824f02f6276a015c06700550196140805a805706d412b802d010a1ebc02581eb039a0a9c000802b01be01ac01380af024203d40318065047a20d441684d3106102160da80fb0f5e012c015c257005a07ac0498001173a037c0578019095201340a3802b082e105414e408183ba076c4fa89d905c2258203acb5f0c8d009e4df8a8f14de009c543406b92b625d44b5802712dd01a605c819d034606a40ff4067809600040ce81bf00b606d40378171020607fa030c289001101363d088d0809700b4004404381fa0f6a01fc82307ee2092019c23501c50096012874110260e0c40a4025804a207c1c28742804b0e041c68744801b128c253844d0019008e3c687db04861ce200ec4bd00490026004801d01aa12142418001094601a40968712803b035406c803f0012000425584a3094e007412881b3035e06f406283b50882008c107824b1032206c40b87bf0e2d008e14187d4803b00240f280d5006610b422683c103e205b4011801c806700240f48450803b06d40d4801c804706cc3c08075003b19ec113401b92360b5200ac30716d200541ba400d825a016a004c0d50066006c06c800d004600740044023810a101c5898712803b000425481b7015a0f84201814907ca02da006c01d029a00cc006801d003603641de81b3035e08c4064800900460ac4030401d81b2006c019800d0012000400e8081044d007606c8033001a00740da83eb044d007600d8033001a00241bc80d5003a049c0da814b16961c74030820c803b0364000801d013602c40fe4023800212a402187d502c6008c468864680870abc199401d80660034113401b803a00cc00681af044e0d7c12b800901aa000425284a90036036c0568145025206ac20b804b058a010c05f404b86be12340008395058a1284323859d017a040200ec0d501b20074246803e803b002402680d901aa0b34162812b07fa00740068033090e1204095800100d6027c1198a111662012a00ec009072a128400083fd00b61294240848700660034094809f003a0bbc00381c301a2032421f836b021d01860f087de8097000425283910292027c5e982a305de081c0a0843e803b00040a4809f072a0bbc1768087052e007405a80608067087c06a80d90096002404e8085080e000425284a90065012e10f80d90012012c0a784a90121012e02580b901b2027412a800901aa080c03380a50142004c05f4067835e0de400084a509520e540d184a10352019a025c21b0096036446581b48097036404e80d50096033413b8402819b012c06a80c58566025e414871280970274025821f080d012e00680d9012e027406a8203043e1f540258163077e1c4a05fc107020a043a04fc4a50292030c20c409d843e013204bc0c5013e2c7a006c221013a03640048001017e06d40068081080d003600480d9013a02fc0da800d01aa000410184a50952020458880a7036a095c1bc8395012e03ac0578301022102fe04e80d9001a002406a80010406047c25284a902a202fc094813a817f0de425284a902a2232c08881b701d61e1413040b791a623c415b82a910ad027606c80d5059a0b141f282230801025e13082b3006700cc389409584aa0972006c2230019020612b84a509ca006c05681450805003600680d9009a002406a820303c6029c203837909522e1c588806705721e141a583470ec61fd4120881080cf101c10b8249040a0622006c0d9009a002406a820316f6086458982b3162605a40018379000212942548067025a068458882af02ee00343ea82f704da0b5c4ab406782d2000c12d8149035206d2026c0d901aa00fe13a82cc80672c4c0bc81a2805704c420040238c8e1c7421d87a08033020401140098012053c06c83b68013035405b80d9012a00ac00480190126047452482b100022f4c05f864710ba0efc58f83c10876050c05284ad021212f405981ad008e00fc0da4009812a00ac158804d0066036405b80d50406002407284a109360dcc58e8ba304be0dbc12a81f703ea2c7c08c812500f20b5c04b81b5049e2dcc0cf818880131d640048195106100ae000802b014a050c08480b301da03a4050811d1492013404a803301b202dc06a89b7013a03bc0b180e1015a097c2bc80cd00cd0386113819d040205bc5bd80e1174203aa077c7b306fa1e8a04ec7b502c220c44b482df05c22a52015c033012a013407180c901b2058c05b8203170e0024072849b04be12b411384bb040200ac5bd838b0fca08f414c8a47158607644e640098eb20274418825f09360022071c7b50e520e2c3d1404d812a00cc06c804d0562020604080e30646055a071c081049a2b8a026c04d01c608d40a1810901da04343d2837b0f4d038e0eb831d063e09bc4ec40bf89ca097c5e984c5027902560f18095014e088c0e6803301b202dc1018b87013a039424d84ad0976) (ReplayFast.packedGroup 5 0x954128800d00ae0054135827d1171005606a800d8016000c0b48712801706c4016800d002a014c02b8bb3024e008c20385010012007c051807b0266002c2278284803f017400a401990421dbc3e681230ff10056022814b00120142006c1b1008e015c1458047002a0114044815b00b6031c0998001008a011c0068053009e052c00f805f02a22c6a00ac05500b6011400a844f0921005602380570516011c029805700aa016c0d9804d039a013c0a580150002007c063813303ce020c02f899b00c21f4c0154015808a011c029805700aa016c0d9804d039a028c01284ff11160084019830b002a00fc04a8018802b226c147801504f101860fc82591775009602d8047009e015c02a80530366013409980c702961f4c000801f0106002c02f889b0fee206c012821080bb014c0a580890269016e0a5804700a604d40448046801b015c14f887d0a6a0f0400680ae80ab0354023c0450296011c028c11b01b9011e0238060809b028c1124047808a0b2c0d88096808b0364022800303be22e2022c1b101ae03640a5878100360724482403f904a08543fc4023878a100a00ac847007d00360a580830131002e079807e800b012c006802d002a002c00080050946213c253844d036a016c12b813101860b0a00ac00d029a06d40058015089e045c0f581bb0152028c06f804115aa0ab41624015800205340da800b11160192006c02d06aa0d7c0058001000a12ac251884f094e003422680a7036a01a403e806f002a01741b7822d0f8e008a021c18713c9006e139801b129e0634488401b8322062c4f2400b909e002c00081b5008612ac25184a700d2023c22884a7036a095c21884330035010e0058001094e02b4021401b8272105c00d897f0055010e00081b50946065a005c00b00021394056835f091d00360af800c8067052c0ac402b945229e45318a7d02ba28ea013c0b30211008e531896d14f22a040218a7c803b29f45428a7914d60a1c4b640058016029c002400b8096001407b814300462f4c12b8773054e00040858033014a02840168013003a002c013808f054202e401589c48017050c05d890100a2002a013c1130282009a00ec0a50142095c00082a501ae032c00e800b008201145bd82c6806700043c98175054100ae01c800a804700143b981b4800b00b4004884f036a01340008255008e00ac01687af0096035c06082a100ca024c1588b7b02e212640e080ab000a01a40d384d70952034c07c8167059e008c0e3818f03da01ac13d40238096084c0f781fb03da018c040821d0e5a008c01981a5045d01360da8257008e00ac3d7804b01ae167402a81d30f26)) (q (ReplayFast.packedGroup 4 0x56a002c0050049002600d80ff1209001600180a5001a001429380090ee5003600b80a5002600840068003003e00e40b98015003500860528003000a149c00440138016003405280030a4e002408e81b5035a0f84010400d801a000c0a180a5020a0014011828d014206d40048013035a0f840c2400d8006050c0528105000a008c14681b50012009c006801a8033118400c402782be05d2012c59d004900460cd801100dd0096014800e8043276c010817f031a286a010c0431345006600c8020801b00640064023803200d2010c1310925007e0008143004d006612b8251002f000c0da4015800a100a007c00300b1003601e893e8017000c0024007800e003c02c40038016005400180a701420084006804900ae035406b828b11e2234c01883f3003e0af400b879b005e00640ef82288043005412982550016029c3238251001a015c06a80d702ca101c0478477114e230c01b81d910e5007e1278450802b0034029804f0016052c06380a103a2089405f400d8016052c045807100e601da005c14b008a002c260800311e2024400683f3002a012402b82bf024e101c469801f057a005c1858019045205fc0e740198006095412b825101ce082c00c833b06261f3c10488bc803f035400ac14b025e002a006c14b008a002c260809111e2) (ReplayFast.packedGroup 2 0x16012c00480c7019e00a406a80030002003c01d8b23007200140e68867000e004420381b50a4e07ac046800d00f2037c3e9801c8023001c06a80d7092205f427280190805001e0018029000a001c0078039089a219c00181b500220102006c2b301ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15956 : (runProg 6 (evenMask 217) (s15956,get4 s15956 0) p15956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h118 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u118 (R u86 Z2788 86) 118) 126)
  have u120 := (R u126 (R u118 (R u86 Z2794 86) 118) 126)
  have u114 := (R u126 (R u118 (R u86 Z2797 86) 118) 126)
  have u102 := (R u126 (R u118 (R u86 Z2799 86) 118) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15956 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5718 u102 102) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,Z7324,Z1393,Z1393⟩,(R (R (R Z2695 u84 84) u114 114) u120 120),Z4314⟩,⟨⟨(R Z375 u40 40),(R Z6200 u82 82),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1729,(R (R Z7669 u40 40) u104 104),Z1729,Z1729⟩,Z3106,Z4496⟩,⟨⟨(R Z694 u10 10),Z6678,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2121,(R (R Z7822 u40 40) u104 104),Z2121,Z2121⟩,Z3397,(R Z4700 u120 120)⟩,⟨⟨(R u20 Z973 20),(R Z6993 u70 70),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2353,Z3830,Z5522⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5770 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z1432 76),Z7389,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z4358 u120 120)⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z6292,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1814,(R Z7696 u94 94),Z1814,Z1814⟩,(R u127 Z3166 127),Z4536⟩,⟨⟨(R u79 Z746 79),Z6774,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2150,Z3540,Z4892⟩,⟨⟨(R Z1151 u24 24),(R (R Z7177 u82 82) u94 94),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u127 (R u79 Z2443 79) 127),Z3885,Z5549⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5843 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1503,(R Z7582 u94 94),Z1503,Z1503⟩,Z2965,(R Z4410 u120 120)⟩,⟨⟨(R u79 Z555 79),Z6482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1864,(R Z7729 u94 94),Z1864,Z1864⟩,(R u127 Z3252 127),(R Z4598 u102 102)⟩,⟨⟨(R u15 Z768 15),(R (R Z6841 u40 40) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2247,Z3632,(R Z5148 u102 102)⟩,⟨⟨Z1274,(R Z7234 u82 82),Z1274,Z1274⟩,(R u113 Z2531 113),Z4028,Z5582⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z6028,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1630 u24 24),Z7631,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3049 127),Z4452⟩,⟨⟨(R u15 Z621 15),Z6590,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1942,Z7760,Z1942,Z1942⟩,(R u63 Z3273 63),(R Z4638 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6916 u70 70) u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2289 u106 106),Z3738,Z5181⟩,⟨⟨Z1306,(R Z7268 u82 82),Z1306,Z1306⟩,(R u113 Z2621 113),Z4148,(R Z5663 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5732 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1399 20),(R (R Z7336 u40 40) u104 104),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u49 Z2719 49),Z4326⟩,⟨⟨(R u88 Z385 88),(R Z6210 u82 82),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),Z7674,(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,Z3117,(R Z4504 u120 120)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6719 u70 70),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z2131 u106 106),Z7833,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3460,Z4716⟩,⟨⟨(R u20 Z980 20),(R Z7000 u70 70),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2361,Z3849,Z5532⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5777,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1447,(R (R (R Z7427 u40 40) u85 85) u104 104),Z1447,Z1447⟩,(R u49 Z2921 49),Z4370⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z6404,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1820,(R Z7708 u94 94),Z1820,Z1820⟩,(R u126 (R u118 Z3217 118) 126),(R Z4544 u120 120)⟩,⟨⟨(R u79 Z751 79),Z6813,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2191,Z3575,(R Z5108 u106 106)⟩,⟨⟨(R u88 Z1162 88),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2467,Z3980,(R (R Z5556 u102 102) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5956 u70 70),Z141,Z141⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7587 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2990 u62 62),Z4422⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1868,(R (R Z7741 u40 40) u104 104),Z1868,Z1868⟩,(R u127 Z3256 127),(R Z4606 u102 102)⟩,⟨⟨(R u79 Z788 79),Z6851,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2254,Z3642,(R (R Z5158 u102 102) u106 106)⟩,⟨⟨Z1286,(R (R Z7243 u82 82) u94 94),Z1286,Z1286⟩,(R u113 Z2538 113),(R Z4038 u120 120),(R Z5601 u106 106)⟩⟩,⟨⟨⟨Z300,(R Z6172 u82 82),Z300,Z300⟩,⟨(R Z1655 u94 94),Z7644,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u127 Z3057 127),(R Z4460 u120 120)⟩,⟨⟨(R u79 Z646 79),Z6616,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2001 u40 40),Z7770,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 (R u126 Z3294 126) 127),(R Z4652 u106 106)⟩,⟨⟨Z917,(R (R Z6960 u70 70) u94 94),Z917,Z917⟩,Z2319,Z3759,(R Z5424 u106 106)⟩,⟨⟨(R u74 Z1330 74),(R Z7278 u82 82),(R u74 Z1330 74),(R u74 Z1330 74)⟩,(R u113 Z2632 113),(R Z4156 u102 102),(R (R Z5677 u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5748,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1407,(R Z7350 u94 94),Z1407,Z1407⟩,(R u63 Z2826 63),Z4340⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z6222 u82 82),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1788,Z7682,Z1788,Z1788⟩,Z3121,(R Z4520 u102 102)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2137,Z3493,(R Z4819 u106 106)⟩,⟨⟨(R u20 Z990 20),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u126 Z2384 126),Z3864,(R Z5539 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5798 u102 102) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1464,(R (R Z7443 u85 85) u94 94),Z1464,Z1464⟩,(R u113 Z2946 113),(R Z4386 u102 102)⟩,⟨⟨(R u15 Z525 15),(R (R Z6424 u40 40) u104 104),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1827,(R (R (R Z7717 u40 40) u94 94) u104 104),Z1827,Z1827⟩,(R u63 Z3234 63),(R Z4564 u106 106)⟩,⟨⟨(R u79 Z755 79),Z6824,(R u79 Z755 79),(R u79 Z755 79)⟩,Z2237,Z3602,(R Z5118 u102 102)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R Z2478 u40 40),Z4000,(R Z5566 u106 106)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5982,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7596,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R (R Z3015 u106 106) u114 114),(R Z4434 u102 102)⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z6540,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨Z1873,(R (R Z7749 u40 40) u104 104),Z1873,Z1873⟩,(R u127 Z3260 127),(R Z4614 u102 102)⟩,⟨⟨(R u79 Z792 79),Z6869,(R u79 Z792 79),(R u79 Z792 79)⟩,(R u76 Z2275 76),Z3684,(R Z5163 u102 102)⟩,⟨⟨Z1290,(R Z7249 u82 82),Z1290,Z1290⟩,(R u49 Z2545 49),Z4130,Z5613⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z6184 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7648,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3071,Z4476⟩,⟨⟨(R u79 Z657 79),(R (R Z6634 u40 40) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2024 u104 104),(R (R Z7797 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3318,(R Z4668 u106 106)⟩,⟨⟨Z961,(R Z6978 u70 70),Z961,Z961⟩,Z2343,Z3763,Z5469⟩,⟨⟨Z1363,(R Z7286 u82 82),Z1363,Z1363⟩,(R u113 Z2636 113),Z4168,(R Z5691 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5758 u102 102) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z1423 76),Z7361,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R (R Z2855 u117 117) u120 120),Z4350⟩,⟨⟨(R u65 Z447 65),(R Z6252 u94 94),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1799,(R Z7691 u94 94),Z1799,Z1799⟩,(R u127 (R u126 Z3151 126) 127),(R Z4528 u106 106)⟩,⟨⟨(R u79 Z742 79),Z6766,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2142,Z3517,(R Z4883 u106 106)⟩,⟨⟨(R Z1048 u22 22),(R Z7023 u70 70),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u63 (R u15 Z2417 15) 63),Z3880,(R Z5544 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5812 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z7567 u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R u113 Z2955 113),Z4400⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z6466 u40 40) u104 104),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1834,(R Z7722 u94 94),Z1834,Z1834⟩,(R u127 Z3248 127),(R Z4580 u120 120)⟩,⟨⟨(R u15 Z761 15),(R Z6834 u94 94),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2242,Z3617,(R Z5141 u106 106)⟩,⟨⟨Z1236,(R (R Z7227 u82 82) u94 94),Z1236,Z1236⟩,Z2503,(R Z4014 u102 102),(R Z5570 u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5998,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1606,(R (R Z7617 u40 40) u104 104),Z1606,Z1606⟩,(R u63 Z3031 63),(R Z4444 u106 106)⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z6552,(R u76 (R u74 Z607 74) 76),(R u76 (R u74 Z607 74) 76)⟩,⟨(R (R Z1922 u102 102) u117 117),Z7754,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R u63 Z3269 63),Z4630⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6878,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2285,Z3719,(R Z5174 u106 106)⟩,⟨⟨Z1297,(R Z7256 u82 82),Z1297,Z1297⟩,Z2594,Z4138,Z5648⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z6192 u82 82) u94 94),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7660 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3091,Z4484⟩,⟨⟨Z669,(R (R Z6652 u40 40) u104 104),Z669,Z669⟩,⟨Z2029,Z7804,Z2029,Z2029⟩,Z3372,Z4688⟩,⟨⟨(R Z966 u84 84),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2348,Z3823,(R Z5512 u102 102)⟩,⟨⟨Z1388,(R (R Z7296 u85 85) u94 94),Z1388,Z1388⟩,(R u20 Z2666 20),(R Z4178 u120 120),(R Z5710 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5721 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1394,(R (R Z7325 u40 40) u104 104),Z1394,Z1394⟩,(R (R (R Z2696 u84 84) u114 114) u120 120),Z4318⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6204 u82 82),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1735,(R (R Z7670 u40 40) u104 104),Z1735,Z1735⟩,Z3110,Z4498⟩,⟨⟨Z695,Z6686,Z695,Z695⟩,⟨Z2125,(R (R Z7823 u40 40) u104 104),Z2125,Z2125⟩,Z3399,Z4704⟩,⟨⟨(R u20 Z974 20),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u20 Z974 20),(R u20 Z974 20)⟩,Z2355,Z3831,Z5528⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5771 u106 106) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z1436 76),Z7392,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R Z2884 u24 24) u40 40),(R Z4360 u120 120)⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z6312 u85 85),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1815,(R Z7697 u94 94),Z1815,Z1815⟩,(R u126 (R u118 Z3208 118) 126),Z4538⟩,⟨⟨(R u79 Z747 79),Z6775,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2153,Z3542,Z4899⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z7181 u40 40) u82 82) u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u127 (R u79 Z2446 79) 127),Z3934,(R (R Z5552 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5847 u106 106) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1506,(R Z7583 u94 94),Z1506,Z1506⟩,Z2979,(R Z4412 u120 120)⟩,⟨⟨(R u79 Z556 79),Z6490,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1865 u104 104),(R Z7731 u94 94),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u127 Z3253 127),(R Z4600 u102 102)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6842,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2248,Z3633,(R Z5150 u106 106)⟩,⟨⟨Z1282,(R Z7235 u82 82),Z1282,Z1282⟩,(R u113 Z2532 113),Z4032,(R Z5584 u120 120)⟩⟩,⟨⟨⟨Z249,(R (R Z6036 u70 70) u82 82),Z249,Z249⟩,⟨(R Z1631 u24 24),(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3050 127),Z4454⟩,⟨⟨(R u15 Z622 15),(R (R Z6604 u40 40) u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1945 u40 40) u54 54),Z7762,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,(R u63 Z3274 63),(R Z4640 u120 120)⟩,⟨⟨(R u20 Z878 20),(R (R Z6921 u70 70) u94 94),(R u20 Z878 20),(R u20 Z878 20)⟩,Z2300,Z3739,Z5188⟩,⟨⟨(R u74 Z1317 74),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R u113 Z2622 113),Z4150,Z5668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5734 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1401,(R Z7343 u94 94),Z1401,Z1401⟩,Z2806,Z4328⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z6212 u82 82),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1762 u106 106) u114 114),Z7677,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,Z3118,Z4506⟩,⟨⟨(R u15 Z726 15),(R Z6748 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2133 u106 106),Z7836,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3465,(R Z4724 u120 120)⟩,⟨⟨(R u20 Z984 20),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u20 Z984 20),(R u20 Z984 20)⟩,Z2363,Z3854,(R Z5533 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1452,(R (R Z7434 u85 85) u94 94),Z1452,Z1452⟩,(R u49 Z2932 49),Z4374⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z6408 u94 94),(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1821,(R (R (R Z7712 u40 40) u94 94) u104 104),Z1821,Z1821⟩,(R u126 (R u118 Z3220 118) 126),Z4546⟩,⟨⟨(R u79 Z752 79),(R Z6818 u94 94),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2204,Z3577,Z5111⟩,⟨⟨(R u88 Z1165 88),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R Z2475 u40 40),Z3994,(R Z5557 u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5962 u82 82),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7588,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u126 Z2992 126),Z4426⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R Z6522 u94 94),(R u76 (R u74 Z595 74) 76),(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1869 u104 104),Z7742,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u127 Z3257 127),(R Z4608 u102 102)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z6858,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2256,Z3672,(R Z5160 u102 102)⟩,⟨⟨Z1287,(R (R Z7244 u82 82) u94 94),Z1287,Z1287⟩,(R u113 Z2539 113),(R Z4040 u120 120),Z5606⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6174 u82 82) u85 85),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1659,(R (R Z7645 u40 40) u104 104),Z1659,Z1659⟩,(R u127 Z3061 127),Z4462⟩,⟨⟨(R u79 Z647 79),Z6618,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2002 u40 40),(R (R Z7777 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3296 127),(R Z4656 u106 106)⟩,⟨⟨(R u20 Z922 20),(R Z6972 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2328,Z3760,Z5429⟩,⟨⟨(R (R Z1336 u82 82) u94 94),(R Z7279 u82 82),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u113 Z2633 113),Z4160,(R Z5678 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5754 u102 102) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1409 20),(R (R Z7355 u40 40) u104 104),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R u127 Z2849 127),(R Z4342 u106 106)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z6230 u82 82),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1789,(R Z7688 u94 94),Z1789,Z1789⟩,Z3122,Z4522⟩,⟨⟨(R u15 Z731 15),(R Z6759 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2138,Z3495,Z4824⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R (R Z7017 u40 40) u70 70) u104 104),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,(R u126 Z2390 126),Z3866,Z5540⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1470,(R (R (R Z7446 u40 40) u85 85) u104 104),Z1470,Z1470⟩,(R u113 Z2947 113),(R Z4388 u102 102)⟩,⟨⟨(R u15 Z529 15),Z6438,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1828,(R Z7718 u94 94),Z1828,Z1828⟩,(R u63 Z3238 63),Z4568⟩,⟨⟨(R u79 Z757 79),Z6825,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2238,Z3613,Z5134⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z7222 u82 82),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R Z2479 u40 40),Z4002,(R Z5567 u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5986 u94 94),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7608,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z3018,(R Z4436 u102 102)⟩,⟨⟨(R u76 (R u74 Z604 74) 76),(R (R Z6542 u40 40) u104 104),(R u76 (R u74 Z604 74) 76),(R u76 (R u74 Z604 74) 76)⟩,⟨Z1886,(R (R Z7750 u40 40) u104 104),Z1886,Z1886⟩,(R u127 Z3261 127),(R Z4616 u102 102)⟩,⟨⟨(R u79 Z793 79),Z6870,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2276,Z3710,(R Z5165 u106 106)⟩,⟨⟨Z1292,(R (R (R Z7250 u40 40) u82 82) u104 104),Z1292,Z1292⟩,(R u49 Z2549 49),Z4132,Z5615⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z6186 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7649,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3085,(R Z4478 u102 102)⟩,⟨⟨(R u79 Z658 79),(R (R Z6636 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z2025 u104 104),(R (R Z7798 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3325,Z4676⟩,⟨⟨Z962,(R Z6979 u70 70),Z962,Z962⟩,Z2344,Z3764,Z5509⟩,⟨⟨Z1364,(R Z7287 u82 82),Z1364,Z1364⟩,Z2647,Z4172,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5759 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z1426 76),(R (R Z7380 u40 40) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2880 u40 40) u54 54),Z4352⟩,⟨⟨(R u65 Z449 65),Z6256,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1800,(R Z7692 u94 94),Z1800,Z1800⟩,(R u127 (R u126 Z3153 126) 127),Z4530⟩,⟨⟨(R u79 Z743 79),Z6767,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2144,Z3521,(R Z4885 u106 106)⟩,⟨⟨Z1129,(R Z7026 u70 70),Z1129,Z1129⟩,(R u63 (R u15 Z2420 15) 63),Z3881,Z5545⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5814 u102 102) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1496 u94 94),(R (R Z7571 u40 40) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2956 113),Z4404⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z6468 u40 40) u104 104),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1838,(R Z7723 u94 94),Z1838,Z1838⟩,(R u127 Z3249 127),Z4584⟩,⟨⟨(R u15 Z762 15),(R Z6835 u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2243,Z3618,Z5144⟩,⟨⟨Z1260,(R Z7228 u82 82),Z1260,Z1260⟩,(R Z2504 u104 104),(R Z4016 u102 102),Z5573⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6004 u40 40) u104 104),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1622,Z7623,Z1622,Z1622⟩,(R u63 Z3036 63),Z4446⟩,⟨⟨(R u76 Z611 76),Z6558,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1929,Z7755,Z1929,Z1929⟩,(R u63 Z3270 63),Z4632⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6905 u70 70) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u76 Z2286 76),Z3724,(R (R Z5175 u106 106) u120 120)⟩,⟨⟨Z1299,(R (R (R Z7258 u40 40) u82 82) u104 104),Z1299,Z1299⟩,(R u49 Z2597 49),Z4140,(R Z5656 u106 106)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z6194 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7663,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3092,(R Z4486 u106 106)⟩,⟨⟨Z671,Z6656,Z671,Z671⟩,⟨Z2083,Z7807,Z2083,Z2083⟩,Z3375,Z4694⟩,⟨⟨(R Z967 u84 84),(R (R Z6986 u70 70) u94 94),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2349,Z3826,(R Z5514 u106 106)⟩,⟨⟨Z1389,(R (R (R Z7300 u40 40) u85 85) u104 104),Z1389,Z1389⟩,(R u20 Z2667 20),(R Z4180 u120 120),Z5711⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5722 u102 102) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1395,Z7329,Z1395,Z1395⟩,(R (R Z2697 u84 84) u114 114),Z4320⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1736,(R (R Z7672 u40 40) u104 104),Z1736,Z1736⟩,Z3112,Z4500⟩,⟨⟨(R u74 Z704 74),Z6688,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z2128,(R (R Z7824 u40 40) u104 104),Z2128,Z2128⟩,Z3452,(R Z4710 u120 120)⟩,⟨⟨(R u20 Z978 20),(R Z6995 u70 70),(R u20 Z978 20),(R u20 Z978 20)⟩,Z2357,Z3832,(R Z5529 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5772 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u76 Z1439 76),(R (R Z7412 u85 85) u94 94),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),Z4362⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z6338 u85 85),(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1817,(R Z7706 u94 94),Z1817,Z1817⟩,(R u126 (R u118 Z3211 118) 126),Z4540⟩,⟨⟨(R u79 Z748 79),Z6776,(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2158 u10 10),Z3553,Z5104⟩,⟨⟨(R Z1154 u24 24),(R Z7183 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u127 (R u79 Z2447 79) 127),(R Z3938 u102 102),(R Z5554 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5848 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1512,(R Z7584 u94 94),Z1512,Z1512⟩,Z2981,Z4414⟩,⟨⟨(R u79 Z557 79),Z6492,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1866 u104 104),(R (R Z7734 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u127 Z3254 127),(R Z4602 u102 102)⟩,⟨⟨(R u79 Z786 79),Z6843,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2250,Z3639,Z5152⟩,⟨⟨Z1283,(R Z7237 u82 82),Z1283,Z1283⟩,(R u113 Z2533 113),Z4034,Z5598⟩⟩,⟨⟨⟨Z262,(R Z6056 u70 70),Z262,Z262⟩,⟨(R u88 Z1649 88),(R Z7640 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u127 Z3051 127),Z4456⟩,⟨⟨(R u15 Z634 15),Z6608,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1977,Z7765,Z1977,Z1977⟩,(R u127 (R u126 Z3291 126) 127),Z4642⟩,⟨⟨(R u20 Z879 20),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u20 Z879 20),(R u20 Z879 20)⟩,Z2317,Z3756,Z5421⟩,⟨⟨Z1318,(R (R (R Z7275 u40 40) u82 82) u104 104),Z1318,Z1318⟩,(R u113 Z2623 113),Z4152,(R (R Z5673 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5736 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1403 20),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u63 Z2814 63),(R Z4334 u102 102)⟩,⟨⟨(R u1 Z426 1),(R Z6214 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),Z7679,(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,Z3119,Z4516⟩,⟨⟨(R u15 Z727 15),(R Z6752 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2134 u106 106),Z7839,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3488,Z4816⟩,⟨⟨(R u20 Z985 20),(R Z7010 u70 70),(R u20 Z985 20),(R u20 Z985 20)⟩,Z2366,Z3860,(R Z5535 u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5796 u102 102) u106 106),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1455,(R (R Z7439 u85 85) u94 94),Z1455,Z1455⟩,(R u113 Z2940 113),Z4378⟩,⟨⟨Z512,Z6410,Z512,Z512⟩,⟨Z1822,(R (R (R Z7714 u40 40) u94 94) u104 104),Z1822,Z1822⟩,(R u126 (R Z3226 u94 94) 126),Z4548⟩,⟨⟨(R u79 Z753 79),Z6819,(R u79 Z753 79),(R u79 Z753 79)⟩,Z2212,Z3579,(R Z5112 u120 120)⟩,⟨⟨(R Z1181 u85 85),(R Z7215 u82 82),(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R Z2476 u40 40),Z3996,(R Z5559 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5970 u85 85),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7590 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u126 Z2998 126),Z4428⟩,⟨⟨(R u76 Z600 76),(R Z6532 u94 94),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1870 u104 104),Z7743,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u127 Z3258 127),(R (R Z4610 u102 102) u120 120)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z6864 u40 40) u104 104),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2259,Z3680,(R Z5161 u102 102)⟩,⟨⟨Z1288,(R (R Z7245 u82 82) u94 94),Z1288,Z1288⟩,(R (R (R u113 Z2540 113) u114 114) u117 117),Z4042,(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6176 u82 82) u85 85),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3062 127),Z4470⟩,⟨⟨(R u79 Z648 79),Z6628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2015,(R (R Z7779 u40 40) u104 104),Z2015,Z2015⟩,(R u127 Z3300 127),(R Z4660 u106 106)⟩,⟨⟨(R u20 Z923 20),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u20 Z923 20),(R u20 Z923 20)⟩,Z2339,Z3761,Z5454⟩,⟨⟨Z1355,(R Z7283 u82 82),Z1355,Z1355⟩,(R u113 Z2634 113),(R Z4162 u106 106),(R Z5687 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5756 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1412 20),Z7356,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u127 Z2850 127),(R Z4344 u106 106)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6232 u82 82),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1796,(R Z7689 u94 94),Z1796,Z1796⟩,Z3123,Z4524⟩,⟨⟨(R u15 Z732 15),(R Z6760 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2139,Z3496,Z4855⟩,⟨⟨Z1037,(R (R (R Z7018 u40 40) u70 70) u104 104),Z1037,Z1037⟩,(R (R Z2396 u102 102) u106 106),Z3868,(R Z5542 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5800 u102 102) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1492,(R (R (R Z7471 u40 40) u85 85) u104 104),Z1492,Z1492⟩,(R u113 Z2952 113),Z4390⟩,⟨⟨(R u15 Z530 15),(R Z6452 u94 94),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1832,(R Z7719 u94 94),Z1832,Z1832⟩,(R u63 Z3241 63),Z4572⟩,⟨⟨Z758,Z6826,Z758,Z758⟩,Z2240,Z3614,(R Z5135 u120 120)⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z7223 u82 82),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,(R Z2501 u104 104),Z4006,(R Z5568 u106 106)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5990,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7613 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3024 63),Z4438⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R (R Z6544 u40 40) u104 104),(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R Z7751 u40 40) u104 104),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,(R u127 Z3263 127),(R Z4624 u106 106)⟩,⟨⟨(R u79 Z794 79),Z6874,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u76 Z2277 76),Z3716,(R Z5172 u106 106)⟩,⟨⟨Z1293,(R Z7251 u82 82),Z1293,Z1293⟩,(R u49 Z2550 49),Z4134,(R Z5623 u102 102)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z6188 u82 82),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7651,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3086,(R Z4480 u102 102)⟩,⟨⟨(R u79 Z659 79),(R (R Z6640 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z2027 u104 104),(R (R Z7799 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3335,Z4680⟩,⟨⟨(R Z964 u84 84),(R Z6981 u70 70),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2345,Z3765,Z5510⟩,⟨⟨Z1369,(R Z7289 u82 82),Z1369,Z1369⟩,Z2664,Z4174,Z5703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5768 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1427,Z7384,Z1427,Z1427⟩,(R (R Z2881 u24 24) u54 54),Z4354⟩,⟨⟨(R u65 Z450 65),(R (R Z6266 u40 40) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1812,(R Z7693 u94 94),Z1812,Z1812⟩,(R u127 (R u126 Z3154 126) 127),Z4532⟩,⟨⟨(R u79 Z744 79),(R Z6768 u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2147,Z3536,(R Z4887 u106 106)⟩,⟨⟨Z1141,(R Z7027 u70 70),Z1141,Z1141⟩,(R u63 (R u15 Z2421 15) 63),Z3882,Z5547⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5839 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1497 u85 85) u94 94),Z7577,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u113 Z2958 113),Z4406⟩,⟨⟨(R u79 Z550 79),Z6470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1854,(R Z7724 u94 94),Z1854,Z1854⟩,(R u127 Z3250 127),(R Z4592 u102 102)⟩,⟨⟨(R u15 Z766 15),(R Z6836 u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2244,Z3619,(R Z5145 u120 120)⟩,⟨⟨Z1262,(R (R (R Z7231 u40 40) u82 82) u104 104),Z1262,Z1262⟩,(R Z2505 u104 104),Z4018,Z5577⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6018,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1628 u24 24),Z7626,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u63 Z3037 63),Z4448⟩,⟨⟨(R u76 Z616 76),Z6568,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1931,Z7758,Z1931,Z1931⟩,(R u63 Z3271 63),Z4634⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u76 Z2287 76),Z3733,(R Z5176 u106 106)⟩,⟨⟨Z1301,(R (R (R Z7265 u40 40) u82 82) u104 104),Z1301,Z1301⟩,(R u49 Z2598 49),Z4142,Z5659⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6196 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1712,(R (R Z7667 u40 40) u104 104),Z1712,Z1712⟩,Z3094,(R Z4488 u106 106)⟩,⟨⟨Z691,Z6662,Z691,Z691⟩,⟨Z2084,Z7808,Z2084,Z2084⟩,Z3392,Z4696⟩,⟨⟨Z969,(R (R Z6989 u70 70) u94 94),Z969,Z969⟩,Z2350,Z3828,Z5519⟩,⟨⟨Z1390,(R Z7304 u85 85),Z1390,Z1390⟩,Z2681,Z4182,Z5713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5723 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1396 20),Z7331,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R (R (R Z2699 u84 84) u114 114) u120 120),Z4322⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1737,Z7673,Z1737,Z1737⟩,Z3115,(R Z4502 u120 120)⟩,⟨⟨(R u74 Z710 74),Z6706,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z2130 u106 106),(R (R Z7826 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3456,(R Z4712 u120 120)⟩,⟨⟨(R u20 Z979 20),(R Z6996 u70 70),(R u20 Z979 20),(R u20 Z979 20)⟩,Z2359,Z3848,Z5530⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1442 u84 84),(R (R Z7423 u85 85) u94 94),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u49 Z2920 49),Z4364⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z6402,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1818,(R Z7707 u94 94),Z1818,Z1818⟩,(R u126 (R u118 Z3214 118) 126),(R Z4542 u120 120)⟩,⟨⟨(R u79 Z750 79),(R (R Z6782 u85 85) u94 94),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2159 u10 10),Z3557,(R Z5106 u102 102)⟩,⟨⟨(R u88 Z1161 88),(R Z7184 u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2454,Z3978,(R Z5555 u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z5850 u106 106) u120 120),Z139,Z139⟩,⟨(R (R Z1522 u22 22) u62 62),(R Z7585 u94 94),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,Z2989,Z4416⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z6494 u94 94),(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R Z1867 u104 104),Z7740,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u127 Z3255 127),(R Z4604 u102 102)⟩,⟨⟨(R u79 Z787 79),(R (R Z6849 u40 40) u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2253,Z3641,Z5153⟩,⟨⟨Z1285,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z1285,Z1285⟩,(R u113 Z2537 113),Z4036,(R Z5599 u102 102)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z6092 u70 70),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1650 88),(R Z7642 u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u127 Z3056 127),(R Z4458 u120 120)⟩,⟨⟨(R u79 Z645 79),Z6612,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1998 u40 40),Z7767,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 (R u126 Z3293 126) 127),Z4644⟩,⟨⟨(R Z889 u22 22),(R (R (R Z6935 u70 70) u85 85) u94 94),(R Z889 u22 22),(R Z889 u22 22)⟩,Z2318,Z3758,(R Z5422 u102 102)⟩,⟨⟨(R u74 Z1324 74),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u74 Z1324 74),(R u74 Z1324 74)⟩,(R u113 Z2624 113),(R Z4154 u102 102),(R Z5676 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5741,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1405 20),(R Z7349 u94 94),(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u63 Z2815 63),(R Z4336 u102 102)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6218 u82 82),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1770,Z7681,Z1770,Z1770⟩,Z3120,(R Z4518 u102 102)⟩,⟨⟨(R u15 Z728 15),(R (R Z6753 u82 82) u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2135,Z7845,Z2135,Z2135⟩,Z3491,(R Z4817 u102 102)⟩,⟨⟨(R u20 Z986 20),(R Z7011 u70 70),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u126 Z2377 126),Z3861,Z5538⟩⟩,⟨⟨⟨Z88,(R (R Z5797 u102 102) u106 106),Z88,Z88⟩,⟨Z1456,(R (R Z7441 u85 85) u94 94),Z1456,Z1456⟩,(R u113 Z2943 113),Z4384⟩,⟨⟨(R u15 Z524 15),Z6412,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1826,(R (R (R Z7715 u40 40) u94 94) u104 104),Z1826,Z1826⟩,(R u63 Z3232 63),(R Z4556 u102 102)⟩,⟨⟨(R u79 Z754 79),(R (R Z6822 u40 40) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2236,Z3589,Z5113⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z7216 u82 82) u94 94),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,Z2477,Z3998,Z5564⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5978,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7591,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u126 Z3004 126),Z4432⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z6536,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1871,Z7744,Z1871,Z1871⟩,(R u127 Z3259 127),(R (R Z4612 u102 102) u120 120)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6866 u40 40) u104 104),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2273,Z3682,(R (R Z5162 u102 102) u120 120)⟩,⟨⟨Z1289,(R (R Z7247 u82 82) u94 94),Z1289,Z1289⟩,(R u49 Z2544 49),Z4044,Z5611⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6182 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7647,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3063 127),Z4472⟩,⟨⟨(R u79 Z656 79),(R (R Z6632 u40 40) u104 104),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2022,Z7783,Z2022,Z2022⟩,Z3317,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨Z960,(R Z6976 u70 70),Z960,Z960⟩,Z2342,Z3762,(R Z5466 u106 106)⟩,⟨⟨Z1362,(R Z7284 u82 82),Z1362,Z1362⟩,(R u113 Z2635 113),(R Z4164 u106 106),(R Z5689 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5757 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1421,Z7359,Z1421,Z1421⟩,(R u127 Z2852 127),Z4348⟩,⟨⟨(R u65 Z446 65),Z6243,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1798,(R (R (R Z7690 u40 40) u94 94) u104 104),Z1798,Z1798⟩,(R u63 Z3140 63),(R Z4526 u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z6761 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2141,Z3510,(R Z4859 u102 102)⟩,⟨⟨Z1038,(R (R (R Z7021 u40 40) u70 70) u104 104),Z1038,Z1038⟩,(R u63 (R u15 Z2411 15) 63),Z3875,Z5543⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5807 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z7479 u85 85),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R u113 Z2953 113),(R Z4396 u106 106)⟩,⟨⟨(R u15 Z531 15),Z6458,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1833,(R Z7720 u94 94),Z1833,Z1833⟩,(R u63 Z3247 63),Z4576⟩,⟨⟨(R u15 Z760 15),(R Z6829 u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2241,Z3616,(R Z5139 u102 102)⟩,⟨⟨Z1235,(R Z7226 u82 82),Z1235,Z1235⟩,(R Z2502 u104 104),Z4008,(R (R Z5569 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5994,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7615 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3025 63),Z4440⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z6548,(R u76 (R u74 Z606 74) 76),(R u76 (R u74 Z606 74) 76)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7753 u40 40) u104 104),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3264,Z4628⟩,⟨⟨Z811,Z6875,Z811,Z811⟩,(R u76 Z2278 76),Z3718,(R Z5173 u106 106)⟩,⟨⟨Z1295,(R Z7252 u82 82),Z1295,Z1295⟩,(R u49 Z2551 49),Z4136,(R Z5636 u106 106)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z6190 u82 82) u94 94),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7653 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3087,Z4482⟩,⟨⟨(R u79 Z660 79),(R (R Z6644 u40 40) u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2028 u104 104),(R (R Z7802 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3352,(R Z4684 u120 120)⟩,⟨⟨(R Z965 u84 84),(R (R Z6983 u70 70) u94 94),(R Z965 u84 84),(R Z965 u84 84)⟩,Z2347,Z3773,Z5511⟩,⟨⟨Z1370,(R Z7294 u85 85),Z1370,Z1370⟩,(R u20 Z2665 20),Z4176,(R Z5708 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5769 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z1430 76),Z7388,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),Z4356⟩,⟨⟨(R u65 Z452 65),(R (R Z6268 u40 40) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1813,(R Z7694 u94 94),Z1813,Z1813⟩,(R u127 Z3162 127),Z4534⟩,⟨⟨(R u79 Z745 79),(R (R Z6772 u40 40) u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2148,Z3539,Z4890⟩,⟨⟨Z1142,(R Z7175 u82 82),Z1142,Z1142⟩,(R u127 (R u79 Z2437 79) 127),Z3884,(R Z5548 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5841 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1501,(R (R (R Z7581 u40 40) u94 94) u104 104),Z1501,Z1501⟩,Z2961,Z4408⟩,⟨⟨(R u79 Z551 79),Z6474,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1860,(R Z7726 u94 94),Z1860,Z1860⟩,(R u127 Z3251 127),(R (R Z4596 u102 102) u106 106)⟩,⟨⟨(R u15 Z767 15),Z6839,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2245,Z3620,Z5146⟩,⟨⟨Z1265,(R Z7233 u82 82),Z1265,Z1265⟩,(R u49 Z2524 49),(R Z4024 u106 106),Z5579⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6026,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1629,Z7629,Z1629,Z1629⟩,(R u127 Z3045 127),Z4450⟩,⟨⟨Z618,(R (R Z6576 u40 40) u104 104),Z618,Z618⟩,⟨Z1933,Z7759,Z1933,Z1933⟩,(R u63 Z3272 63),Z4636⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6909 u70 70) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u76 Z2288 76),Z3735,Z5179⟩,⟨⟨Z1303,(R Z7267 u82 82),Z1303,Z1303⟩,(R u49 Z2610 49),Z4146,(R Z5660 u120 120)⟩⟩,⟨⟨⟨Z353,(R Z6198 u82 82),Z353,Z353⟩,⟨Z1723,(R (R Z7668 u40 40) u104 104),Z1723,Z1723⟩,Z3096,Z4492⟩,⟨⟨(R Z693 u10 10),Z6672,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z2096,(R (R Z7820 u40 40) u104 104),Z2096,Z2096⟩,Z3395,(R Z4698 u120 120)⟩,⟨⟨(R u20 Z972 20),(R (R Z6991 u70 70) u94 94),(R u20 Z972 20),(R u20 Z972 20)⟩,Z2352,Z3829,Z5521⟩,⟨⟨Z1392,(R Z7321 u94 94),Z1392,Z1392⟩,(R (R Z2694 u114 114) u120 120),Z4184,Z5715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15956 ok15956)
